-- Prove2me | solution 1 for LinearMap.singularValues_eq_singularCourantFischerMinMax_sub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:27:38.67134+00:00
-- url     : https://prove2.me/submissions/c2066851-1cac-43ec-a76b-c312b0d287ff

import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
import Theorems.hex_25.hex_85.Thm_LinearMap_le_maxSingularQuotientOn_of_mem
import Theorems.hex_ef.hex_5c.Thm_LinearMap_IsSymmetric_eigenvectorBasis_mem_trailingEigenSubspace
import Theorems.hex_f2.hex_f4.Thm_LinearMap_IsSymmetric_finrank_trailingEigenSubspace
import Theorems.hex_6c.hex_11.Thm_LinearMap_IsSymmetric_exists_ne_zero_mem_inf_leadingEigenSubspace_of_finrank_eq_sub
import Theorems.hex_c8.hex_1b.Thm_LinearMap_singularValues_le_singularQuotient_of_mem_gram_leadingEigenSubspace
import Theorems.hex_43.hex_ff.Thm_LinearMap_singularQuotient_le_singularValues_of_mem_gram_trailingEigenSubspace
import Theorems.hex_44.hex_66.Thm_Matrix_singularValues_toEuclideanLin
attribute [local simp] Matrix.singularValues_toEuclideanLin



set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
namespace LinearMap
theorem _root_.solution
    [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]
    (T : E →ₗ[𝕜] F) {n : ℕ} (hn : finrank 𝕜 E = n) (i : Fin n) :
    T.singularValues i = singularCourantFischerMinMax T (n - i.1) := by
  let R : Submodule 𝕜 E := T.isSymmetric_adjoint_comp_self.trailingEigenSubspace hn i
  have hRdim : finrank 𝕜 R = n - i.1 := by
    simpa [R] using T.isSymmetric_adjoint_comp_self.finrank_trailingEigenSubspace hn i
  have hpos : 0 < n - i.1 := Nat.sub_pos_of_lt i.2
  have hRmem : T.isSymmetric_adjoint_comp_self.eigenvectorBasis hn i ∈ R := by
    let j0 : Fin (n - i.1) := ⟨0, hpos⟩
    have hcast :
        (Fin.natAdd_castLEEmb (Nat.sub_le n i.1) j0 : Fin n) = i := by
      ext
      simp [Fin.natAdd_castLEEmb, j0]
      omega
    simpa [R, hcast] using
      T.isSymmetric_adjoint_comp_self.eigenvectorBasis_mem_trailingEigenSubspace hn i j0
  have hb0 : T.isSymmetric_adjoint_comp_self.eigenvectorBasis hn i ≠ 0 := by
    simpa using (T.isSymmetric_adjoint_comp_self.eigenvectorBasis hn).toBasis.ne_zero i
  haveI : Nonempty { x : R // (x : E) ≠ 0 } :=
    ⟨⟨⟨T.isSymmetric_adjoint_comp_self.eigenvectorBasis hn i, hRmem⟩, hb0⟩⟩
  haveI : Nonempty { U : Submodule 𝕜 E // finrank 𝕜 U = n - i.1 } :=
    ⟨⟨R, hRdim⟩⟩
  have hbd :
      BddBelow (Set.range fun U : { U : Submodule 𝕜 E // finrank 𝕜 U = n - i.1 } =>
        maxSingularQuotientOn T (U : Submodule 𝕜 E)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨U, rfl⟩
    have hUpos : 0 < finrank 𝕜 (U : Submodule 𝕜 E) := by
      rw [U.property]
      exact hpos
    haveI : Nontrivial (U : Submodule 𝕜 E) := Module.nontrivial_of_finrank_pos hUpos
    obtain ⟨x, hx0U⟩ := exists_ne (0 : (U : Submodule 𝕜 E))
    have hx0 : (x : E) ≠ 0 := by
      intro hx
      exact hx0U (Subtype.ext hx)
    exact (by unfold singularQuotient; positivity : 0 ≤ singularQuotient T (x : E)).trans
      (le_maxSingularQuotientOn_of_mem T x.property hx0)
  apply le_antisymm
  · unfold singularCourantFischerMinMax
    refine le_ciInf fun U => ?_
    obtain ⟨x, hxU, hxLeading, hx0⟩ :=
      T.isSymmetric_adjoint_comp_self.exists_ne_zero_mem_inf_leadingEigenSubspace_of_finrank_eq_sub
        hn i U U.property
    exact (singularValues_le_singularQuotient_of_mem_gram_leadingEigenSubspace T hn i
      hxLeading hx0).trans (le_maxSingularQuotientOn_of_mem T hxU hx0)
  · unfold singularCourantFischerMinMax
    calc
      (⨅ U : { U : Submodule 𝕜 E // finrank 𝕜 U = n - i.1 },
          maxSingularQuotientOn T (U : Submodule 𝕜 E)) ≤ maxSingularQuotientOn T R := by
        exact ciInf_le hbd ⟨R, hRdim⟩
      _ ≤ T.singularValues i := by
        unfold maxSingularQuotientOn
        exact ciSup_le fun x =>
          singularQuotient_le_singularValues_of_mem_gram_trailingEigenSubspace T hn i
            x.val.property x.property
end LinearMap
