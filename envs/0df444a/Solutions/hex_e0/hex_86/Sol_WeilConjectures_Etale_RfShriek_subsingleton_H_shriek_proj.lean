-- Prove2me | solution 1 for WeilConjectures.Etale.RfShriek.subsingleton_H_shriek_proj
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T14:19:21.053196+00:00
-- url     : https://prove2.me/submissions/253b169f-ae86-44f2-a92b-148c5b65e3a6

import Mathlib
import Definitions.hex_24.hex_19.Def_WeilConjectures_Etale_CohColimEtaleHeavy1
import Definitions.hex_16.hex_fa.Def_WeilConjectures_Etale_TorsionColimitGlobalSectionsHeavy2
import Theorems.hex_82.hex_99.Thm_WeilConjectures_Etale_RfShriek_exists_closure_subscheme
import Theorems.hex_a7.hex_86.Thm_WeilConjectures_Etale_RfShriek_isConstructibleTorsion_shriek_of_isConstructible
import Theorems.hex_6c.hex_60.Thm_WeilConjectures_Etale_RfShriek_subsingleton_H_shriek_of_closed
import Theorems.hex_30.hex_e2.Thm_WeilConjectures_Etale_RfShriek_subsingleton_H_shriek_of_ell
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.RfShriek.subsingleton_H_shriek_proj`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.RfShriek

open WeilConjectures.Etale WeilConjectures.Etale.HenselPair
open WeilConjectures.Etale.ProperBaseChangeP1 WeilConjectures.Etale.LambdaInj
open WeilConjectures.Etale.P1BaseChange
open WeilConjectures.TraceFormula

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Cohomology of $j_!F$ on a projective scheme vanishes above twice $\dim U$ -/
theorem _root_.solution {K : Type} [Field K] [IsAlgClosed K] {U P : Scheme.{0}}
    (j : U ⟶ P) [IsOpenImmersion j] (g : P ⟶ Spec (.of K)) [IsProper g] {N0 : ℕ}
    (a : P ⟶ Proj.PS K N0) [IsClosedImmersion a] (d : ℕ) (hd : topologicalKrullDim U ≤ d)
    (ℓ : ℕ) (hℓ : (ℓ : K) ≠ 0) (F : SmallEtaleAbelianSheaf U) (N : ℕ)
    (hN : (ℓ ^ N) • 𝟙 F = 0) (r : ℕ) (hr : 2 * d < r) :
    Subsingleton (SmallEtaleCohomology P ((shriek j).obj F) r) := by
  have : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian g
  have : CompactSpace P := QuasiCompact.compactSpace_of_compactSpace g
  have : QuasiSeparatedSpace P := quasiSeparatedSpace_of_quasiSeparated g
  have : IsNoetherian P := {}
  have : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian (j ≫ g)

  have hc : ∀ G : SmallEtaleAbelianSheaf U, IsConstructibleTorsion G → (ℓ ^ N) • 𝟙 G = 0 →
      Subsingleton (Ext (freeSheaf (smallEtaleSiteTopology P) (topEtale P))
        ((shriek j).obj G) r) := by
    intro G hG hNG
    have h : Subsingleton (SmallEtaleCohomology P ((shriek j).obj G) r) :=
      subsingleton_H_shriek_of_ell j ℓ d (fun G' hG' hℓG' r' hr' ↦ by
        obtain ⟨Z, ι, hι, hsub, hdimZ⟩ := exists_closure_subscheme j g
        have := hι
        exact subsingleton_H_shriek_of_closed j ι hsub (ι ≫ a) (hdimZ.trans hd) ℓ hℓ G'
          (isConstructibleTorsion_shriek_of_isConstructible j hG') hℓG' r' hr') N G hG hNG r hr
    exact (P1Proper.ElemFib.extTopEquiv _ r).injective.subsingleton
  suffices H : Subsingleton (Ext (freeSheaf (smallEtaleSiteTopology P) (topEtale P))
      ((shriek j).obj F) r) from
    (P1Proper.ElemFib.extTopEquiv _ r).symm.injective.subsingleton
  refine subsingleton_of_forall_eq 0 fun ξ ↦ ?_
  have hℓ0 : ℓ ≠ 0 := fun h ↦ hℓ (by rw [h, Nat.cast_zero])
  have hF : IsTorsionSheaf F :=
    LambdaInj.isTorsionSheaf_of_nsmul_id (pow_pos (Nat.pos_of_ne_zero hℓ0) N) hN
  obtain ⟨Kc, _, _, D, c, ⟨hcol⟩, ⟨e⟩, hD⟩ := TorsionColim.exists_isColimit_constructible F hF
  let L := shriek j
  have : PreservesColimitsOfSize.{1, 1} L := (shriekAdj j).leftAdjoint_preservesColimits
  have hc' : IsColimit (L.mapCocone c) := isColimitOfPreserves L hcol
  obtain ⟨k, x, hx⟩ := (CohColim.extCommutes_topL r hc').surj (CohColim.push (L.map e.inv) ξ)
  have hx' : CohColim.push (L.map (c.ι.app k)) x = CohColim.push (L.map e.inv) ξ := hx
  let ι : D.obj k ⟶ F := c.ι.app k ≫ e.hom
  have hee : CohColim.push (L.map e.hom) (CohColim.push (L.map e.inv) ξ) = ξ := by
    rw [CohColim.push_push, ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
      CohColim.push_apply, Ext.comp_mk₀_id]
  have hξ : ξ = CohColim.push (L.map ι) x := by
    rw [Functor.map_comp, ← CohColim.push_push, hx']
    exact hee.symm

  let n := ℓ ^ N
  let Dk := D.obj k
  let qπ := cokernel.π (n • 𝟙 Dk)
  have hι0 : (n • 𝟙 Dk) ≫ ι = 0 := by
    rw [Preadditive.nsmul_comp, Category.id_comp, ← Category.comp_id ι, ← Preadditive.comp_nsmul,
      hN, comp_zero]
  let ι' : cokernel (n • 𝟙 Dk) ⟶ F := cokernel.desc _ ι hι0
  have hqι : qπ ≫ ι' = ι := cokernel.π_desc _ _ _
  have hD' : IsConstructibleTorsion (cokernel (n • 𝟙 Dk)) :=
    isConstructibleTorsion_cokernel _ (hD k) (hD k)
  have hnD' : n • 𝟙 (cokernel (n • 𝟙 Dk)) = 0 := by
    rw [← cancel_epi qπ, comp_zero, Preadditive.comp_nsmul, Category.comp_id,
      ← Category.id_comp qπ, ← Preadditive.nsmul_comp, cokernel.condition]
  have h0 := hc _ hD' hnD'
  rw [hξ, ← hqι, L.map_comp, ← CohColim.push_push,
    Subsingleton.elim (CohColim.push (L.map qπ) x) 0, map_zero]

end WeilConjectures.Etale.RfShriek
end

end
