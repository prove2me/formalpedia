-- Prove2me | solution 1 for LinearMap.IsSymmetric.eigenvalues_last_eq_iInf_rayleighQuotient
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:46:38.022095+00:00
-- url     : https://prove2.me/submissions/0e4cbfa1-8d08-4040-86ae-1fd5552b037e

import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
import Theorems.hex_4a.hex_ef.Thm_LinearMap_bddBelow_range_rayleighQuotient
import Theorems.hex_ad.hex_44.Thm_LinearMap_IsSymmetric_hasEigenvalue_iInf_rayleigh
import Theorems.hex_bf.hex_de.Thm_LinearMap_IsSymmetric_rayleighQuotient_eigenvectorBasis
import Theorems.hex_44.hex_66.Thm_Matrix_singularValues_toEuclideanLin
attribute [local simp] Matrix.singularValues_toEuclideanLin



set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
open LinearMap.IsSymmetric
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [FiniteDimensional 𝕜 E] {T : E →ₗ[𝕜] E}
local notation "⟪" x ", " y "⟫" => inner 𝕜 x y
namespace LinearMap.IsSymmetric
theorem _root_.solution {n : ℕ} [Nontrivial E]
    (hT : T.IsSymmetric) (hn : Module.finrank 𝕜 E = n + 1) :
    hT.eigenvalues hn (Fin.last n) =
      ⨅ x : { x : E // x ≠ 0 }, LinearMap.rayleighQuotient T x := by
  have hle_left :
      hT.eigenvalues hn (Fin.last n) ≤
        ⨅ x : { x : E // x ≠ 0 }, LinearMap.rayleighQuotient T x := by
    have hinf :
        Module.End.HasEigenvalue T
          (⨅ x : { x : E // x ≠ 0 }, LinearMap.rayleighQuotient T x : ℝ) := by
      simpa [LinearMap.rayleighQuotient] using hT.hasEigenvalue_iInf_rayleigh
    obtain ⟨i, hi⟩ := hT.exists_eigenvalues_eq hn hinf
    have hiℝ :
        hT.eigenvalues hn i =
          (⨅ x : { x : E // x ≠ 0 }, LinearMap.rayleighQuotient T x) :=
      RCLike.ofReal_injective hi
    exact (hT.eigenvalues_antitone hn (Fin.le_last i)).trans_eq hiℝ
  have hle_right :
      (⨅ x : { x : E // x ≠ 0 }, LinearMap.rayleighQuotient T x) ≤
        hT.eigenvalues hn (Fin.last n) := by
    calc
      (⨅ x : { x : E // x ≠ 0 }, LinearMap.rayleighQuotient T x) ≤
          LinearMap.rayleighQuotient T (hT.eigenvectorBasis hn (Fin.last n)) := by
        have hx : hT.eigenvectorBasis hn (Fin.last n) ≠ 0 := by
          simpa using (hT.eigenvectorBasis hn).toBasis.ne_zero (Fin.last n)
        exact ciInf_le (bddBelow_range_rayleighQuotient T)
          ⟨hT.eigenvectorBasis hn (Fin.last n), hx⟩
      _ = hT.eigenvalues hn (Fin.last n) := by
        rw [hT.rayleighQuotient_eigenvectorBasis hn (Fin.last n)]
  exact le_antisymm hle_left hle_right
end LinearMap.IsSymmetric
