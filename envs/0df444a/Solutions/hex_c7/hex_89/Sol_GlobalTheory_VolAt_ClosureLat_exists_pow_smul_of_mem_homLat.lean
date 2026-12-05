-- Prove2me | solution 1 for GlobalTheory.VolAt.ClosureLat.exists_pow_smul_of_mem_homLat
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:14:21.242439+00:00
-- url     : https://prove2.me/submissions/9fd00e82-0e31-4657-899e-f6ae0c974808

import Mathlib
import Definitions.hex_93.hex_ca.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_FdOfCharts
import Definitions.hex_0b.hex_da.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesLaw
import Definitions.hex_5a.hex_71.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesTrivial
import Definitions.hex_24.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NatCastMemOfPlace
import Definitions.hex_dd.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemHomLat
import Definitions.hex_96.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemClosureIffMapMemMatrixHomLatticeCompletion
import Theorems.hex_68.hex_ca.Thm_GlobalTheory_VolAt_ClosureLat_exists_pow_smul_matrix
import Theorems.hex_61.hex_20.Thm_GlobalTheory_VolAt_ClosureLat_mem_colSpan_iff_mulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.VolAt
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Matrix
open GlobalTheory.VolAt.ClosureLat
variable {W Qq : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq] [Algebra W Qq]
  [IsFractionRing W Qq]
theorem solution {ϖ : W} (hp : Irreducible ϖ) {k k' : ℕ}
    (a : Matrix (Fin k) (Fin k) Qq) (b : Matrix (Fin k') (Fin k') Qq) (ha : IsUnit a.det) :
    ∃ m : ℕ, ∀ t ∈ homLat W (colSpan W a) (colSpan W b), ∃ M : Matrix (Fin k') (Fin k) W,
      algebraMap W Qq (ϖ ^ m) • t = M.map (algebraMap W Qq) := by
  obtain ⟨e₁, B, hB⟩ := exists_pow_smul_matrix (W := W) hp b
  obtain ⟨e₂, A, hA⟩ := exists_pow_smul_matrix (W := W) hp a⁻¹
  refine ⟨e₁ + e₂, fun t ht => ?_⟩
  have hcol : ∀ c, ∃ v : Fin k' → W, t *ᵥ (fun i => a i c) = b *ᵥ (fun i => algebraMap W Qq (v i)) :=
    fun c => (mem_colSpan_iff_mulVec (W := W) b _).1 (ht _ (Submodule.subset_span ⟨c, rfl⟩))
  choose v hv using hcol
  have hta : t * a = b * (Matrix.of fun i c => v c i : Matrix (Fin k') (Fin k) W).map (algebraMap W Qq) := by
    ext i c
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using congrFun (hv c) i
  have ht' : t = b * (Matrix.of fun i c => v c i : Matrix (Fin k') (Fin k) W).map (algebraMap W Qq) * a⁻¹ := by
    rw [← hta, Matrix.mul_assoc, Matrix.mul_nonsing_inv a ha, Matrix.mul_one]
  refine ⟨B * (Matrix.of fun i c => v c i : Matrix (Fin k') (Fin k) W) * A, ?_⟩
  rw [Matrix.map_mul, Matrix.map_mul, ← hB, ← hA, ht']
  simp only [Matrix.smul_mul, Matrix.mul_smul, pow_add, map_mul, smul_smul]
  rw [mul_comm (algebraMap W Qq (ϖ ^ e₁))]
