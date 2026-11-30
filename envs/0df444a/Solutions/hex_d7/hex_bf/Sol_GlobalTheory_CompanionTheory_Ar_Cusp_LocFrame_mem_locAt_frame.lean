-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame.mem_locAt_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:41:37.764653+00:00
-- url     : https://prove2.me/submissions/8fc6b565-9984-4e04-883d-6131ad112cd1

import Mathlib
import Definitions.hex_2a.hex_d3.Def_Formalism_HermitianLattices_StatementLat
import Definitions.hex_b2.hex_ad.Def_Development_AutomorphicSpectrum_Definitions_SemilocalProjection_HidaSetting
import Definitions.hex_8c.hex_b9.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ExistsIntSmulIsAdicIntegralInTensorBasis
import Definitions.hex_07.hex_11.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PlaceEqOneOfNotMem
import Theorems.hex_66.hex_11.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_LocFrame_mem_locAt
import Theorems.hex_17.hex_b9.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_LocFrame_place_le_one_iff
import Theorems.hex_4f.hex_37.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_LocFrame_place_eq_one_of_notMem
import Theorems.hex_39.hex_63.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_LocFrame_mem_frame
import Theorems.hex_04.hex_83.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_LocFrame_exists_common_denom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix IsDedekindDomain
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame
variable {L : Type} [Field L] [NumberField L]
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame
theorem _root_.solution {v : FinitePlace L} {T : Matrix (Fin n) (Fin n) L} {x : Fin n → L} :
    x ∈ locAt v (frame T) ↔ ∃ y : Fin n → L, (∀ i, v (y i) ≤ 1) ∧ x = T *ᵥ y := by
  constructor
  · intro hx
    rw [mem_locAt] at hx
    obtain ⟨t, ht, htx⟩ := hx
    rw [mem_frame] at htx
    obtain ⟨z, hz⟩ := htx
    have ht0 : (t : L) ≠ 0 := by
      intro h0
      apply ht
      have : t = 0 := by exact_mod_cast h0
      rw [this]
      exact Ideal.zero_mem _
    refine ⟨fun i => (t : L)⁻¹ * z i, fun i => ?_, ?_⟩
    · rw [place_le_one_iff, map_mul, map_inv₀, place_eq_one_of_notMem v ht, inv_one, one_mul]
      exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ _
    · have e : (fun i => (t : L)⁻¹ * (z i : L)) = (t : L)⁻¹ • (fun i => (z i : L)) := by
        ext i
        simp
      rw [e, Matrix.mulVec_smul, ← hz]
      ext j
      simp [Algebra.smul_def, ht0]
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨t, z, ht, hz⟩ := exists_common_denom v hy
    rw [mem_locAt]
    refine ⟨t, ht, ?_⟩
    rw [mem_frame]
    refine ⟨z, ?_⟩
    rw [← Matrix.mulVec_smul]
    congr 1
    ext i
    rw [Pi.smul_apply, Algebra.smul_def]
    exact hz i
end GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame
