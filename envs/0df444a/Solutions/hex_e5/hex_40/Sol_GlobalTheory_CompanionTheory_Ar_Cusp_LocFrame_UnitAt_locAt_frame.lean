-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame.UnitAt.locAt_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:59:25.233074+00:00
-- url     : https://prove2.me/submissions/2aaaebce-ee6d-4ce1-b8f1-c1d152a65ca0

import Mathlib
import Definitions.hex_2a.hex_d3.Def_Formalism_HermitianLattices_StatementLat
import Definitions.hex_b2.hex_ad.Def_Development_AutomorphicSpectrum_Definitions_SemilocalProjection_HidaSetting
import Definitions.hex_8c.hex_b9.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ExistsIntSmulIsAdicIntegralInTensorBasis
import Definitions.hex_07.hex_11.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PlaceEqOneOfNotMem
import Theorems.hex_33.hex_ff.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_LocFrame_place_sum_le_one
import Theorems.hex_cb.hex_42.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_LocFrame_place_mul_le_one
import Theorems.hex_d7.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_LocFrame_mem_locAt_frame
import Theorems.hex_34.hex_6c.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_LocFrame_mem_locAt_frame_one
import Theorems.hex_a2.hex_33.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_LocFrame_UnitAt_inv_le_one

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
namespace UnitAt
theorem _root_.solution {v : FinitePlace L} {T : Matrix (Fin n) (Fin n) L} (h : UnitAt v T) :
    locAt v (frame T) = locAt v (frame 1) := by
  have hdet : IsUnit T.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    have h2 := h.2
    rw [h0, FinitePlace.coe_apply, map_zero] at h2
    exact zero_ne_one h2
  have hrow : ∀ (M : Matrix (Fin n) (Fin n) L) (y : Fin n → L), (∀ i j, v (M i j) ≤ 1) →
      (∀ i, v (y i) ≤ 1) → ∀ i, v ((M *ᵥ y) i) ≤ 1 := by
    intro M y hM hy i
    simp only [Matrix.mulVec, dotProduct]
    exact place_sum_le_one v _ _ (fun k _ => place_mul_le_one v (hM i k) (hy k))
  ext x
  rw [mem_locAt_frame, mem_locAt_frame_one]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hrow T y h.1 hy
  · intro hx
    refine ⟨T⁻¹ *ᵥ x, hrow _ x h.inv_le_one hx, ?_⟩
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
end UnitAt
end GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame
