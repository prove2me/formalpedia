-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame.Comm.mulBy_glued_le_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:08:23.174137+00:00
-- url     : https://prove2.me/submissions/bba8dfc5-6946-4f26-af62-0abbefe677d6

import Mathlib
import Definitions.hex_07.hex_11.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PlaceEqOneOfNotMem
import Definitions.hex_10.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GluedLatticeFiniteIndex
import Theorems.hex_dc.hex_76.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_LocFrame_Comm_mulBy_apply
import Theorems.hex_3e.hex_3c.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_LocFrame_iInf_locAt_frame_one
import Theorems.hex_d7.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_LocFrame_mem_locAt_frame
import Theorems.hex_34.hex_6c.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_LocFrame_mem_locAt_frame_one
import Theorems.hex_cb.hex_42.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_LocFrame_place_mul_le_one
import Theorems.hex_33.hex_ff.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_LocFrame_place_sum_le_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix IsDedekindDomain GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame.Comm
variable {L : Type} [Field L] [NumberField L] {n : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame.Comm
theorem _root_.solution (T : FinitePlace L → Matrix (Fin n) (Fin n) L) {a : 𝓞 L}
    (ha : ∀ (w : FinitePlace L) (i j : Fin n), w ((a : L) * T w i j) ≤ 1) :
    (glued T).toAddSubgroup.map (mulBy a) ≤ (frame (1 : Matrix (Fin n) (Fin n) L)).toAddSubgroup := by
  rintro _ ⟨x, hx, rfl⟩
  have hx' : x ∈ glued T := hx
  show mulBy a x ∈ frame (1 : Matrix (Fin n) (Fin n) L)
  rw [← iInf_locAt_frame_one, Submodule.mem_iInf]
  intro w
  obtain ⟨y, hy, hxy⟩ := mem_locAt_frame.1 ((Submodule.mem_iInf _).1 hx' w)
  refine mem_locAt_frame_one.2 fun i => ?_
  rw [mulBy_apply, hxy, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine place_sum_le_one w Finset.univ _ fun j _ => ?_
  rw [← mul_assoc]
  exact place_mul_le_one w (ha w i j) (hy j)
end GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame.Comm
