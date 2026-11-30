-- Prove2me | solution 1 for GlobalTheory.LvT.KerLat.frame_unip
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:50:48.440889+00:00
-- url     : https://prove2.me/submissions/f0e30558-18f2-4889-99cd-bfba36766186

import Mathlib
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_4b.hex_e3.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LClosedeqLemmas
import Definitions.hex_6d.hex_13.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_NablaLTwist
import Definitions.hex_a6.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelPrimePowSmulMemValueLatticeErase
import Theorems.hex_94.hex_bf.Thm_GlobalTheory_LvT_KerLat_mulVec_std

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.KerLat
open MvPolynomial Formalism.GradedWeylDivisibility
open Formalism.BasicNotions
variable {q : ℕ} {F : Type} [Field F] {Lc : LocF q F} {n : ℕ}
namespace GlobalTheory.LvT.KerLat
theorem _root_.solution {Λ : Submodule Lc.O (Fin n → Lc.K)} {h : GL (Fin n) Lc.K} (hh : Lc.IsFrame n h Λ)
    (N : Matrix (Fin n) (Fin n) Lc.K) (hN : N * N = 0) (hO : ∀ a b, N a b ∈ Lc.O) :
    Lc.IsFrame n (h * unip N hN) Λ := by
  intro x
  rw [Units.val_mul, ← Matrix.mulVec_mulVec, hh]
  show (1 + N).mulVec x ∈ _ ↔ _
  rw [Matrix.add_mulVec, Matrix.one_mulVec]
  refine ⟨fun hx => ?_, fun hx => add_mem hx (mulVec_std N hO x hx)⟩
  have h2 := sub_mem hx (mulVec_std N hO _ hx)
  rwa [Matrix.mulVec_add, Matrix.mulVec_mulVec, hN, Matrix.zero_mulVec, add_zero, add_sub_cancel_right] at h2
end GlobalTheory.LvT.KerLat
