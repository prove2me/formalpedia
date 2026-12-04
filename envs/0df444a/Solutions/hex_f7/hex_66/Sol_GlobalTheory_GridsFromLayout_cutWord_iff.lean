-- Prove2me | solution 1 for GlobalTheory.GridsFromLayout.cutWord_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T06:30:22.787592+00:00
-- url     : https://prove2.me/submissions/c3829303-25bb-45d1-ac60-b89f3fa660a9

import Mathlib
import Definitions.hex_bc.hex_16.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OnePointBasisFundamentalDomainVolume
import Definitions.hex_9d.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WaveGridLiftGridOfLayoutNormaliserBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.GridsFromLayout
open Finset Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
noncomputable section
namespace GlobalTheory.GridsFromLayout
theorem _root_.solution (P : M.Par) (l0 : ℕ) (w : List C.Letter) :
    KB.CutWord P l0 w ↔ (∀ l ∈ w, I.OnCut P.u P.u' l0 l.2) ∧ w.Pairwise (fun l l' => 2 < |l.2 - l'.2|) := by
  unfold KB.CutWord
  rw [List.pairwise_iff_get]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun l hl => ?_, fun i j hij => h2 i j hij.ne⟩
    obtain ⟨i, rfl⟩ := List.get_of_mem hl
    exact h1 i
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => h1 _ (List.get_mem _ _), fun i j hij => ?_⟩
    rcases lt_or_gt_of_ne hij with h | h
    · exact h2 i j h
    · rw [abs_sub_comm]; exact h2 j i h
end GlobalTheory.GridsFromLayout
