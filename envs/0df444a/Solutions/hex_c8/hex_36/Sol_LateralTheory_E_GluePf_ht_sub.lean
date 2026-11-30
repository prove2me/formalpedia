-- Prove2me | solution 1 for LateralTheory.E.GluePf.ht_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:31:35.488334+00:00
-- url     : https://prove2.me/submissions/e29d47e0-7617-482f-a985-eafd4236e3e8

import Definitions.hex_82.hex_fd.Def_Development_EtaleCohomology_EtaleSheaves_ProEqvPfA
import Definitions.hex_50.hex_23.Def_Development_EtaleCohomology_EtaleSheaves_GluePf
import Theorems.hex_42.hex_ac.Thm_LateralTheory_E_GluePf_sec_sub
import Theorems.hex_0d.hex_2f.Thm_LateralTheory_E_GluePf_pull_inj_of_initial

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.CoverCut LateralTheory.E.ProEqvPf
open LateralTheory LateralTheory.E LateralTheory.E.GluePf
namespace LateralTheory.E.GluePf
theorem _root_.solution (H : Hyp) (q : ℕ) (i n : ℤ) (X : Scheme.{0}) [IsEmpty X] : Subsingleton (Ht q (sch.obj X) n i) := by
  rcases lt_trichotomy n 0 with h | rfl | h
  · exact (H.a9 (ZMod q) (tw q i)).1 _ n h
  · obtain ⟨e, -⟩ := (H.a9 (ZMod q) (tw q i)).2
    have := sec_sub (tw q i) X
    exact ⟨fun a b => (e X).symm.injective (Subsingleton.elim _ _)⟩
  · constructor
    have key : ∀ x : Ht q (sch.obj X) n i, x = 0 := by
      intro x
      obtain ⟨Y, f, -, -, hf⟩ := H.a5 (ZMod q) X (tw q i) n h x
      exact pull_inj_of_initial (isInitialOfIsEmpty) f n x hf
    intro a b; rw [key a, key b]
end LateralTheory.E.GluePf
