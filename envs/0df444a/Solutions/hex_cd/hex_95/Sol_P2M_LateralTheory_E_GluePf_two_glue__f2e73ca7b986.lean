-- Prove2me | solution 1 for P2M_LateralTheory_E_GluePf_two_glue__f2e73ca7b986
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:35:24.564834+00:00
-- url     : https://prove2.me/submissions/50338dc1-015b-4c61-befe-ce1d7376e6f3

import Definitions.hex_82.hex_fd.Def_Development_EtaleCohomology_EtaleSheaves_ProEqvPfA
import Definitions.hex_50.hex_23.Def_Development_EtaleCohomology_EtaleSheaves_GluePf
import Theorems.hex_c8.hex_36.Thm_LateralTheory_E_GluePf_ht_sub
import Theorems.hex_3a.hex_84.Thm_P2M_LateralTheory_E_GluePf_empty_pb__3cfe0ce7d821
import Theorems.hex_bb.hex_62.Thm_P2M_LateralTheory_E_GluePf_cover__90e667789573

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
theorem _root_.solution (hM : MV) (H : Hyp) (q : ℕ) (i : ℤ) {X : Scheme.{0}} (O1 O2 : X.Opens) (hd : ∀ p, p ∈ O1 → p ∉ O2)
    (hc : ∀ p, p ∈ O1 ∨ p ∈ O2) (n : ℤ) (a : Ht q (sch.obj O1) n i) (b : Ht q (sch.obj O2) n i) :
    ∃ x : Ht q (sch.obj X) n i, pull _ (sch.map O1.ι) _ _ x = a ∧ pull _ (sch.map O2.ι) _ _ x = b := by
  obtain ⟨δ, hex, -⟩ := hM H (ZMod q) (tw q i)
  have := empty_pb' O1 O2 hd
  have := ht_sub H q i n (pullback O1.ι O2.ι)
  exact (hex O1.ι O2.ι (cover' O1 O2 hc) n).1 a b (Subsingleton.elim _ _)
end LateralTheory.E.GluePf
