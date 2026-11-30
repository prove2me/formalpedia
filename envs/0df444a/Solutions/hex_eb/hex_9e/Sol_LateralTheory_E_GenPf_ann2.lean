-- Prove2me | solution 1 for LateralTheory.E.GenPf.ann2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:53:15.013826+00:00
-- url     : https://prove2.me/submissions/d5652077-0626-4c25-a103-d1e11436586e

import Definitions.hex_f9.hex_c3.Def_Development_EtaleCohomology_EtaleSheaves_UliftSmulEq
import Definitions.hex_75.hex_36.Def_Development_EtaleCohomology_EtaleSheaves_ResSmulGen
import Theorems.hex_ce.hex_20.Thm_LateralTheory_E_GenPf_ann

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.MulPf LateralTheory.E.TwistTrivial
open LateralTheory LateralTheory.E LateralTheory.E.GenPf
namespace LateralTheory.E.GenPf
theorem _root_.solution {q : ℕ} (j l : ℤ) {X : Scheme.{0}} (ζ : Prim q Γ(X, ⊤)) (c d : ULift.{1} (ZMod q))
    (h : c • twGen j ζ = d • twGen j ζ) : c • twGen l ζ = d • twGen l ζ := by
  rw [← sub_eq_zero, ← sub_smul] at h ⊢
  exact ann j l ζ _ h
end LateralTheory.E.GenPf
