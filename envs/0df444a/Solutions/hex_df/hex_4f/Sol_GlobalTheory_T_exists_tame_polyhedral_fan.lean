-- Prove2me | solution 1 for GlobalTheory.T.exists_tame_polyhedral_fan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T14:31:22.366526+00:00
-- url     : https://prove2.me/submissions/6cde1b6d-5083-4c6d-aa89-660b2b464730

import Mathlib
import Definitions.hex_d3.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTamePolyhedralFan
import Mathlib
import Definitions.hex_82.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SiegelAtOfKnownTheorem
import Definitions.hex_c4.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTamePolyhedralFanStatement
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_4d.hex_5e.Thm_GlobalTheory_PolFan_TameZ_exists_tame
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.ShFam GlobalTheory.Models GlobalTheory.SiegLoc
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (g : ℕ) (φ : InvFun ℤ), IsPolFan id g φ → ∃ φs : InvFun ℤ, IsPolFan id g φs ∧ IsTame φs ∧ AgreesPsd g φs φ := by
  first | exact @GlobalTheory.PolFan.TameZ.exists_tame | exact GlobalTheory.PolFan.TameZ.exists_tame | (intros; apply GlobalTheory.PolFan.TameZ.exists_tame <;> assumption)
end _root_.GlobalTheory.T
