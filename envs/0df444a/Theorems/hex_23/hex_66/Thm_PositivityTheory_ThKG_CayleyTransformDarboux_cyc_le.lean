-- Prove2me | Theorems.hex_23.hex_66.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_cyc_le
-- name    : PositivityTheory.ThKG.CayleyTransformDarboux.cyc_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T07:59:00.889301+00:00
-- url     : https://prove2.me/theorems/236655c2-f0a9-4e11-9e1b-a70b21baee84
-- title:
--   Cayley Transform Darboux: cyc le
-- statement:
--   The Cayley Transform Darboux construction uses the cyc le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ToralCohomology/ShiftLow.lean#L196-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ToralCohomology/ShiftLow.lean#L196-L226

import Definitions.hex_19.hex_db.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreMain
import Definitions.hex_40.hex_1c.Def_Development_WeilBound_ThetaLifts_LocalTheory_ToralCohomology_ShiftLow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open FockH1Action PositivityTheory.KReal
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.CayleyTransformDarboux
variable {ι I M : Type} [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I] [AddCommGroup M] [Module ℂ M]

theorem PositivityTheory.ThKG.CayleyTransformDarboux.cyc_le {act : (ι → Matrix I I ℂ) →ₗ[ℂ] Module.End ℂ M} (hL : Lie act) {sb pos z : I → I → Prop}
    (sbt : ∀ a b c, sb a b → sb b c → sb a c) (sbr : ∀ a, sb a a) (psb : ∀ a b, pos a b → sb a b) (h : I → ℝ)
    (hp : ∀ a b, pos a b → h b ≤ h a) (hz : ∀ a b, z a b → sb a b ∧ h a = h b)
    (hc : ∀ a b, sb a b → h b ≤ h a → (a = b ∨ pos a b) ∨ z a b) {Λ : ι → I → ℂ} {f : M}
    (hf : ∀ w a, act (un w a a) f = Λ w a • f) (hf' : ∀ w a b, pos a b → act (un w a b) f = 0) {N : Submodule ℂ M}
    (hfN : f ∈ N) (hN : ∀ w a b, z a b → ∀ x ∈ N, act (un w a b) x ∈ N) :
    ∃ W, f ∈ W ∧ W ≤ N ⊔ low (act (dg ι h)) (∑ w, ∑ a, h a * Λ w a) ∧ St act (alg ι sb) W := by sorry
