-- Prove2me | Theorems.hex_04.hex_07.Thm_CrystallineSemistableComparison_compM_of
-- name    : CrystallineSemistableComparison.compM_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T10:40:35.001676+00:00
-- url     : https://prove2.me/theorems/04072f0c-5bfb-51a3-95ec-c245506fd6e7
-- title:
--   Crystalline Semistable Comparison: comp M of
-- statement:
--   The Crystalline Semistable Comparison construction uses the comp M of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/SmoothGaloisGeometry/ConnectedSpacePullbackOfIsIntegral.lean#L37-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/SmoothGaloisGeometry/ConnectedSpacePullbackOfIsIntegral.lean#L37-L75

import Mathlib
import Definitions.hex_1f.hex_2a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_SmoothGaloisGeometry_IsOpenConnectedComponentOfNoetherianSpace
import Definitions.hex_3f.hex_c4.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_SmoothGaloisGeometry_RelDim
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_56.hex_28.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_SmoothGaloisGeometry_ConnectedSpacePullbackOfIsIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
open CrystallineSemistableComparison
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}

theorem CrystallineSemistableComparison.compM_of (G : Model l K → Prop)
    (hj : IsOpenImmersion (Spec.map (CommRingCat.ofHom (OK l K).subtype)))
    (hsub : ∀ M, G M → ∀ U : M.X.Opens, IsClosed (U : Set M.X) → G (M.sub U))
    (hN : ∀ M, G M → NoetherianSpace M.X)
    (hF : ∀ M, G M → GlobalTheory.IsNormalScheme M.X ∧ IsLocallyNoetherian M.X ∧ GeneralizingMap M.p ∧ Smooth M.q) :
    CompM G := by sorry
