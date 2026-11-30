-- Prove2me | Theorems.hex_0c.hex_bf.Thm_Gp91_GlobalTheory_CWDeriv_dsigW_comb
-- name    : Gp91.GlobalTheory.CWDeriv.dsigW_comb
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T01:49:14.227157+00:00
-- url     : https://prove2.me/theorems/0cbf294b-66b4-4deb-a95f-61908b4991c2
-- title:
--   CWDeriv: dsig W comb
-- statement:
--   The CWDeriv construction uses the dsig W comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/PieriRules/ThetaBesselIsometries/FrechetContinuousContinuousOnOrbitHasDerivAt.lean#L137-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/PieriRules/ThetaBesselIsometries/FrechetContinuousContinuousOnOrbitHasDerivAt.lean#L137-L148

import Mathlib
import Definitions.hex_d0.hex_c0.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_Imports
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_4f.hex_f8.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_DerivedActionDiscreteSeriesPropertiesStatement
import Definitions.hex_27.hex_32.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdjointInverseTranslate_AnaHpartUnique
import Definitions.hex_96.hex_7d.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_IsDSOfIsDG
import Definitions.hex_97.hex_f5.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_FrechetContinuousContinuousOnOrbitHasDerivAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Gp91
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open Gp91.GlobalTheory Gp91.GlobalTheory.CWDeriv
open Filter Topology PI.UpqRep
open scoped ContDiff
variable {k r : ℕ}

theorem Gp91.GlobalTheory.CWDeriv.dsigW_comb {R : Rep k r} (hD : DerFacts R) (W : List (Mx k r)) (hW : ∀ X ∈ W, InLieHpk k r X)
    (a : ℂ) {x y z : R.H} (hx : x ∈ R.sm) (hy : y ∈ R.sm) (hz : z ∈ R.sm) :
    dsigW (k := k) (r := r) R.σ W (a • (x - y) - z) =
      a • (dsigW (k := k) (r := r) R.σ W x - dsigW (k := k) (r := r) R.σ W y) - dsigW (k := k) (r := r) R.σ W z := by sorry
