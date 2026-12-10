-- Prove2me | Theorems.hex_13.hex_ce.Thm_DiscreteGroups_T1_G_major_one
-- name    : DiscreteGroups.T1.G.major_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T08:27:05.906618+00:00
-- url     : https://prove2.me/theorems/13ce591f-3461-5932-a25d-bfc086a2ac41
-- title:
--   G: major one
-- statement:
--   The G construction uses the major one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/IntegrableOfBd.lean#L60-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/IntegrableOfBd.lean#L60-L76

import Definitions.hex_ab.hex_44.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_IntegralMulRightFd
import Definitions.hex_fa.hex_e7.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_LogAbsEqLogIdeleNorm
import Definitions.hex_a5.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieDerivativeL2InnerProduct
import Definitions.hex_53.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfIsOpenStab
import Definitions.hex_38.hex_cf.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PPrAut
import Definitions.hex_39.hex_fd.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_IntegrableOfBd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.all false
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC Formalism.L2.Host PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.Desc GlobalTheory.ExpDeriv
open DiscreteGroups DiscreteGroups.T1 DiscreteGroups.T1.G
attribute [local instance] borelH
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem DiscreteGroups.T1.G.major_one (v : ℝ → ℂ) {M R : ℝ} (hM : ∀ x, ‖v x‖ ≤ M) (hR : tsupport v ⊆ Metric.closedBall 0 R) (c : ℝ)
    {R' M' : ℝ} (hRR : R ≤ R') (hMM : M ≤ M') (hM0 : 0 ≤ M') (s t : ℝ) (ht : |t| ≤ 1) :
    ‖v (s + t * c)‖ ≤ M' * max 0 (min 1 (R' + |c| + 1 - |s|)) := by sorry
