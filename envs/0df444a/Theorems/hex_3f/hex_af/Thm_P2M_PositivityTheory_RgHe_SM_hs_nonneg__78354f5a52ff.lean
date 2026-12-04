-- Prove2me | Theorems.hex_3f.hex_af.Thm_P2M_PositivityTheory_RgHe_SM_hs_nonneg__78354f5a52ff
-- name    : P2M_PositivityTheory_RgHe_SM_hs_nonneg__78354f5a52ff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T17:05:38.081529+00:00
-- url     : https://prove2.me/theorems/3fafeb2a-5cde-5483-bb68-446feb8a3544
-- title:
--   P2 M Positivity Theory Rg He SM hs nonneg  78354f5a52ff: P2 M Positivity Theory Rg He SM hs nonneg  78354f5a52ff
-- statement:
--   The P2 M Positivity Theory Rg He SM hs nonneg  78354f5a52ff construction uses the P2 M Positivity Theory Rg He SM hs nonneg  78354f5a52ff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/WordSpans/ContinuousUmInv.lean#L25-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/WordSpans/ContinuousUmInv.lean#L25-L26

import Definitions.hex_7c.hex_3a.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_WordSpans_WordSpan
import Definitions.hex_5f.hex_f8.Def_Development_WeilBound_CoreStatements_BranchingTraces_ContinuousEmb
import Definitions.hex_63.hex_cf.Def_Development_WeilBound_CoreStatements_OrbitDecayEstimates_CurveDerivativeDecay_LipschitzEstimate
import Definitions.hex_89.hex_50.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_WordSpans_ContinuousUmInv
import Theorems.hex_98.hex_77.Thm_P2M_Formalism_FourierDecayAlt_P_HaarUniquenessConjugation_hs_nonneg__00ab320385b4

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open PositivityTheory PositivityTheory.RgHe PositivityTheory.RgHe.SM
open Formalism.REAL Formalism.MainNotions.S PositivityTheory.UnitaryDecomposition Formalism.FourierDecayAlt.P.CapelliAbstractCharacter CompanionTheory.D.DSIC

theorem P2M_PositivityTheory_RgHe_SM_hs_nonneg__78354f5a52ff {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) : 0 ≤ hs M := by sorry

alias «PositivityTheory».«RgHe».«SM».«hs_nonneg'» := P2M_PositivityTheory_RgHe_SM_hs_nonneg__78354f5a52ff
