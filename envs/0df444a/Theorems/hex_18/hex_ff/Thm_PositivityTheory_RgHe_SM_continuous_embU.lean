-- Prove2me | Theorems.hex_18.hex_ff.Thm_PositivityTheory_RgHe_SM_continuous_embU
-- name    : PositivityTheory.RgHe.SM.continuous_embU
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T17:06:12.759299+00:00
-- url     : https://prove2.me/theorems/18ffafe1-f9b5-543b-a988-6e351bc7572c
-- title:
--   SM: continuous emb U
-- statement:
--   The SM construction uses the continuous emb U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/WordSpans/ContinuousUmInv.lean#L252-L255
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/WordSpans/ContinuousUmInv.lean#L252-L255

import Definitions.hex_7c.hex_3a.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_WordSpans_WordSpan
import Definitions.hex_5f.hex_f8.Def_Development_WeilBound_CoreStatements_BranchingTraces_ContinuousEmb
import Definitions.hex_63.hex_cf.Def_Development_WeilBound_CoreStatements_OrbitDecayEstimates_CurveDerivativeDecay_LipschitzEstimate
import Definitions.hex_89.hex_50.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_WordSpans_ContinuousUmInv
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
variable {n : ℕ} {ε : Fin (n + 1) → Bool} {ε' : Fin n → Bool} {e : Fin n ⊕ Unit ≃ Fin (n + 1)}

theorem PositivityTheory.RgHe.SM.continuous_embU (hF : Fits ε ε' e) : Continuous (embU hF) := by sorry
