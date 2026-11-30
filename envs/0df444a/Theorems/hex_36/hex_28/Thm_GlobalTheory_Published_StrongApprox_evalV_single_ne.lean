-- Prove2me | Theorems.hex_36.hex_28.Thm_GlobalTheory_Published_StrongApprox_evalV_single_ne
-- name    : GlobalTheory.Published.StrongApprox.evalV_single_ne
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:32:28.922044+00:00
-- url     : https://prove2.me/theorems/362804b5-142c-512a-9dbc-75a9ca2331b9
-- title:
--   Strong Approx: eval V single ne
-- statement:
--   The Strong Approx construction uses the eval V single ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/NotIsCompactUnivFv.lean#L121-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/NotIsCompactUnivFv.lean#L121-L125

import Mathlib
import Definitions.hex_df.hex_82.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedWeil
import Definitions.hex_c0.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CmDataIsCMExtAndGramIsHermND
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField
open scoped TensorProduct
open GlobalTheory GlobalTheory.Published
open GlobalTheory.Published.StrongApprox
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]

theorem GlobalTheory.Published.StrongApprox.evalV_single_ne {v w : HeightOneSpectrum (𝓞 F)} (h : w ≠ v) (y : Fv F v) :
    evalV F w (singleV F v y) = 0 := by sorry
