-- Prove2me | Theorems.hex_48.hex_0d.Thm_GlobalTheory_T_twisted_chain_chart_level_characters_rational
-- name    : GlobalTheory.T.twisted_chain_chart_level_characters_rational
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-17T22:45:23.17875+00:00
-- url     : https://prove2.me/theorems/480d4ea0-2740-52f1-b40d-1878e0a90ed7
-- title:
--   T: twisted chain chart level characters rational
-- statement:
--   The T construction uses the twisted chain chart level characters rational property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TwistedChainChartLevelCharactersRationalStatement.lean#L16-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TwistedChainChartLevelCharactersRationalStatement.lean#L16-L23

import Mathlib
import Definitions.hex_ad.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistedChainChartLevelCharactersRational
import Mathlib
import Definitions.hex_a1.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TiedColumnData
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_93.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedVectorEqOfStandardData
import Definitions.hex_4a.hex_bf.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ComparisonZeroEmbedding
import Definitions.hex_75.hex_d8.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_ClsChartedLabAt
import Definitions.hex_e0.hex_20.Def_Formalism_SharpRestriction_GrowthBounds_TwistedLevelAgreement_StepInTwK
import Definitions.hex_c8.hex_bf.Def_Formalism_SharpRestriction_GrowthBounds_BaseLevels_LevelsGEmpty
import Definitions.hex_fa.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelsTwG
import Definitions.hex_a3.hex_57.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistedChainChartLevelCharactersRationalStatement
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_d0.hex_31.Thm_GlobalTheory_EX_HostVal_one_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.G Formalism.L2.G Formalism.MainNotions.G.CmpJ Formalism.L2.Forms Formalism.UG
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.twisted_chain_chart_level_characters_rational : ∀ {K : Ctx} {B : Base} {f : Fr B.toPre} {T : TwDat B} (w : ColW B f T), K.Over B.toPre → Forced K B T → Pinned K B f T w →
    ∀ (Z : w.Lt) (t : ColumnDataSplitPrimes K w Z) (Wt : Set B.places.Pl) (nch : NChoice (w.D Z)) (n : NchT w Z Wt nch),
    V4.MuIsW (w.st Z) f T Wt w.I.xi →
    ∀ (tt : Formalism.L2.Forms.SymmetricTwistedColumnsAtPrimes n.tp t.C (w.tw Z)), TC.StdTw w.I w.l Z w.l0 tt →
    ∀ (u : (w.D Z).what₂.Word) (μ : (w.D Z).what₂.Tup) (hμ : μ ≠ (w.D Z).what₂.mu0) (j : ℕ) (hj : j + 1 ≤ (w.D Z).R.m)
      (β : tt.ch.Ch u μ (j + 1)),
      Formalism.L2.G.Cmp.ChiRatAll (tt.forms.ch u μ hμ (j + 1) (Formalism.MainNotions.G.CmpJ.AgreeLv.one_le j) hj β).lev (w.D Z).what₂.embLL := by sorry
