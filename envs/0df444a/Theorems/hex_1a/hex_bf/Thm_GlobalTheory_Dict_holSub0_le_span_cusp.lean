-- Prove2me | Theorems.hex_1a.hex_bf.Thm_GlobalTheory_Dict_holSub0_le_span_cusp
-- name    : GlobalTheory.Dict.holSub0_le_span_cusp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:11:27.790734+00:00
-- url     : https://prove2.me/theorems/1abf02c5-87ae-54a2-88a3-3ed7ca27becf
-- title:
--   Dict: hol Sub0 le span cusp
-- statement:
--   The Dict construction uses the hol Sub0 le span cusp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/UnfoldingConstantTermsAgreeAtGoodEmbeddings.lean#L26-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/UnfoldingConstantTermsAgreeAtGoodEmbeddings.lean#L26-L70

import Mathlib
import Definitions.hex_02.hex_09.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_DatEqZero
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_13.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointReducedFromTestRing
import Definitions.hex_e7.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedModuliAlgebraicLawsChartWeightIntegrality
import Definitions.hex_4e.hex_90.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ShortValTotOfPinned
import Definitions.hex_95.hex_60.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsDeltaDatumHigherLevel
import Definitions.hex_a4.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsEquivariantFunOnSpanningFamilies
import Definitions.hex_79.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelMapsClosed
import Definitions.hex_2a.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CuspFormsVanishingOffFramesLeSpanShortThetaStatement
import Definitions.hex_9c.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ShortThetaSeriesDominantWeightIsCuspFormStatement
import Definitions.hex_3d.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_UnfoldingConstantTermsAgreeAtGoodEmbeddings
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj GlobalTheory.Dict GlobalTheory.ClsVal
open scoped Classical
open GlobalTheory GlobalTheory.Dict
set_option maxHeartbeats 1000000

theorem GlobalTheory.Dict.holSub0_le_span_cusp : Formalism.MainNotions.ModuliIntegralCharts.H1.ChartIndepSt2 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Geo.Tor.Level H) (Xo : Moduli Dw l) (c : Coeff l) (r : ℕ) (U : ∀ σ : c.F →+* ℂ, Formalism.L2.PjFree.Unf Xo c σ r), 1 ≤ r → l.A = 1 → (∀ σ, GoodEmb c σ → Formalism.L2.PjFree.IsUnf (U σ)) → ∀ σ, GoodEmb c σ → (∀ k k', ((U σ).X k).Gm = ((U σ).X k').Gm ∧ ((U σ).X k).ξ0 = ((U σ).X k').ξ0) → (∀ k, HasPrinc ((U σ).X k) l.M) → ∀ (a : (E →+* ℂ) × ℕ → ℕ) (n : ℕ), Dom a n → LastPos Dw a → 4 * (Module.finrank ℚ E * r) + 4 ≤ n → (∀ k, ChiOne ((U σ).X k) (Formalism.L2.PjFree.laU (U σ) a n k)) → GlobalTheory.Dict.holSub0 (U σ).X (Formalism.L2.PjFree.laU (U σ) a n) ≤ Submodule.span ℂ (Formalism.L2.PjFree.rdU (U σ) '' (Formalism.L2.PjFree.cusp Xo c U a n : Set (Rul Xo c))) := by sorry
