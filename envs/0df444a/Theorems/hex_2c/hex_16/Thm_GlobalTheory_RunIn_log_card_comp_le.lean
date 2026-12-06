-- Prove2me | Theorems.hex_2c.hex_16.Thm_GlobalTheory_RunIn_log_card_comp_le
-- name    : GlobalTheory.RunIn.log_card_comp_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T10:43:51.391901+00:00
-- url     : https://prove2.me/theorems/2c16d156-8081-52ce-88bc-65e5752bd04b
-- title:
--   Run In: log card comp le
-- statement:
--   The Run In construction uses the log card comp le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/LogCardComponentsLeAtGoodEmbedding.lean#L20-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/LogCardComponentsLeAtGoodEmbedding.lean#L20-L45

import Mathlib
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_GamAt
import Definitions.hex_37.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_NoCommonZeroSt
import Definitions.hex_bf.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SupGenTies
import Definitions.hex_e4.hex_1f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_LatOfLamSt
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_19.hex_93.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_LogCardCompUnfLe
import Definitions.hex_fb.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsClearingIntegersPrincipalDatumHostStatement
import Definitions.hex_e8.hex_83.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PrincipalDatumFgPerfectTracePairingStatement
import Definitions.hex_a6.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_NumericalConsequencesOfPinsStatement
import Definitions.hex_c0.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditionalStatement
import Definitions.hex_62.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaUniformisationComplexAbelianVarietyStatement
import Definitions.hex_39.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasseNormTheoremQuadraticExtensionStatement
import Definitions.hex_ef.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_LogCardComponentsLeAtGoodEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections GlobalTheory.RunIn
open GlobalTheory GlobalTheory.RunIn

theorem GlobalTheory.RunIn.log_card_comp_le : ∀ (D : D7) (T : Top D) (_h : LawsP T) (large₂ : SizeData₂ D) (j : ℕ) (_hj : InR D j) (w : WeightFamilies.Wt D j), ReciprocityTheory.ChartRestriction.G.PullbackSections.SupBoundPageRows D large₂ w → 2 ≤ large₂.sc.L → D.R.r ≤ w.n → 16 ≤ D.R.f → ∀ σ : T.Q.c.F →+* ℂ, GoodEmb T.Q.c σ → Real.log (Fintype.card (T.U j σ).Comp) ≤ 41 * Zb D large₂ ^ 2 := by sorry
