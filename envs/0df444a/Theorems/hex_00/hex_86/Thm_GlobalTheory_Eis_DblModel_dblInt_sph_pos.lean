-- Prove2me | Theorems.hex_00.hex_86.Thm_GlobalTheory_Eis_DblModel_dblInt_sph_pos
-- name    : GlobalTheory.Eis.DblModel.dblInt_sph_pos
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:33:32.262412+00:00
-- url     : https://prove2.me/theorems/0086f790-f6b6-5a40-b1a4-1ef8c4be6344
-- title:
--   Dbl Model: dbl Int sph pos
-- statement:
--   The Dbl Model construction uses the dbl Int sph pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/ConstOneMemCuspFormsOfAnisotropic.lean#L81-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/ConstOneMemCuspFormsOfAnisotropic.lean#L81-L102

import Mathlib
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_1e.hex_b7.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasChr
import Definitions.hex_aa.hex_82.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_EisRegularAtOfEisPoleLE
import Definitions.hex_e2.hex_68.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IntegrableOfIsAniso
import Definitions.hex_e7.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsHaarZetaValueAt
import Definitions.hex_49.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsArchEquivEq
import Definitions.hex_31.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ConstOneMemCuspFormsOfAnisotropic
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped NNReal ComplexConjugate Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Filter Topology Set Metric MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.Pj GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.Cont
open GlobalTheory.Mem.Th (InfF CptF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Eis GlobalTheory.Eis.DblModel
variable {D : D7} {V : HSp D}

theorem GlobalTheory.Eis.DblModel.dblInt_sph_pos (hP : Published.DoublingMethod) (h0 : 0 < V.rank) (hA : IsAniso V) (hV : V.SigOK)
    {a : GL (Fin V.rank) (AE D)} (ha : IsMaj V a) (hI : HasIwasawa D.sp.cm.sig (dblSp V).gram (Khat V a))
    (m : Measure (GA D V)) [m.IsHaarMeasure] {σ : ℝ} (hσ : (V.rank : ℝ) / 2 < σ) :
    0 < (dblInt V 1 m (eis V (sph V a σ)) 1 1).re := by sorry
