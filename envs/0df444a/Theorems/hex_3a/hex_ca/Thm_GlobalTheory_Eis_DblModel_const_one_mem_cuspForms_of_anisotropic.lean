-- Prove2me | Theorems.hex_3a.hex_ca.Thm_GlobalTheory_Eis_DblModel_const_one_mem_cuspForms_of_anisotropic
-- name    : GlobalTheory.Eis.DblModel.const_one_mem_cuspForms_of_anisotropic
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:33:38.535134+00:00
-- url     : https://prove2.me/theorems/3acae0c6-4a06-5557-a099-7f26b799c04d
-- title:
--   Dbl Model: const one mem cusp Forms of anisotropic
-- statement:
--   The Dbl Model construction uses the const one mem cusp Forms of anisotropic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/ConstOneMemCuspFormsOfAnisotropic.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/ConstOneMemCuspFormsOfAnisotropic.lean#L21-L22

import Mathlib
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_1e.hex_b7.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasChr
import Definitions.hex_aa.hex_82.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_EisRegularAtOfEisPoleLE
import Definitions.hex_e2.hex_68.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IntegrableOfIsAniso
import Definitions.hex_e7.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsHaarZetaValueAt
import Definitions.hex_49.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsArchEquivEq
import Definitions.hex_31.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ConstOneMemCuspFormsOfAnisotropic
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

theorem GlobalTheory.Eis.DblModel.const_one_mem_cuspForms_of_anisotropic (h : IsAniso V) (θ : InfF D) (A : CptF V) : (1 : GA D V → ℂ) ∈ Cusp.A0 θ V A := by sorry
