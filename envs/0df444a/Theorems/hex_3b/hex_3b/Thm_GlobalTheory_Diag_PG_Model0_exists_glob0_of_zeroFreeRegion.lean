-- Prove2me | Theorems.hex_3b.hex_3b.Thm_GlobalTheory_Diag_PG_Model0_exists_glob0_of_zeroFreeRegion
-- name    : GlobalTheory.Diag.PG.Model0.exists_glob0_of_zeroFreeRegion
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T13:17:54.803549+00:00
-- url     : https://prove2.me/theorems/3b3b6051-bc8d-52f8-9ab6-f7219b8a20ba
-- title:
--   Model0: exists glob0 of zero Free Region
-- statement:
--   The Model0 construction uses the exists glob0 of zero Free Region property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/GlobalRowsOfSizeParameters.lean#L252-L313
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/GlobalRowsOfSizeParameters.lean#L252-L313

import Mathlib
import Definitions.hex_b8.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ToGlob0
import Definitions.hex_86.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_CosetExpUnique
import Definitions.hex_e7.hex_7d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowGat
import Definitions.hex_8d.hex_af.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowW
import Definitions.hex_bc.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyRecordOfLocStage
import Definitions.hex_5b.hex_58.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsRecordOverChoices
import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Definitions.hex_e7.hex_7d.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_FourMulQLeCondN
import Definitions.hex_79.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GlobalRowsOfSizeParameters
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Diag GlobalTheory.Diag.PG GlobalTheory.Diag.PG.Model0
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
open Formalism.MainNotions.Inhab Formalism.L2.GlobalTheoryTheory GlobalTheory.EX GlobalTheory.FieldSize GlobalTheory.FinalJoin GlobalTheory.FinalJoin2 GlobalTheory.RunJoin GlobalTheory.Mem GlobalTheory.EX.OB

theorem GlobalTheory.Diag.PG.Model0.exists_glob0_of_zeroFreeRegion (p1 : GlobalTheory.Mem.An.ExplZeta) (p2 : GlobalTheory.Mem.An.ExplChi) (p3 : GlobalTheory.Mem.An.LogDerOne)
    (p4 : GlobalTheory.Mem.An.ZeroCount) (p5 : Formalism.ZeroFreeDirichlet.ZFRDirichlet) (p6 : GlobalTheory.Mem.An.TZRat) (p7 : GlobalTheory.Mem.An.PageThm)
    (p8 : GlobalTheory.Mem.An.Jutila) (p9 : GlobalTheory.Mem.An.QuadraticHeckeZeroEstimates) (hR : GlobalTheory.NT.RayField)
    (eps CD x : ℝ) (he : 0 < eps) (he52 : eps < 1 / 52) (hCD : 0 < CD) :
    ∃ (y : ℝ) (D : D7), x ≤ y ∧ Glob0 D y eps CD 10 ∧ (∃ τ, Top D τ) ∧ ∃ τ, ¬ Top D τ := by sorry
