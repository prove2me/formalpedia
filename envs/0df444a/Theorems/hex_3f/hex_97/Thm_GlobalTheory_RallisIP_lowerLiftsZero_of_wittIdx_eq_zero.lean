-- Prove2me | Theorems.hex_3f.hex_97.Thm_GlobalTheory_RallisIP_lowerLiftsZero_of_wittIdx_eq_zero
-- name    : GlobalTheory.RallisIP.lowerLiftsZero_of_wittIdx_eq_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T16:00:04.323597+00:00
-- url     : https://prove2.me/theorems/3f97828e-799a-50cb-976b-8867abddeac8
-- title:
--   Rallis IP: lower Lifts Zero of witt Idx eq zero
-- statement:
--   The Rallis IP construction uses the lower Lifts Zero of witt Idx eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/LowerLiftsZeroOfWittIdxEqZero.lean#L78-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/LowerLiftsZeroOfWittIdxEqZero.lean#L78-L81

import Mathlib
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_03.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfAutomorphicEmbedding
import Definitions.hex_52.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EisValueAtIffEisPoleLE
import Definitions.hex_20.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeOfIsotropicSignature
import Definitions.hex_30.hex_4b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SphericalZero
import Definitions.hex_7e.hex_7d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LowerLiftsZeroOfWittIdxEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate
open MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.Eis GlobalTheory.Cusp
open GlobalTheory.Mem.Th (InfF CptF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RallisIP
variable {D : D7} {A B : HSp D}

theorem GlobalTheory.RallisIP.lowerLiftsZero_of_wittIdx_eq_zero (h : Formalism.MainNotions.SchurIrreducible.wittIdx B = 0) (m : Measure (GA D A)) (ψ : AddChar (AF D.host.F) ℂ)
    (χA χB : (AE D)ˣ →* Circle) (π : Submodule ℂ (GA D A → ℂ)) : LowerLiftsZero m ψ B χA χB π := by sorry
