-- Prove2me | Theorems.hex_20.hex_ad.Thm_GlobalTheory_HeckeTrace_isHecke_hecke
-- name    : GlobalTheory.HeckeTrace.isHecke_hecke
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:09:56.18188+00:00
-- url     : https://prove2.me/theorems/20adf1a8-1c0b-525b-8ff0-3b641841b9ec
-- title:
--   Hecke Trace: is Hecke hecke
-- statement:
--   The Hecke Trace construction uses the is Hecke hecke property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckeTraceDefiniteFormEqSumConjClasses.lean#L76-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckeTraceDefiniteFormEqSumConjClasses.lean#L76-L79

import Mathlib
import Definitions.hex_69.hex_1a.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_TraceDefinitePairsEqAutomorphicTrace
import Definitions.hex_b6.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateEigenSubDegreeEq
import Definitions.hex_0e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldedEqOrbitalReps
import Definitions.hex_e6.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDoubleCosetDefiniteHermitianFormLevelStatement
import Definitions.hex_96.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteFormStabilizerFiniteAwayFromPStatement
import Definitions.hex_4e.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeTestProductSupportFiniteLeftCosetsStatement
import Definitions.hex_c4.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimilitudePairAdelicProdUnramifiedEmbeddingInjec
import Definitions.hex_39.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeTraceDefiniteFormEqSumConjClasses
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out
import Theorems.hex_db.hex_37.Thm_GlobalTheory_ZH_WeightBound_support

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.HeckeTrace
variable {Γ H V : Type} [Group Γ] [Group H] [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.HeckeTrace.isHecke_hecke (ι : Γ →* H) (K : Subgroup H) (ξ : Representation ℂ Γ V) (F : H → ℂ)
    (hF : ∀ k ∈ K, ∀ k' ∈ K, ∀ g, F (k * g * k') = F g)
    (hs : (Function.support (fun q : H ⧸ K => F q.out)).Finite) :
    GlobalTheory.LKDef.HeckeTraceForms.IsHecke ι K ξ F (hecke ι K ξ F hF hs) := by sorry
