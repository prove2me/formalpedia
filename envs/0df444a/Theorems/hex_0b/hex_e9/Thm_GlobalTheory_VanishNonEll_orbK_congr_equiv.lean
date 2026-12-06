-- Prove2me | Theorems.hex_0b.hex_e9.Thm_GlobalTheory_VanishNonEll_orbK_congr_equiv
-- name    : GlobalTheory.VanishNonEll.orbK_congr_equiv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:11:16.017566+00:00
-- url     : https://prove2.me/theorems/0be93ce9-2134-5f86-ba22-9dd33686eb3c
-- title:
--   Vanish Non Ell: orb K congr equiv
-- statement:
--   The Vanish Non Ell construction uses the orb K congr equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentralSimpleAlgebraEmbeddingsConjugate.lean#L48-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentralSimpleAlgebraEmbeddingsConjugate.lean#L48-L116

import Mathlib
import Definitions.hex_69.hex_1a.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_TraceDefinitePairsEqAutomorphicTrace
import Definitions.hex_e4.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointSide
import Definitions.hex_93.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MaxWeightGL1EqOne
import Definitions.hex_d9.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyAlgHomEqMapMinpoly
import Definitions.hex_21.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyDvdPowOfAevalEqZero
import Definitions.hex_f7.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbKEqZeroOfCharpolyNotSeparable
import Definitions.hex_67.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbKEqZeroOfCusp
import Definitions.hex_39.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolEqIdxRatio
import Definitions.hex_69.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraicRealisationHolomorphicMap
import Definitions.hex_2b.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralSimpleAlgebraEmbeddingsConjugate
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKDef
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.VanishNonEll
open GlobalTheory.BCT GlobalTheory.BCT.OrbProd GlobalTheory.LKCount GlobalTheory.LKCount.OrbKProd
variable {A B : Type} [Group A] [Group B]

theorem GlobalTheory.VanishNonEll.orbK_congr_equiv (e : A ≃* B) (K : Subgroup A) (δ : A) (F : A → ℂ)
    (hinv : ∀ t ∈ twCent (MonoidHom.id B) (e δ), ∀ k ∈ K.map e.toMonoidHom, ∀ x,
      oTerm (MonoidHom.id B) (K.map e.toMonoidHom) (twCent (MonoidHom.id B) (e δ) ⊓ K.map e.toMonoidHom) (e δ)
          (fun z => F (e.symm z)) (t * x * k) =
        oTerm (MonoidHom.id B) (K.map e.toMonoidHom) (twCent (MonoidHom.id B) (e δ) ⊓ K.map e.toMonoidHom) (e δ)
          (fun z => F (e.symm z)) x) :
    orbK (MonoidHom.id A) K δ F = orbK (MonoidHom.id B) (K.map e.toMonoidHom) (e δ) (fun z => F (e.symm z)) := by sorry
