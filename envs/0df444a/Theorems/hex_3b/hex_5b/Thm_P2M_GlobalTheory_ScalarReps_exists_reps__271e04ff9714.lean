-- Prove2me | Theorems.hex_3b.hex_5b.Thm_P2M_GlobalTheory_ScalarReps_exists_reps__271e04ff9714
-- name    : P2M_GlobalTheory_ScalarReps_exists_reps__271e04ff9714
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T10:12:37.576384+00:00
-- url     : https://prove2.me/theorems/3b5b7438-8dd8-550c-9c55-4fc97438943c
-- title:
--   P2 M Global Theory Scalar Reps exists reps  271e04ff9714: P2 M Global Theory Scalar Reps exists reps  271e04ff9714
-- statement:
--   The P2 M Global Theory Scalar Reps exists reps  271e04ff9714 construction uses the P2 M Global Theory Scalar Reps exists reps  271e04ff9714 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsConjHalfCosetRepsScalarDilation.lean#L161-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsConjHalfCosetRepsScalarDilation.lean#L161-L178

import Mathlib
import Definitions.hex_df.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NabBaseChange
import Definitions.hex_23.hex_97.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_ActsLinOfSplitLin
import Definitions.hex_2b.hex_d9.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FinPartDetAtInvInt
import Definitions.hex_a0.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualSplitComponentIsLatticeStabilizerEq
import Definitions.hex_48.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SmulMemLatO
import Definitions.hex_46.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CompletedLatticeIntegralityFacts
import Definitions.hex_75.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AddNsmulResidueAssoc
import Definitions.hex_c4.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_OmVacuumEqSplitFacSmulSum
import Definitions.hex_3f.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjHalfCosetRepsScalarDilation
import Theorems.hex_53.hex_95.Thm_Formalism_CountingSumsFrames_ParamsIProof_half
import Theorems.hex_a4.hex_46.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_half
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_ac.hex_6d.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_half
import Theorems.hex_61.hex_0d.Thm_Formalism_FourierDecayAlt_P_Mx6_half
import Theorems.hex_57.hex_f2.Thm_GlobalTheory_SplitCentral_hinj
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_ThetaTrace_IsRepsModTors_card
import Theorems.hex_89.hex_61.Thm_PI_WAU_B_half

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR
open Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open GlobalTheory.ConjTwist GlobalTheory.ExportSeries GlobalTheory.SeriesTie GlobalTheory.OnTies GlobalTheory.OnCmp GlobalTheory.BaseCmp
open Formalism.IndefR.Fin Formalism.IndefR.Fin.LevelGroupLemmas
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ScalarReps

theorem P2M_GlobalTheory_ScalarReps_exists_reps__271e04ff9714 {G : Type} [AddCommGroup G] (L half : AddSubgroup G) (f : G →+ G) (N : ℕ) (hN : N ≠ 0)
    (hinj : ∀ x y : G, N • x = N • y → x = y) (hfL : ∀ w ∈ L, w ∈ half → f w ∈ L)
    (hNL : ∀ w ∈ half, f w ∈ L → N • w ∈ L) (R : Finset G)
    (hR : ∀ u ∈ L, u ∈ half → ∃ r ∈ R, ∃ v ∈ L, v ∈ half ∧ u = r + N • v) :
    ∃ Rr : Finset G, (∀ u ∈ Rr, f u ∈ L ∧ u ∈ half) ∧ (∀ w, f w ∈ L → w ∈ half → ∃! v, v ∈ Rr ∧ w - v ∈ L) ∧
      UnitOff N ((Real.sqrt (Rr.card : ℝ) : ℝ) : ℂ) := by sorry

alias «GlobalTheory».«ScalarReps».«exists_reps'» := P2M_GlobalTheory_ScalarReps_exists_reps__271e04ff9714
