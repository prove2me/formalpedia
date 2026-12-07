-- Prove2me | Theorems.hex_25.hex_76.Thm_GlobalTheory_ThK_CuspTransfer_exists_eq_insert_succ
-- name    : GlobalTheory.ThK.CuspTransfer.exists_eq_insert_succ
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T21:13:51.437973+00:00
-- url     : https://prove2.me/theorems/25763533-c386-5d1c-b75b-9a29d54167ee
-- title:
--   Cusp Transfer: exists eq insert succ
-- statement:
--   The Cusp Transfer construction uses the exists eq insert succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewPlaneConstantTermFormula.lean#L130-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewPlaneConstantTermFormula.lean#L130-L141

import Mathlib
import Definitions.hex_df.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipParLeUnipFlag
import Definitions.hex_86.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstTermOnMulLeftOfNormalizer
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_ca.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneOrthogonalGramRestrictionStatement
import Definitions.hex_44.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsConstAlong
import Definitions.hex_a4.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousToGAd
import Definitions.hex_b3.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsInd
import Definitions.hex_9e.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EqSemiMeasOfCovolOne
import Definitions.hex_42.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CocompactStandardParabolicUnipotentRadicalWittFrStatement
import Definitions.hex_1e.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardParabolicUnipotentMono
import Definitions.hex_3b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalUnipotentRadicalEqLeviMulUnipotentStatement
import Definitions.hex_5e.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneComplementFirst
import Definitions.hex_8d.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentRadicalFundamentalDomainStatement
import Definitions.hex_be.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewPlaneUnipotentDecompositionStatement
import Definitions.hex_18.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewPlaneLeviDecompositionStatement
import Definitions.hex_ae.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientMeasureSemidirectClosedSubgroup
import Definitions.hex_c6.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewPlaneConstantTermFormula
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ComplexConjugate
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.CuspTransfer
open GlobalTheory.ThK.SquareIntegrability GlobalTheory.ThK.GLTwo

theorem GlobalTheory.ThK.CuspTransfer.exists_eq_insert_succ {r : ℕ} {S' : Finset (Fin r)} {S : Finset (Fin (r + 1))}
    (h : insert 0 (S'.map (Fin.succEmb r)) ⊂ S) : ∃ T : Finset (Fin r), S' ⊂ T ∧ S = insert 0 (T.map (Fin.succEmb r)) := by sorry
