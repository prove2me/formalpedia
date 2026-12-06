-- Prove2me | Theorems.hex_07.hex_d5.Thm_P2M_GlobalTheory_ArchSchB_LeviPair_vecMulVec_mulVec__06b4fb960f59
-- name    : P2M_GlobalTheory_ArchSchB_LeviPair_vecMulVec_mulVec__06b4fb960f59
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:48:34.790928+00:00
-- url     : https://prove2.me/theorems/07d53922-a110-5f37-9c0d-591de1691ada
-- title:
--   P2 M Global Theory Arch Sch B Levi Pair vec Mul Vec mul Vec  06b4fb960f59: P2 M Global Theory Arch Sch B Levi Pair vec Mul Vec mul Vec  06b4fb960f59
-- statement:
--   The P2 M Global Theory Arch Sch B Levi Pair vec Mul Vec mul Vec  06b4fb960f59 construction uses the P2 M Global Theory Arch Sch B Levi Pair vec Mul Vec mul Vec  06b4fb960f59 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianSkewAdaptedPairing.lean#L32-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianSkewAdaptedPairing.lean#L32-L37

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRel
import Definitions.hex_45.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrPApply
import Definitions.hex_3c.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AtVecMulVecRight
import Definitions.hex_bc.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianSetAdditiveSubgroup
import Definitions.hex_d8.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviMapPreservesRationalPoints
import Definitions.hex_86.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewHermitianDeterminantNeZero
import Definitions.hex_d0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrAEMixedNondeg
import Definitions.hex_80.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfTraceOrth
import Definitions.hex_ed.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumThreeComm
import Definitions.hex_2b.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HTensEqTrace
import Definitions.hex_dd.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HTensVmvLeft
import Definitions.hex_78.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianSkewAdaptedPairing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ArchSch GlobalTheory.ArchSchB
open GlobalTheory GlobalTheory.ArchSchB GlobalTheory.ArchSchB.LeviPair
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem P2M_GlobalTheory_ArchSchB_LeviPair_vecMulVec_mulVec__06b4fb960f59 {A : Type} [CommRing A] {m n : Type} [Fintype n] (p : m → A) (q w : n → A) :
    Matrix.vecMulVec p q *ᵥ w = (q ⬝ᵥ w) • p := by sorry

alias «GlobalTheory».«ArchSchB».«LeviPair».«vecMulVec_mulVec'» := P2M_GlobalTheory_ArchSchB_LeviPair_vecMulVec_mulVec__06b4fb960f59
