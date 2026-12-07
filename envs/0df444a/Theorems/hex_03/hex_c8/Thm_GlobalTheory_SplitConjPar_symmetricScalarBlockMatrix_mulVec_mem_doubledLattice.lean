-- Prove2me | Theorems.hex_03.hex_c8.Thm_GlobalTheory_SplitConjPar_symmetricScalarBlockMatrix_mulVec_mem_doubledLattice
-- name    : GlobalTheory.SplitConjPar.symmetricScalarBlockMatrix_mulVec_mem_doubledLattice
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:00:55.318263+00:00
-- url     : https://prove2.me/theorems/03c85a05-cc19-5bbe-8aed-7b955cc976a3
-- title:
--   Split Conj Par: symmetric Scalar Block Matrix mul Vec mem doubled Lattice
-- statement:
--   The Split Conj Par construction uses the symmetric Scalar Block Matrix mul Vec mem doubled Lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsIntegralSiegelParabolicOfConjugateIdempote.lean#L89-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsIntegralSiegelParabolicOfConjugateIdempote.lean#L89-L96

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_9c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FromBlocksMem
import Definitions.hex_ab.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsComplementaryAdelicSchwartzRestFunction
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_93.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StarMemAdelicSchwartzSpaceNumberField
import Definitions.hex_19.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitEqNormCompletionTensorOfIsInertAt
import Definitions.hex_40.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LiftVAlgebraMapMul
import Definitions.hex_7c.hex_48.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIntegralSiegelParabolicOfConjugateIdempote
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.SplitConjPar
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.SplitConjPar.symmetricScalarBlockMatrix_mulVec_mem_doubledLattice {d : ℕ} {W : Spc F E d} {v : Pl F} {a b : AE F E} (ha : GlobalTheory.SplitConj.Mult W v a)
    (hb : GlobalTheory.SplitConj.Mult W v b) (z : Fin d ⊕ Fin d → AE F E) (hz : z ∈ GlobalTheory.InertDbl.latAtD W v) :
    blk2 d a b *ᵥ z ∈ GlobalTheory.InertDbl.latAtD W v := by sorry
