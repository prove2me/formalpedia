-- Prove2me | Theorems.hex_04.hex_ad.Thm_P2M_RH_GlobalTheory_ClassFin_adjugate_entry_mem_subring_5b777ffac7cc36d8
-- name    : P2M_RH_GlobalTheory_ClassFin_adjugate_entry_mem_subring_5b777ffac7cc36d8
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:39:03.088577+00:00
-- url     : https://prove2.me/theorems/04ad0442-bad6-5735-9d72-6c38afecbe81
-- title:
--   P2 M RH Global Theory Class Fin adjugate entry mem subring 5b777ffac7cc36d8: P2 M RH Global Theory Class Fin adjugate entry mem subring 5b777ffac7cc36d8
-- statement:
--   The P2 M RH Global Theory Class Fin adjugate entry mem subring 5b777ffac7cc36d8 construction uses the P2 M RH Global Theory Class Fin adjugate entry mem subring 5b777ffac7cc36d8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ClassFinitenessCompletelyReducible.lean#L16-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ClassFinitenessCompletelyReducible.lean#L16-L22

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_b3.hex_43.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RatZariskiClosurePointsIsGroupStatement
import Definitions.hex_ca.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RatMemRatZariskiClosurePointsStatement
import Definitions.hex_95.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsFiniteAdeleLikePairElementary
import Definitions.hex_37.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsTensorStabiliserClosedSLOrbitStatement
import Definitions.hex_3a.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SpecialLinearClassNumberOneAdelicStatement
import Definitions.hex_bc.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteIntegralClassesClosedOrbitStatement
import Definitions.hex_d0.hex_46.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MatrixKroneckerPowerTensorActionAlgebra
import Definitions.hex_52.hex_26.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRatPolyEvalEqTensorPowerSumRightActionStatement
import Definitions.hex_7b.hex_58.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ClassFinitenessCompletelyReducible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
open GlobalTheory GlobalTheory.ClassFin

theorem P2M_RH_GlobalTheory_ClassFin_adjugate_entry_mem_subring_5b777ffac7cc36d8 {ι : Type} [Fintype ι] [DecidableEq ι] {R : Type} [CommRing R]
    (S : Subring R) (k : Matrix ι ι R) (hk : ∀ i j, k i j ∈ S) : ∀ i j, k.adjugate i j ∈ S := by sorry

alias «GlobalTheory».«ClassFin».«adjugate_entry_mem_subring» := P2M_RH_GlobalTheory_ClassFin_adjugate_entry_mem_subring_5b777ffac7cc36d8
