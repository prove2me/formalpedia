-- Prove2me | Theorems.hex_37.hex_46.Thm_GlobalTheory_CNorm_LocStep_telescope
-- name    : GlobalTheory.CNorm.LocStep.telescope
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:48:10.593688+00:00
-- url     : https://prove2.me/theorems/3746dbcf-5ab0-5c50-b68b-9190aed08ddc
-- title:
--   Loc Step: telescope
-- statement:
--   The Loc Step construction uses the telescope property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/IsNormFromBaseChangeOfPowFinrankCyclic.lean#L44-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/IsNormFromBaseChangeOfPowFinrankCyclic.lean#L44-L47

import Mathlib
import Definitions.hex_ef.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_MemPowSub
import Definitions.hex_70.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AlgebraMapNormTensorEqProdConjugatesStatement
import Definitions.hex_ea.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_TensorExistsOfGaloisFixedStatement
import Definitions.hex_fc.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_Hilbert90BaseChangeStatement
import Definitions.hex_eb.hex_48.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsNormFromBaseChangeOfPowFinrankCyclic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.QNorm GlobalTheory.CNorm
open scoped WithZero TensorProduct
open GlobalTheory GlobalTheory.CNorm GlobalTheory.CNorm.LocStep

theorem GlobalTheory.CNorm.LocStep.telescope {A : Type} [CommMonoid A] (T : A →* A) (d : ℕ) (z : A) :
    (∏ j ∈ Finset.range d, T^[j] (T z)) * z = (∏ j ∈ Finset.range d, T^[j] z) * T^[d] z := by sorry
