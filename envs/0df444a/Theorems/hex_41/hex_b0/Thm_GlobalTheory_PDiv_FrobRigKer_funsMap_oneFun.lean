-- Prove2me | Theorems.hex_41.hex_b0.Thm_GlobalTheory_PDiv_FrobRigKer_funsMap_oneFun
-- name    : GlobalTheory.PDiv.FrobRigKer.funsMap_oneFun
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T01:09:47.490495+00:00
-- url     : https://prove2.me/theorems/41b0ddc9-0f71-58c1-81b3-f742170bfa7c
-- title:
--   Frob Rig Ker: funs Map one Fun
-- statement:
--   The Frob Rig Ker construction uses the funs Map one Fun property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KerRigExtMapRelFrobLeRangeRigOfOmega.lean#L81-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KerRigExtMapRelFrobLeRangeRigOfOmega.lean#L81-L83

import Mathlib
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_36.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowFinrankCotangentLeFinrankFrobeniusKernelQuoti
import Definitions.hex_dc.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusKernelIdealEqKernelRelativeFrobeniusStatement
import Definitions.hex_9c.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppOneEqZeroOfKernelIdealOfCompEqPrimeSmulStatement
import Definitions.hex_e7.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemFrobeniusKernelIdealOfZeroDifferentialStatement
import Definitions.hex_59.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivCocycleMemRangeCobOfPullbackMulPStatement
import Definitions.hex_32.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerRigExtMapRelFrobLeRangeRigOfOmega
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDiv.FrobRigKer
variable {O A B : Type} [CommRing O] [CommRing A] [CommRing B] [Bialgebra O A] [Bialgebra O B]

theorem GlobalTheory.PDiv.FrobRigKer.funsMap_oneFun {p : ℕ} {G H : PDivGroup p O} (f : G ⟶ H) :
    funsMap f (oneFun H) = oneFun G := by sorry
