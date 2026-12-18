-- Prove2me | Theorems.hex_09.hex_8e.Thm_P2M_GlobalTheory_PDiv_dUnit_mul__map_of_mem_607523f830f6
-- name    : P2M_GlobalTheory_PDiv_dUnit_mul__map_of_mem_607523f830f6
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-17T23:12:58.314223+00:00
-- url     : https://prove2.me/theorems/098ed334-42ee-5a07-b6b7-097dc2951682
-- title:
--   P2 M Global Theory PDiv d Unit mul  map of mem 607523f830f6: P2 M Global Theory PDiv d Unit mul  map of mem 607523f830f6
-- statement:
--   The P2 M Global Theory PDiv d Unit mul  map of mem 607523f830f6 construction uses the P2 M Global Theory PDiv d Unit mul  map of mem 607523f830f6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RigidifiedExtensionPullbackAddAndPrimeSmulId.lean#L89-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RigidifiedExtensionPullbackAddAndPrimeSmulId.lean#L89-L93

import Mathlib
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_36.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowFinrankCotangentLeFinrankFrobeniusKernelQuoti
import Definitions.hex_0e.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidifiedExtensionPullbackAddAndPrimeSmulId
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_4d.hex_b3.Thm_P2M_Formalism_L2_LamCM_IsLocGen_mul__c4e282433e61
import Theorems.hex_6f.hex_3d.Thm_P2M_ReciprocityTheory_AnForm_M_FinHolAtlas_HoloOn_mul__28453790b1f6

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
noncomputable section
open GlobalTheory GlobalTheory.PDiv
variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B] [Bialgebra R A] [Bialgebra R B]

theorem P2M_GlobalTheory_PDiv_dUnit_mul__map_of_mem_607523f830f6 (f g : A →ₐc[R] B) {c : A ⊗[R] A} (hc : c ∈ symCocycles R A) :
    dUnit R (LinearMap.mul' R B (TensorProduct.map (f : A →ₗ[R] B) (g : A →ₗ[R] B) c)) = 0 := by sorry

alias «GlobalTheory».«PDiv».«dUnit_mul'_map_of_mem» := P2M_GlobalTheory_PDiv_dUnit_mul__map_of_mem_607523f830f6
