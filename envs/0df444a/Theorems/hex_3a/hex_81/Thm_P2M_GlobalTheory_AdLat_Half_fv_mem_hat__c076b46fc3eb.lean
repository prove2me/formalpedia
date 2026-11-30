-- Prove2me | Theorems.hex_3a.hex_81.Thm_P2M_GlobalTheory_AdLat_Half_fv_mem_hat__c076b46fc3eb
-- name    : P2M_GlobalTheory_AdLat_Half_fv_mem_hat__c076b46fc3eb
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-24T15:00:51.47408+00:00
-- url     : https://prove2.me/theorems/3a81f7ba-02a3-4070-94c5-e3bdeed6ce94
-- title:
--   P2 M Global Theory Ad Lat Half fv mem hat  c076b46fc3eb: P2 M Global Theory Ad Lat Half fv mem hat  c076b46fc3eb
-- statement:
--   The P2 M Global Theory Ad Lat Half fv mem hat  c076b46fc3eb construction uses the P2 M Global Theory Ad Lat Half fv mem hat  c076b46fc3eb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/IntegralTmulOneMulMemAdelicCompletion.lean#L117-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/IntegralTmulOneMulMemAdelicCompletion.lean#L117-L119

import Mathlib
import Definitions.hex_12.hex_99.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_Hat1
import Definitions.hex_7a.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicCompletionSelfDualOfSelfDualLatticeStatement
import Definitions.hex_d2.hex_44.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IntegralTmulOneMulMemAdelicCompletion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.AdLat
open scoped TensorProduct Matrix nonZeroDivisors
open GlobalTheory GlobalTheory.AdLat GlobalTheory.AdLat.Half
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {n : ℕ}
open NumberField IsDedekindDomain
open scoped TensorProduct Matrix nonZeroDivisors
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {n : ℕ}

theorem P2M_GlobalTheory_AdLat_Half_fv_mem_hat__c076b46fc3eb (L : Set (Fin n → E)) (y : Fin n → E)
    (hy : y ∈ L) : _root_.GlobalTheory.AdLat.fv F y ∈ _root_.GlobalTheory.AdLat.hat F L := by sorry

alias «GlobalTheory».«AdLat».«Half».«fv_mem_hat'» := P2M_GlobalTheory_AdLat_Half_fv_mem_hat__c076b46fc3eb
