-- Prove2me | Theorems.hex_34.hex_38.Thm_P2M_GlobalTheory_MemLoc_CrisMap_algebraMap_mem_kerTheta_pow_iff__a49f8a6588ce
-- name    : P2M_GlobalTheory_MemLoc_CrisMap_algebraMap_mem_kerTheta_pow_iff__a49f8a6588ce
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T08:05:29.678607+00:00
-- url     : https://prove2.me/theorems/3438a60f-cd61-5e1f-b37c-4a5e9a8957eb
-- title:
--   P2 M Global Theory Mem Loc Cris Map algebra Map mem ker Theta pow iff  a49f8a6588ce: P2 M Global Theory Mem Loc Cris Map algebra Map mem ker Theta pow iff  a49f8a6588ce
-- statement:
--   The P2 M Global Theory Mem Loc Cris Map algebra Map mem ker Theta pow iff  a49f8a6588ce construction uses the P2 M Global Theory Mem Loc Cris Map algebra Map mem ker Theta pow iff  a49f8a6588ce property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCanonicalAcrisToBdRPlus.lean#L169-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCanonicalAcrisToBdRPlus.lean#L169-L183

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_4f.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Acris0TorsionFree
import Definitions.hex_3d.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AcrisMembershipSpanIff
import Definitions.hex_ff.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KerThetaLocalizedEqSpanFontaineXiElementStatement
import Definitions.hex_c2.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FontaineXiPowSaturatedQuotientCompleteStatement
import Definitions.hex_46.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCompatibleRootsOfUnityAndTiltPadic
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_7f.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCanonicalAcrisToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.CrisMap
variable (l : ℕ) [Fact l.Prime]

theorem P2M_GlobalTheory_MemLoc_CrisMap_algebraMap_mem_kerTheta_pow_iff__a49f8a6588ce (e : Per.Fl l) (he : IsEps e) (n : ℕ) (a : Per.Ainf l) :
    algebraMap (Per.Ainf l) (Per.AinfP l) a ∈ Per.kerP l ^ n ↔ a ∈ Ideal.span {xi e ^ n} := by sorry

alias «GlobalTheory».«MemLoc».«CrisMap».«algebraMap_mem_kerTheta_pow_iff₂» := P2M_GlobalTheory_MemLoc_CrisMap_algebraMap_mem_kerTheta_pow_iff__a49f8a6588ce
