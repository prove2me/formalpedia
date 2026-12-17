-- Prove2me | Theorems.hex_2c.hex_25.Thm_GlobalTheory_BadPt_FrobSpan_toBase_vecExtMap
-- name    : GlobalTheory.BadPt.FrobSpan.toBase_vecExtMap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:41:14.935118+00:00
-- url     : https://prove2.me/theorems/2c251ae0-6794-596b-9ff5-b2f43889cde3
-- title:
--   Frob Span: to Base vec Ext Map
-- statement:
--   The Frob Span construction uses the to Base vec Ext Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PdivisibleWeilPairingIntegralExtension.lean#L112-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PdivisibleWeilPairingIntegralExtension.lean#L112-L116

import Mathlib
import Definitions.hex_b4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasLatticesComplete
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_ed.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaBaseChangeBijectiveOfPEqZero
import Definitions.hex_d1.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DieudonneModulesFreeFiniteStatement
import Definitions.hex_8f.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VerschiebungFrobeniusKernelRangeStatement
import Definitions.hex_32.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaInjectiveSaturationStatement
import Definitions.hex_4d.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VectorExtensionSurjectiveFieldStatement
import Definitions.hex_0b.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PdivisibleWeilPairingIntegralExtension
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
open CategoryTheory TensorProduct GlobalTheory.PDiv GlobalTheory.PDivGroup
open GlobalTheory GlobalTheory.BadPt GlobalTheory.BadPt.FrobSpan
variable {p : ℕ} [Fact p.Prime] {R S : Type} [CommRing R] [CommRing S] {G H L : PDivGroup p R}
variable [Algebra R S]

theorem GlobalTheory.BadPt.FrobSpan.toBase_vecExtMap (f : G ⟶ H) (x : H.VecExt) : (G.toBase S).vecExt (vecExtMap f x) =
    vecExtMap (PDivGroup.baseChangeMap S f) ((H.toBase S).vecExt x) := by sorry
