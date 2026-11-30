-- Prove2me | Theorems.hex_17.hex_5e.Thm_GlobalTheory_EtC_MVLeft_free_mono
-- name    : GlobalTheory.EtC.MVLeft.free_mono
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:53:29.481907+00:00
-- url     : https://prove2.me/theorems/175e583c-1f02-58ee-9725-d9bdc521e334
-- title:
--   MVLeft: free mono
-- statement:
--   The MVLeft construction uses the free mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MonoFreeEtaleMayerVietorisLeftMap.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MonoFreeEtaleMayerVietorisLeftMap.lean#L20-L22

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_90.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MonoFreeEtaleMayerVietorisLeftMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.MVLeft

theorem GlobalTheory.EtC.MVLeft.free_mono (R : Type) [CommRing R] {P Q : PSh} (f : P ⟶ Q) [Mono f] : Mono ((free R).map f) := by sorry
