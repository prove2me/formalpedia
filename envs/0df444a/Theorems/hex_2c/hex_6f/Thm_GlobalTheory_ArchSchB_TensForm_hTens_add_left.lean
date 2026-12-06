-- Prove2me | Theorems.hex_2c.hex_6f.Thm_GlobalTheory_ArchSchB_TensForm_hTens_add_left
-- name    : GlobalTheory.ArchSchB.TensForm.hTens_add_left
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T22:42:40.168694+00:00
-- url     : https://prove2.me/theorems/2c6f20b9-8bef-5c45-8cdc-601bdad856a8
-- title:
--   Tens Form: h Tens add left
-- statement:
--   The Tens Form construction uses the h Tens add left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HTensVmvLeft.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HTensVmvLeft.lean#L12-L14

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_dd.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HTensVmvLeft
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open GlobalTheory.WeilM
open GlobalTheory GlobalTheory.ArchSchB GlobalTheory.ArchSchB.TensForm
variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (c : A →ₐ[R] A) {α β : Type} [Fintype α] [Fintype β]
  (JA : Matrix α α A) (JB : Matrix β β A)

theorem GlobalTheory.ArchSchB.TensForm.hTens_add_left (x x' y : Matrix α β A) : hTens c JA JB (x + x') y = hTens c JA JB x y + hTens c JA JB x' y := by sorry
