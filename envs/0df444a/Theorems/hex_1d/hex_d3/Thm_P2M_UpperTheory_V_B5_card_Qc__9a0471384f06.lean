-- Prove2me | Theorems.hex_1d.hex_d3.Thm_P2M_UpperTheory_V_B5_card_Qc__9a0471384f06
-- name    : P2M_UpperTheory_V_B5_card_Qc__9a0471384f06
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:55:51.691281+00:00
-- url     : https://prove2.me/theorems/1dd3d1bf-8425-5e15-890e-b1e81daff9ca
-- title:
--   P2 M Upper Theory V B5 card Qc  9a0471384f06: P2 M Upper Theory V B5 card Qc  9a0471384f06
-- statement:
--   The P2 M Upper Theory V B5 card Qc  9a0471384f06 construction uses the P2 M Upper Theory V B5 card Qc  9a0471384f06 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/StickelbergerCharacterEval/MemZpowersIff.lean#L78-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/StickelbergerCharacterEval/MemZpowersIff.lean#L78-L79

import Definitions.hex_73.hex_e0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerElements_CoefMapSingle
import Definitions.hex_7b.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerCharacterEval_MemZpowersIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.B5
open UpperTheory.V.Bern UpperTheory.V.B4
variable (A : Type) [CommRing A] {Γ : Type} [CommGroup Γ]
variable {A}

theorem P2M_UpperTheory_V_B5_card_Qc__9a0471384f06 [Finite Γ] {c : Γ} (h2 : c * c = 1) (h1 : c ≠ 1) : Fintype.card (Qc c) = Nat.card Γ / 2 := by sorry

alias «UpperTheory».«V».«B5».«card_Qc'» := P2M_UpperTheory_V_B5_card_Qc__9a0471384f06
