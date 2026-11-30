-- Prove2me | Theorems.hex_10.hex_d7.Thm_UpperTheory_V_B5_sum_rep
-- name    : UpperTheory.V.B5.sum_rep
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:58:37.402301+00:00
-- url     : https://prove2.me/theorems/10d7d010-1117-4183-adfa-06db8a76a53e
-- title:
--   B5: sum rep
-- statement:
--   The B5 construction uses the sum rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/StickelbergerCharacterEval/MemZpowersIff.lean#L59-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/StickelbergerCharacterEval/MemZpowersIff.lean#L59-L70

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

theorem UpperTheory.V.B5.sum_rep [Fintype Γ] {M : Type} [AddCommMonoid M] {c : Γ} (h2 : c * c = 1) (h1 : c ≠ 1) (f : Γ → M) :
    ∑ g, f g = ∑ i : Qc c, (f (rep i) + f (c * rep i)) := by sorry
