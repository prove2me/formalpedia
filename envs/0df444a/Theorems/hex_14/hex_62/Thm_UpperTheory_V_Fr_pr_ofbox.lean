-- Prove2me | Theorems.hex_14.hex_62.Thm_UpperTheory_V_Fr_pr_ofbox
-- name    : UpperTheory.V.Fr.pr_ofbox
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:57:53.579544+00:00
-- url     : https://prove2.me/theorems/146217f8-4940-598c-bf83-adf343aa790d
-- title:
--   Fr: pr ofbox
-- statement:
--   The Fr construction uses the pr ofbox property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/PrOfbox.lean#L35-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/PrOfbox.lean#L35-L66

import Definitions.hex_79.hex_d9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_PresDefs
import Definitions.hex_27.hex_b8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_OrdOfFlag
import Definitions.hex_bd.hex_37.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_PrOfbox
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.Fr

theorem UpperTheory.V.Fr.pr_ofbox :
    ∀ {l : ℕ} [Fact l.Prime] {k : Type} [Field k] [CharP k l] {F : Frame l k} {C₀ n : ℕ}, F.Ok C₀ → ∀ (C : Type) [CommRing C] (I : Ideal C) (B : Box F n C), (B.r F.c).mat = 1 → (∀ i j, i ≠ j → ((B.r F.g0).mat - (B.r (F.star F.g0)).mat) i j = 0) → B.Cont I → ∃ ρ : NRep F n C, B.Of ρ ∧ ρ.Cont I := by sorry
