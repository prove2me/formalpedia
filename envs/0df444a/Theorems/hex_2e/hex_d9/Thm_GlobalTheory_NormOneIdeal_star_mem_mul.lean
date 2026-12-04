-- Prove2me | Theorems.hex_2e.hex_d9.Thm_GlobalTheory_NormOneIdeal_star_mem_mul
-- name    : GlobalTheory.NormOneIdeal.star_mem_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:17:38.950458+00:00
-- url     : https://prove2.me/theorems/2ed9a6ba-2d48-5479-bd99-906051166a81
-- title:
--   Norm One Ideal: star mem mul
-- statement:
--   The Norm One Ideal construction uses the star mem mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsPowPrincipal.lean#L13-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsPowPrincipal.lean#L13-L23

import Mathlib
import Definitions.hex_06.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MaxVSpanSingleton
import Definitions.hex_da.hex_69.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsPowPrincipal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions GlobalTheory.CharVal GlobalTheory.IndefiniteRowSideFullHecke.CharacterValuation
open GlobalTheory GlobalTheory.NormOneIdeal

theorem GlobalTheory.NormOneIdeal.star_mem_mul {E : Type} [Field E] [NumberField E] [StarRing E]
    {A B C D : Submodule (𝓞 E) E} (h1 : ∀ x ∈ A, star x ∈ C) (h2 : ∀ x ∈ B, star x ∈ D) :
    ∀ x ∈ A * B, star x ∈ C * D := by sorry
