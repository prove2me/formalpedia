-- Prove2me | Theorems.hex_16.hex_7f.Thm_UpperTheory_V_W_muL
-- name    : UpperTheory.V.W.muL
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:37:32.505477+00:00
-- url     : https://prove2.me/theorems/167fa205-df8e-59b7-9b52-fdd8ce878ff4
-- title:
--   W: mu L
-- statement:
--   The W construction uses the mu L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeilGroupCharacters/WeilCharactersModular/ToZModOneIff.lean#L24-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeilGroupCharacters/WeilCharactersModular/ToZModOneIff.lean#L24-L56

import Definitions.hex_a7.hex_a8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_LocCFTAll
import Definitions.hex_05.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_WeilCharactersModular_ToZModOneIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V UpperTheory.V.HV UpperTheory.V.W

theorem UpperTheory.V.W.muL :
    ∀ (l : ℕ) [Fact l.Prime] (L Ω : Type) [Field L] [NumberField L] [IsCMField L] [Field Ω] [Algebra L Ω] [IsAlgClosure L Ω] (s : HidaSetting l L Ω) (V : s.Lev), (¬ ∃ ζ : L, IsPrimitiveRoot ζ l) ↔ ∃ g : V.frame.G₀, PadicInt.toZMod ((V.frame.ε g : ℤ_[l]ˣ) : ℤ_[l]) ≠ 1 := by sorry
