-- Prove2me | Theorems.hex_44.hex_51.Thm_IntMul_Kappa_parameterized_lift_of_machine
-- name    : IntMul.Kappa.parameterized_lift_of_machine
-- status  : Proved
-- author  : @loader3229
-- created : 2026-12-02T16:03:45.54847+00:00
-- url     : https://prove2.me/theorems/44513d48-9f68-5d46-b753-0d44b8e121ec
-- title:
--   A fixed multiplier lifts to a correct parameterized machine with no overhead
-- statement:
--   Let $M$ be a deterministic multitape machine that multiplies correctly at every positive length. Then there is a machine $\mathrm{up}$ with a designated parameter tape $\tau$ (distinct from the input and output tapes) such that, for every parameter word $p$ and every $n\ge1$, $\mathrm{up}$ multiplies $n$-bit integers correctly with parameter $p$ on $\tau$; moreover, with the empty parameter it halts within exactly the same number of steps as $M$.
--
--   The witness is $M$ with one additional tape appended. Its transition function reproduces $M$'s move on all original tapes and leaves the new tape untouched except at the start marker. The proof is an induction on configurations: after $t$ steps the state and all original tapes of the lifted machine coincide with those of $M$ after $t$ steps, independently of the parameter word. Hence the running time is identical, and the parameter tape can be used later to store candidate descriptions in the scheduler construction.
-- source:
--   OpenAI, The logarithmic exponent of integer multiplication on tapes, November 24, 2026, Section 6.2 (fixed interpreter with a parameter tape); direct formalization in prove2me_workspace/Definitions/Def_IntMul_ParamLift.lean

import Definitions.hex_69.hex_06.Def_IntMul_ParamLift

namespace IntMul.Kappa

theorem parameterized_lift_of_machine (M : MultitapeTM)
    (hMok : ∀ n : ℕ, 1 ≤ n → ∃ T : ℝ, MultipliesAt M n T) :
    ∃ (up : MultitapeTM) (paramTape : Fin up.k),
      paramTape ≠ up.inTape ∧ paramTape ≠ up.outTape ∧
      (∀ p : List Bool, ∀ n : ℕ, 1 ≤ n → ∃ T : ℝ,
        ParamMultipliesAt up paramTape p n T) ∧
      (∀ n : ℕ, ∀ T : ℝ, 1 ≤ n → MultipliesAt M n T →
        ParamMultipliesAt up paramTape [] n T) := by sorry

end IntMul.Kappa
