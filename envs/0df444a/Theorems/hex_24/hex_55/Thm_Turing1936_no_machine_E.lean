-- Prove2me | Theorems.hex_24.hex_55.Thm_Turing1936_no_machine_E
-- name    : Turing1936.no_machine_E
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:23:16.917167+00:00
-- url     : https://prove2.me/theorems/2455f265-a5e2-576e-a5c5-e3ee519e994a
-- title:
--   No machine ℰ (§8) — whether a machine ever prints 0 is undecidable
-- statement:
--   There is no a-machine $\mathcal E$ which, supplied with the S.D of an arbitrary machine $M$, determines whether $M$ (started on a blank tape) ever prints the figure $0$.
--
--   Differences from the source:
--   - reading: a-machine of §§1–2 (tape, scanned square, table; 'prints') → table in standard form (N1)–(N3) as a list of lines qᵢSⱼSₖXqₘ (at most one per (qᵢ,Sⱼ)), tape squares indexed by ℕ, start on square 0 in q₁, a missing line or a left move on square 0 is no possible move, a line prints Sₖ only when Sₖ ≠ Sⱼ; reason: §5 puts every table in this form and writes 'no printing' as PSⱼ; §11 numbers the squares u, u′, u″, … from the start square; the paper never fixes the tape's left end
--   - encoding: 'ℰ, supplied with the S.D of an arbitrary machine M, will determine whether M ever prints a given symbol (0 say)' → Decides: started in q₁ on square 0 of the §7 tape bearing the input word on F-squares (e, e, word, ::), the machine eventually prints s or u, and its first such verdict is s exactly when the property holds; reason: §8's 𝒟 marks its input with s/u after a finite number of steps; where the verdict is printed is immaterial
-- source:
--   Turing, Proc. London Math. Soc. (2) 42, No machine decides whether a machine ever prints 0 (§8), p. 248

import Mathlib
import Definitions.hex_96.hex_cd.Def_Turing1936_Machine

/-!
# Turing (1936/37): `Turing1936.no_machine_E`

A. M. Turing, *On computable numbers, with an application to the Entscheidungsproblem*,
Proc. London Math. Soc. (2) 42 (1937) 230–265; *A Correction*, (2) 43 (1937) 544–546.
-/

namespace Turing1936

/-- No machine decides whether a machine ever prints `0` (§8, p. 248): there is no a-machine `ℰ`
which, supplied with the S.D of an arbitrary machine `M`, eventually gives a verdict, `s` exactly
when `M` (started on a blank tape) ever prints `0`. -/
theorem no_machine_E :
    ¬ ∃ E : Machine, Decides E Machine.sd Machine.EverPrintsZero := by sorry

end Turing1936
