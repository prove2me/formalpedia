-- Prove2me | Theorems.hex_15.hex_a7.Thm_Turing1936_no_machine_D
-- name    : Turing1936.no_machine_D
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:23:17.640483+00:00
-- url     : https://prove2.me/theorems/15a7f276-6eff-5ca3-9f1e-d4572f238e95
-- title:
--   No machine 𝒟 (§8) — circle-freeness of machines is undecidable
-- statement:
--   There is no a-machine $\mathcal D$ which, supplied with the S.D of any computing machine $M$, eventually marks it with $s$ if $M$ is circle-free and with $u$ if $M$ is circular.
--
--   Differences from the source:
--   - reading: a-machine of §§1–2 (tape, scanned square, table; 'prints') → table in standard form (N1)–(N3) as a list of lines qᵢSⱼSₖXqₘ (at most one per (qᵢ,Sⱼ)), tape squares indexed by ℕ, start on square 0 in q₁, a missing line or a left move on square 0 is no possible move, a line prints Sₖ only when Sₖ ≠ Sⱼ; reason: §5 puts every table in this form and writes 'no printing' as PSⱼ; §11 numbers the squares u, u′, u″, … from the start square; the paper never fixes the tape's left end
--   - encoding: '𝒟, supplied with the S.D of any computing machine M, marks the S.D with u if M is circular and with s if it is circle-free' → Decides: started in q₁ on square 0 of the §7 tape bearing the input word on F-squares (e, e, word, ::), the machine eventually prints s or u, and its first such verdict is s exactly when the property holds; reason: §8's 𝒟 marks its input with s/u after a finite number of steps; where the verdict is printed is immaterial
-- source:
--   Turing, Proc. London Math. Soc. (2) 42, No machine decides whether a machine is circle-free (§8), p. 246-247

import Mathlib
import Definitions.hex_96.hex_cd.Def_Turing1936_Machine

/-!
# Turing (1936/37): `Turing1936.no_machine_D`

A. M. Turing, *On computable numbers, with an application to the Entscheidungsproblem*,
Proc. London Math. Soc. (2) 42 (1937) 230–265; *A Correction*, (2) 43 (1937) 544–546.
-/

namespace Turing1936

/-- No machine decides whether a machine is circle-free (§8, pp. 246–247): there is no a-machine
`𝒟` which, supplied with the S.D of any computing machine `M`, eventually marks it with `s` if
`M` is circle-free and with `u` if `M` is circular. -/
theorem no_machine_D :
    ¬ ∃ D : Machine, Decides D Machine.sd Machine.CircleFree := by sorry

end Turing1936
