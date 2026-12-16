-- Prove2me | Theorems.hex_03.hex_8d.Thm_RamanujanLostNotebook_PartII_entry_1_7_5
-- name    : RamanujanLostNotebook.PartII.entry_1_7_5
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T11:49:02.735437+00:00
-- url     : https://prove2.me/theorems/038d39eb-88f6-4bbe-96ff-7264f4c2ab28
-- title:
--   A psi and phi quotient
-- statement:
--   All analytic parameters are complex. Entry 1.7.5 (printed p. 32, lost notebook p. 35). For `‖q‖ < 1`, `Σ_{n≥0} (-q^2; q^2)_n q^{n(n+1)/2} / ((q; q)_n (q; q^2)_{n+1}) = ψ(-q^2) / φ(-q)`, with `ψ` from (1.4.10) (`thetaPsi`, so `ψ(-q^2)` is `thetaPsi (-(q ^ 2))`) and `φ(-q)` from (1.4.9) (`thetaPhi (-q)`). Summability of the series is part of the conclusion.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 1, Entry 1.7.5, p. 32, unnumbered display.

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_14.hex_22.Def_RamanujanLostNotebook_PartII_shared_thetaPhi
import Definitions.hex_6d.hex_49.Def_RamanujanLostNotebook_PartII_shared_thetaPsi

namespace RamanujanLostNotebook.PartII
theorem entry_1_7_5 (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => qPoch (-(q ^ 2)) (q ^ 2) n * q ^ (n * (n + 1) / 2) /
      (qPoch q q n * qPoch q (q ^ 2) (n + 1))) ∧
    (∑' n : ℕ, qPoch (-(q ^ 2)) (q ^ 2) n * q ^ (n * (n + 1) / 2) /
        (qPoch q q n * qPoch q (q ^ 2) (n + 1))) =
      thetaPsi (-(q ^ 2)) / thetaPhi (-q) := by sorry
end RamanujanLostNotebook.PartII
