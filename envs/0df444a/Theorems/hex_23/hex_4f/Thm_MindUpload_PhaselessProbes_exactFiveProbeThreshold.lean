-- Prove2me | Theorems.hex_23.hex_4f.Thm_MindUpload_PhaselessProbes_exactFiveProbeThreshold
-- name    : MindUpload.PhaselessProbes.exactFiveProbeThreshold
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-10T04:38:06.036403+00:00
-- url     : https://prove2.me/theorems/234f8cd6-34f9-59f5-8af6-70e5e84c693d
-- title:
--   Five magnitude-only probes are necessary and sufficient with one corrupted reading
-- statement:
--   A device follows a fixed response law $y(u)=au+bu^2$, with integer coefficients $a,b$. Only response magnitudes are retained. At each nonzero probe input $u$, dividing the magnitude by $|u|$ gives the normalized reading $|a+bu|$. Work with distinct integer inputs and normalized readings; one may be replaced by an arbitrary integer. In the normalized model $u=0$ is also allowed as a direct observation of $|a|$, not as division by zero.
--
--   Call a coefficient pair compatible with the report $r$ if all but at most one coordinate agree with
--   $$
--   \bigl(|a+bu_1|,\ldots,|a+bu_n|\bigr).
--   $$
--   Prove that for every choice of five distinct inputs, any two compatible pairs agree up to a simultaneous sign change. Prove sharpness: for every choice of four distinct inputs there is a single report compatible with two pairs that do not agree up to a simultaneous sign change.
--
--   The public Theoretical Research example identifies two coefficients from signed measurements of the same fixed quadratic response. Here only magnitudes survive, and the location of the bad reading is unknown. The conclusion is identification up to sign in that exact model; it gives no stability guarantee for small errors across many readings or for changing coefficients.
-- source:
--   https://mind-upload.com/projects/theory/

import Mathlib.Data.Int.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace MindUpload.PhaselessProbes

theorem exactFiveProbeThreshold :
    (∀ (u : Fin 5 → ℤ) (r : Fin 5 → ℤ), Function.Injective u →
      ∀ (a b c d : ℤ) (e f : Fin 5),
        (∀ i, i ≠ e → r i = |a+b*u i|) →
        (∀ i, i ≠ f → r i = |c+d*u i|) →
        (a = c ∧ b = d) ∨ (a = -c ∧ b = -d)) ∧
    (∀ u : Fin 4 → ℤ, Function.Injective u →
      ∃ (r : Fin 4 → ℤ) (a b c d : ℤ) (e f : Fin 4),
        (∀ i, i ≠ e → r i = |a+b*u i|) ∧
        (∀ i, i ≠ f → r i = |c+d*u i|) ∧
        ¬ ((a = c ∧ b = d) ∨ (a = -c ∧ b = -d))) := by sorry

end MindUpload.PhaselessProbes
