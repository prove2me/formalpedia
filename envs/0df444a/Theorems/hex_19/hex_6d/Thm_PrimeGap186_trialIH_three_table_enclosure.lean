-- Prove2me | Theorems.hex_19.hex_6d.Thm_PrimeGap186_trialIH_three_table_enclosure
-- name    : PrimeGap186.trialIH_three_table_enclosure
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T11:08:55.580572+00:00
-- url     : https://prove2.me/theorems/196db90a-62d7-517e-8acf-d9a9fdcdf14f
-- title:
--   Two-sided enclosure of the 40-dimensional step integral from three mass tables
-- statement:
--   The normalized integral $I_H$ is a finite sum of squared amplitudes weighted by products of one-dimensional cell masses. Only the cap indices 68225, 49152 and 46580 occur. Any nonnegative lower tables and corresponding upper tables enclosing these masses on the mesh give lower and upper bounds on $I_H$ by substitution. No numerical enclosure is assumed for the equality.
-- source:
--   Supporting result for PrimeGap186.physical_integral_bounds, https://prove2.me/theorems/4187f948-b23f-5b0e-9fb9-3b01992de6c7. Uses the trial definitions from OpenAI/PrimeGaps186 as adapted in PrimeGaps186Defs.

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
open MeasureTheory

namespace PrimeGap186

theorem trialIH_three_table_enclosure :
    let W := fun (k : ℕ) (j : Fin 98264) =>
      (trialPhysicalMeasure {x : FiniteMeasure ℝ | trialCellIndex x = j.val ∧
        (x : Measure ℝ) (Set.Ioi ((k : ℝ) * (trialMesh : ℝ))) = 0}).toReal
    let r := fun j : Fin 40 → Fin 98264 => ∑ i, (j i).val
    let K := fun t : ℕ => if t ≤ 89196 then 68225 else if t ≤ 95598 then 49152 else 46580
    let H := fun j : Fin 40 → Fin 98264 =>
      (∏ i : Fin 40, (trialProfileValue (j i).val : ℝ)) *
        ∑ s : Fin 11,
          (trialRadialPolynomial s).eval₂ (Rat.castHom ℝ)
            (((r j : ℝ) + 20) * (trialMesh : ℝ) - 9 / 10) *
          angularMonomial (trialAngularSignature s) (fun i => (trialCellMidpoint (j i).val : ℝ))
    let F := fun w : ℕ → Fin 98264 → ℝ =>
      (∑ j : Fin 40 → Fin 98264 with r j ≤ 98263,
        (∏ i, w (K (r j)) (j i)) * (H j)^2) / trialPhysicalNormalizer
    trialIH = F W ∧
    ∀ L U : ℕ → Fin 98264 → ℝ,
      (∀ k ∈ ({68225,49152,46580} : Finset ℕ), ∀ j,
         0 ≤ L k j ∧ L k j ≤ W k j ∧ W k j ≤ U k j) →
      F L ≤ trialIH ∧ trialIH ≤ F U := by sorry

end PrimeGap186
