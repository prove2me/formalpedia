-- Prove2me | solution 1 for HooftMonopole.monopole_existence
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @steinfurt
-- created : 2026-12-11T15:27:11.941951+00:00
-- url     : https://prove2.me/submissions/5c360f2d-00d4-4bac-b036-7d45eacd842d
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_7c.hex_b8.Def_HooftMonopole_Defs
import Definitions.hex_00.hex_6d.Def_HooftMonopole_Radial
import Theorems.hex_99.hex_0d.Thm_HooftMonopole_radial_monopole_exists
import Theorems.hex_4e.hex_d5.Thm_HooftMonopole_radial_monopole_isStatic
import Theorems.hex_b4.hex_3e.Thm_HooftMonopole_radial_monopole_far_field

open MeasureTheory Filter Topology Real

theorem solution (e lam F : ℝ) (he : 0 < e) (hlam : 0 < lam) (hF : 0 < F) :
    ∃ q w : ℝ → ℝ,
      HooftMonopole.IsStaticSolution e lam F (HooftMonopole.hedgehogHiggs q)
          (HooftMonopole.hedgehogGauge w) ∧
        Tendsto (fun x : HooftMonopole.Space =>
            HooftMonopole.hedgehogHiggs q x - (F / ‖x‖) • x)
          (cocompact HooftMonopole.Space) (𝓝 0) ∧
          ∀ i j : Fin 3,
            Tendsto (fun x : HooftMonopole.Space =>
                ‖x‖ ^ 2 * HooftMonopole.emField e (HooftMonopole.hedgehogHiggs q)
                    (HooftMonopole.hedgehogGauge w) i j x +
                  (1 / e) * ∑ a, HooftMonopole.levi i j a * (x a / ‖x‖))
              (cocompact HooftMonopole.Space) (𝓝 0) := by
  obtain ⟨q, w, hq⟩ := HooftMonopole.radial_monopole_exists e lam F he hlam hF
  obtain ⟨hbc, hem⟩ := HooftMonopole.radial_monopole_far_field e lam F he hF q w hq
  exact ⟨q, w, HooftMonopole.radial_monopole_isStatic e lam F q w hq, hbc, hem⟩
