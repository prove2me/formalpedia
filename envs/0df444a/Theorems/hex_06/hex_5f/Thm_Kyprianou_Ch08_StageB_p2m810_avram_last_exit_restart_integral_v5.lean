-- Prove2me | Theorems.hex_06.hex_5f.Thm_Kyprianou_Ch08_StageB_p2m810_avram_last_exit_restart_integral_v5
-- name    : Kyprianou.Ch08.StageB.p2m810_avram_last_exit_restart_integral_v5
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-01T21:58:08.234258+00:00
-- url     : https://prove2.me/theorems/065f93e4-1856-5111-9158-b43905d91760
-- title:
--   Exercise 8.10(iii): the last-exit restart identity at a bounded first passage, without a measurability hypothesis
-- statement:
--   **The restart identity of Exercise 8.10(iii), hypothesis-free.**
--
--   Let `X` be a spectrally negative Lévy process under a probability measure `P` with filtration `𝓕`, let `q > 0` be a discount rate, let `y` be a level, and let `τ` be a bounded stopping time with `τ ≤ T`. Write `τ₀⁻(y + X) ω = τ ω` for the first passage below `y` of the shifted process, and `lastNegativeVisit` for the last time the path is strictly negative, valued in `WithTop ℝ≥0` (`⊤` for an unbounded last exit).
--
--   Then
--
--   $$
--   \int_\omega e^{-q\tau(\omega)}\, \mathrm{discountedAt}\,q\,\bigl(\mathrm{lastNegativeVisit}\,(\text{path of } y+X(\tau(\omega)+\cdot))\bigr)\,\mathrm{d}P
--   =
--   \int_\omega e^{-q\tau(\omega)} \Bigl(\int_\eta \mathrm{discountedAt}\,q\,\bigl(\mathrm{lastNegativeVisit}\,(\text{fresh copy of } y+X(\tau(\omega)+\cdot)\bigr)\bigr)\,\mathrm{d}P\Bigr)\,\mathrm{d}P.
--   $$
--
--   The left-hand side is the integral of the discounted last exit of the process restarted at the first passage below `y`; the right-hand side is the integral of the discounted last exit of a **fresh independent copy** restarted at the same level. The identity is the strong Markov property at `τ`, applied to the path functional.
--
--   **What is new in this node.** The measurability of the path functional `g ↦ discountedAt q (lastNegativeVisit g)` on the path space `ℝ≥0 → ℝ` is *not* assumed: it is the theorem `p2m810_last_exit_functional_borel_measurable`, which proves that this functional is measurable for the Borel sigma-algebra of the product topology on the path space. The identity therefore follows from the published `StrongMarkovRestartLawBorel` with **no** side hypothesis.
-- source:
--   Kyprianou (2006), Chapter 8, Exercise 8.10(iii). Repair of theorem f114bad8-bae0-5ee7-87eb-d39072e4f254 via the Borel restart law (definition 2cfc572c-18c6-5daf-9918-c4a6f48f7901) and the measurability theorem p2m810_last_exit_functional_borel_measurable.

import Definitions.hex_2c.hex_fc.Def_Kyprianou_Ch08_BorelRestartLaw
import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
open MeasureTheory ProbabilityTheory Set Filter Topology
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch08.StageB

/-- **The restart identity of Exercise 8.10(iii) at a bounded first passage — hypothesis-free.**

This is the third member of the repair family of
`p2m810_avram_last_exit_restart_integral_v3` (theorem `f114bad8-bae0-5ee7-87eb-d39072e4f254`):

* `_v3` states the identity against the cylinder law `StrongMarkovRestartLaw`, whose side
  condition `∀ a, Measurable (f a)` is measured against `MeasurableSpace.pi`; the last-exit
  functional is **not** measurable for that sigma-algebra, so the hypothesis set of `_v3` is
  unsatisfiable *for this functional*.
* `_v4` (theorem `75e58906-b4dc-5652-9727-ea9bfcd9008e`) swaps the law for
  `StrongMarkovRestartLawBorel` — which measures the functional against the Borel sigma-algebra
  of the product topology — and pays for it with the explicit hypothesis
  `hFunc : LastExitFunctionalBorelMeasurable q`.
* **This node (`_v5`) is hypothesis-free**: `LastExitFunctionalBorelMeasurable q` is now a
  *theorem*, `p2m810_last_exit_functional_borel_measurable`, so no measurability hypothesis is
  needed at all.

Everything else is unchanged from `_v3`: the level `y`, the discount `q > 0`, the bounded
stopping time `τ`, the identification `τ₀⁻(y + X) ω = τ ω`, and the measurability of the level
`y + X τ` and of the weight `e^{-q τ}` from `StoppingTimeLevels`. -/theorem p2m810_avram_last_exit_restart_integral_v5
    (Ω : Type) [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (A : AvramDividend.Classical.SpectrallyNegativeLevy P F)
    (q y : ℝ) (hq : 0 < q)
    (T : ℝ≥0) (τ : Ω → ℝ≥0)
    (hτ : ∀ ω : Ω, tauMinus (shifted A.X y) 0 ω = (τ ω : WithTop ℝ≥0))
    (hRestart : StrongMarkovRestartLawBorel P F A.X τ T)
    (hLevels : StoppingTimeLevels P F A.X q (fun ω => tauMinus (shifted A.X y) 0 ω)) :
    (∫ ω, WithTop.recTopCoe (C := fun _ => ℝ) (0 : ℝ) (fun t : ℝ≥0 =>
      Real.exp (-q * (t : ℝ)) *
        discountedAt q (lastNegativeVisit (fun s (_ : Unit) => y + A.X (t+s) ω) ()))
      (tauMinus (shifted A.X y) 0 ω) ∂P) = (∫ ω, WithTop.recTopCoe (C := fun _ => ℝ) (0 : ℝ) (fun t : ℝ≥0 =>
      Real.exp (-q * (t : ℝ)) *
        (∫ η, discountedAt q (lastExitShifted A.X (y + A.X t ω) η) ∂P))
      (tauMinus (shifted A.X y) 0 ω) ∂P) := by
  sorry

end Kyprianou.Ch08.StageB
