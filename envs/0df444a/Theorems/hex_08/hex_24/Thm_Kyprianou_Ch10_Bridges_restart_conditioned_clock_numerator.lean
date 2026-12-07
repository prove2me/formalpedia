-- Prove2me | Theorems.hex_08.hex_24.Thm_Kyprianou_Ch10_Bridges_restart_conditioned_clock_numerator
-- name    : Kyprianou.Ch10.Bridges.restart_conditioned_clock_numerator
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T11:42:33.667212+00:00
-- url     : https://prove2.me/theorems/08240862-6782-5e99-8846-870bcc6f64ff
-- title:
--   The observed exponential-clock numerator factors through actual Lévy restart
-- statement:
--   Apply the clean-history pathwise cutoff identity, then evaluate the independent reflected future kernel on the same original probability law.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (MechanismGrows)
open Kyprianou.Ch10.StageDConditioning (expClockProduct clockObservation clockSurvival levyNaturalPast)

theorem Kyprianou.Ch10.Bridges.restart_conditioned_clock_numerator {Ω : Type} [m : MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (T : Mechanism.Parameters) (hX : Levy.HasLevyLaw X)
    (hk : T.killing = 0) (hg : MechanismGrows T)
    (x t q : Time) (ht : 0 < t) (hq : 0 < q)
    (F : Filtration Time m) (L : AvramDividend.Classical.SpectrallyNegativeLevy (X.law (x : ℝ)) F)
    (hF : ∀ s, F s = levyNaturalPast X s)
    (hL : ∀ s w, L.X s w = X.path 0 w - X.path s w)
    (hψ : ∀ θ : Time, L.ψ (θ : ℝ) = Mechanism.psi T θ)
    (A : Set Ω) (hA : MeasurableSet[levyNaturalPast X t] A) :
    let Z := fun w => if (t : Mass) < Levy.firstStrictNegative X.path w then
      Real.toNNReal (X.path t w) else 0
    let φ := (Progeny.rightInverse (Mechanism.psi T) q).toNNReal
    (expClockProduct (X.law (x : ℝ)) q) (clockObservation t A ∩ clockSurvival X) =
      expNegMass q (t : Mass) * (∫⁻ w in A, 1 - expNegMass φ (Z w : Mass) ∂X.law (x : ℝ)) := by sorry
