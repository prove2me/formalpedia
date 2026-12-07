-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.progeny_all_rates_after_coupling
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T11:48:31.658059+00:00
-- url     : https://prove2.me/submissions/db771e12-1aa4-451c-8a0d-783f84af0f8d

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Theorems.hex_7b.hex_c7.Thm_Kyprianou_Ch10_Bridges_positive_rate_progeny_from_driver
import Theorems.hex_46.hex_67.Thm_Kyprianou_Ch10_Bridges_progeny_zero_rate_from_positive

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (MechanismGrows extendedProgenyLaplace)

theorem solution {ΩY ΩX : Type} [MeasurableSpace ΩY] [MeasurableSpace ΩX]
    (Y : CSBPRaw ΩY) (X : Levy.PositiveJumpPaths ΩX) (T : Mechanism.Parameters)
    (hX : Levy.HasLevyLaw X) (hL : HasKilledLaplaceExponent X (fun _ : ΩX => (⊤ : Mass)) T)
    (hk : T.killing = 0) (hg : MechanismGrows T)
    (x : Time) (hZ : AEMeasurable (Progeny.total Y.process) (Y.law x))
    (hLaw : (Y.law x).map (Progeny.total Y.process) =
      (X.law (x : ℝ)).map (Levy.firstStrictNegative X.path)) :
    ∀ q : Time,
      (∫⁻ w, extendedProgenyLaplace q (Progeny.total Y.process w) ∂Y.law x) =
        Immigration.expNegExtended ((Progeny.rightInverse (Mechanism.psi T) q) * (x : Mass)) := by
  have H := fun q hq => Kyprianou.Ch10.Bridges.positive_rate_progeny_from_driver Y X T hX hL hk hg
    x q hq hZ hLaw
  intro q
  by_cases hq : 0 < q
  · exact H q hq
  have hq0 : q = 0 := le_antisymm (not_lt.mp hq) zero_le
  subst q
  let Z := hZ.mk (Progeny.total Y.process)
  letI := Y.probability x
  have he (q : Time) : (∫⁻ w, extendedProgenyLaplace q (Progeny.total Y.process w) ∂Y.law x) =
      ∫⁻ w, extendedProgenyLaplace q (Z w) ∂Y.law x :=
    by
      apply lintegral_congr_ae
      filter_upwards [hZ.ae_eq_mk] with w hw
      exact congrArg (extendedProgenyLaplace q) hw
  rw [he]
  apply Kyprianou.Ch10.Bridges.progeny_zero_rate_from_positive (Y.law x) Z hZ.measurable_mk T hk hg x
  intro q hq
  rw [← he]
  exact H q hq
