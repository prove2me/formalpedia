-- Prove2me | solution 1 for CVQKD.Discrete.measurable_tuple_field
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:39:09.073538+00:00
-- url     : https://prove2.me/submissions/6a5a9b21-2c36-4ecd-9c35-8141e89512f4

import Definitions.hex_df.hex_5a.Def_CVQKD_Components_OneModeDisplacement
import Definitions.hex_43.hex_46.Def_CVQKD_Discrete_FockColumns
import Definitions.hex_2f.hex_19.Def_CVQKD_Discrete_Recovery_Spectator
import Definitions.hex_80.hex_71.Def_CVQKD_Discrete_Recovery_TensorScore
import Definitions.hex_7d.hex_b5.Def_CVQKD_Fock_FiniteOccupationProduct
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation

noncomputable section

section
/-! Tensorisation on the full countable occupation space. The cost of the
test is evaluated at the original Bob record, before any change of variables. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
namespace CVQKD.Discrete

private theorem continuous_tupleCoherent (n : ℕ) :
    Continuous (tupleCoherent (n := n)) := by
  induction n with
  | zero =>
    have he : tupleCoherent (n := 0) = fun _ => tupleCoherent (fun _ : Fin 0 => (0 : ℂ)) :=
      funext (fun x => congrArg tupleCoherent (Subsingleton.elim _ _))
    rw [he]
    exact continuous_const
  | succ n ih =>
    have he (x : Fin (n+1) → ℂ) : tupleCoherent x =
        prependKet n (oneModeCoherent (x 0)) (tupleCoherent (fun i => x i.succ)) :=
      prependKet_product n _
    rw [funext he]
    exact ((prependKet n).continuous.comp
      (continuous_oneModeCoherent.comp (continuous_apply 0))).clm_apply
        (ih.comp (continuous_pi (fun i => continuous_apply i.succ)))
end CVQKD.Discrete
end

/-! Tensorisation on the full countable occupation space. The cost of the
test is evaluated at the original Bob record, before any change of variables. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
open CVQKD
open CVQKD.Discrete

theorem solution {n : ℕ} (s h a : ℝ) (y : Fin n → ℂ) (v : TupleSpace n) :
    Measurable fun x => fieldPrice s h a y x * mass (inner ℂ (tupleCoherent x) v) :=
  (measurable_fieldPrice s h a y).mul
    (((continuous_tupleCoherent n).inner continuous_const).norm.pow 2).measurable.ennreal_ofReal
