-- Prove2me | solution 1 for CVQKD.Components.displacedThermalOperator_kernel
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:32:27.650277+00:00
-- url     : https://prove2.me/submissions/11cfbf96-21b9-46ad-9b4e-9b878cb06ea4

import Definitions.hex_2a.hex_2f.Def_CVQKD_Components_OneModeDisplacedThermal
import Definitions.hex_df.hex_5a.Def_CVQKD_Components_OneModeDisplacement
import Definitions.hex_b2.hex_4c.Def_CVQKD_Components_OneModeThermal
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_0c.hex_da.Def_CVQKD_TraceClass_Sandwich
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Theorems.hex_9c.hex_d1.Thm_CVQKD_Components_thermalOperator_kernel

noncomputable section

section
/-! The full off-diagonal kernel and eigenvectors of the constructed displaced
thermal operator. Identification with the actual conditional state is separate. -/

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
namespace CVQKD.Components
open CVQKD.Fock CVQKD.Heterodyne CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

private theorem displacedThermalOperator_apply (r : ℝ) (m : ℂ) (x : Space (Fin 1)) :
    operator (displacedThermalOperator r m) x =
      displacement m (operator (thermalOperator r) ((displacement m).symm x)) := by
  rw [displacedThermalOperator, sandwichMap_operator, sandwich]
  change (displacement m : Space (Fin 1) →L[ℂ] Space (Fin 1))
    (operator (thermalOperator r)
      ((displacement m : Space (Fin 1) →L[ℂ] Space (Fin 1)).adjoint x)) = _
  rw [(displacement m).adjoint_eq_symm]
  rfl

private theorem displacedThermalKernel_phase (r : ℝ) (m z w : ℂ) :
    weylPhase (-m) w * (conj (weylPhase (-m) z) *
      (((1 - r : ℝ) : ℂ) * Complex.exp
        (-((‖z - m‖ ^ 2 + ‖w - m‖ ^ 2 : ℝ) : ℂ) / 2 +
          (r : ℂ) * conj (z - m) * (w - m)))) = displacedThermalKernel r m z w := by
  simp only [weylPhase, ← Complex.exp_conj]
  rw [displacedThermalKernel]
  calc
    _ = ((1 - r : ℝ) : ℂ) *
        (Complex.exp ((-m * conj w - conj (-m) * w) / 2) *
          Complex.exp (conj ((-m * conj z - conj (-m) * z) / 2)) *
          Complex.exp (-((‖z - m‖ ^ 2 + ‖w - m‖ ^ 2 : ℝ) : ℂ) / 2 +
            (r : ℂ) * conj (z - m) * (w - m))) := by ring
    _ = _ := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 2
      simp only [map_div₀, map_sub, map_mul, map_neg, map_ofNat,
        starRingEnd_self_apply, Complex.ofReal_add, oneMode_norm_sq_cast]
      push_cast
      ring
end CVQKD.Components
end

/-! The full off-diagonal kernel and eigenvectors of the constructed displaced
thermal operator. Identification with the actual conditional state is separate. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open CVQKD
open CVQKD.Components
open CVQKD.Fock CVQKD.Heterodyne CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

theorem solution {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (m z w : ℂ) :
    inner ℂ (oneModeCoherent z) (operator (displacedThermalOperator r m) (oneModeCoherent w)) =
      displacedThermalKernel r m z w := by
  rw [displacedThermalOperator_apply]
  have hi (x : Space (Fin 1)) : inner ℂ (oneModeCoherent z) (displacement m x) =
      inner ℂ ((displacement m).symm (oneModeCoherent z)) x := by
    simpa only [(displacement m).apply_symm_apply] using
      (displacement m).inner_map_map ((displacement m).symm (oneModeCoherent z)) x
  rw [hi, displacement_symm_coherent, displacement_symm_coherent,
    map_smul, inner_smul_left, inner_smul_right, thermalOperator_kernel hr0 hr1]
  simpa only [mul_left_comm] using displacedThermalKernel_phase r m z w
