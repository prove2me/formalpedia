-- Prove2me | solution 1 for GlobalTheory.SelfDualUnip.v_det_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T22:52:46.035172+00:00
-- url     : https://prove2.me/submissions/ec81a214-866e-4724-86c3-5502222fde58

import Mathlib
import Definitions.hex_1e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SelfDualOne
import Definitions.hex_83.hex_93.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeModelVacuumTranslateClassesIndependent
import Definitions.hex_a0.hex_da.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_Gam0
import Definitions.hex_c1.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SelfDualOneAddSkewHermitianMulLattice
import Theorems.hex_35.hex_74.Thm_GlobalTheory_SelfDualUnip_lift_int

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.SelfDualUnip
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
namespace GlobalTheory.SelfDualUnip
theorem _root_.solution {n : ℕ} {M N : Matrix (Fin n) (Fin n) L} (hM : ∀ i j, M i j ∈ Formalism.UG.intL L)
    (hN : ∀ i j, N i j ∈ Formalism.UG.intL L) (hMN : M * N = 1) : Valued.v M.det = 1 := by
  have hd : Valued.v M.det * Valued.v N.det = 1 := by
    rw [← map_mul, ← Matrix.det_mul, hMN, Matrix.det_one, map_one]
  obtain ⟨M', rfl⟩ := lift_int hM
  obtain ⟨N', rfl⟩ := lift_int hN
  have hdM : (M'.map (Formalism.UG.intL L).subtype).det = (Formalism.UG.intL L).subtype M'.det :=
    (RingHom.map_det _ _).symm
  have hdN : (N'.map (Formalism.UG.intL L).subtype).det = (Formalism.UG.intL L).subtype N'.det :=
    (RingHom.map_det _ _).symm
  have hM1 : Valued.v (M'.map (Formalism.UG.intL L).subtype).det ≤ 1 := by
    rw [hdM]; exact (M'.det).2
  have hN1 : Valued.v (N'.map (Formalism.UG.intL L).subtype).det ≤ 1 := by
    rw [hdN]; exact (N'.det).2
  by_contra hne
  have hlt := lt_of_le_of_ne hM1 hne
  have := mul_lt_one_of_lt_of_le hlt hN1
  rw [hd] at this
  exact lt_irrefl _ this
end GlobalTheory.SelfDualUnip
