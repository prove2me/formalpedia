-- Prove2me | solution 1 for RobustTechReg.theorem_3_v2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T06:09:31.215937+00:00
-- url     : https://prove2.me/submissions/17a21a30-9f3b-4fc4-b0e0-41f7449e1788
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_3c.hex_67.Thm_RobustTechReg_theorem3_sandbox_tc_v2
import Theorems.hex_ba.hex_d1.Thm_RobustTechReg_theorem3_uniqueness_finite_v2
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

open RobustTechReg in
theorem solution {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace} (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) :
    TimeConsistent_v2 S (sandbox ℓbar) ∧
      (L.carrier.Finite → 0 < M.prior → M.prior < 1 → ((L.bot : L.Lvl) : ℝ) < L.top →
        ∀ φ, SolvesD_v2 S φ → NoInfSubsidy S φ → TimeConsistent_v2 S φ →
          EquivMech S φ (sandbox ℓbar)) :=
  ⟨theorem3_sandbox_tc_v2 S ℓbar hℓbar huniq, theorem3_uniqueness_finite_v2 S ℓbar hℓbar huniq⟩
