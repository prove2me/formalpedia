-- Prove2me | solution 1 for PolyaBridge.CoreMinmax.form_energy_bound_of_rayleigh_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:30:35.095495+00:00
-- url     : https://prove2.me/submissions/366de68a-c836-4f56-a501-555a06d8b2d2

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
open PolyaBridge PolyaBridge.CoreMinmax
open Set Filter Topology
open scoped InnerProductSpace
variable {V H : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]
namespace PolyaBridge.CoreMinmax
theorem _root_.solution (B : V →L[ℝ] V →L[ℝ] ℝ)
    (J : V →L[ℝ] H) (hJ : Function.Injective J) {v : V} {A : ℝ}
    (hA : 0 ≤ A) (hRayleigh : formRayleigh B J v ≤ ENNReal.ofReal A) :
    B v v ≤ A * ‖J v‖ ^ 2 := by
  by_cases hv0 : v = 0
  · simp [hv0]
  have hJv0 : J v ≠ 0 := by
    intro hz
    exact hv0 (hJ (by simpa using hz))
  have hMassPos : 0 < ‖J v‖ ^ 2 := by positivity
  have hMass0 : ENNReal.ofReal (‖J v‖ ^ 2) ≠ 0 :=
    ne_of_gt (ENNReal.ofReal_pos.mpr hMassPos)
  have hMassTop : ENNReal.ofReal (‖J v‖ ^ 2) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hEnergy : ENNReal.ofReal (B v v) ≤
      ENNReal.ofReal A * ENNReal.ofReal (‖J v‖ ^ 2) :=
    (ENNReal.div_le_iff hMass0 hMassTop).mp hRayleigh
  rw [← ENNReal.ofReal_mul hA] at hEnergy
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hA (sq_nonneg _))).mp hEnergy
end PolyaBridge.CoreMinmax
