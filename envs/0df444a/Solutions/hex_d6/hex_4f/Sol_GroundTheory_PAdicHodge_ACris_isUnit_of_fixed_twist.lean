-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.isUnit_of_fixed_twist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T15:39:50.207548+00:00
-- url     : https://prove2.me/submissions/9872e8a4-4826-4c20-b3af-86e37674ab13

import Mathlib
import Definitions.hex_10.hex_d2.Def_GroundTheory_PAdicHodge_BCrisEigenFixed
import Definitions.hex_69.hex_7f.Def_GroundTheory_PAdicHodge_BCrisEigenChar
import Definitions.hex_92.hex_3d.Def_GroundTheory_PAdicHodge_BCrisEigenMaps
import Definitions.hex_fd.hex_c5.Def_GroundTheory_PAdicHodge_BCrisEigen
import Theorems.hex_cf.hex_3a.Thm_GroundTheory_PAdicHodge_ACris_IsACrisFraction_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.ACris
open GroundTheory.LocalField EigenWitt EigenChar
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
variable {L : IntermediateField ℚ_[p] (PadicAlgCl p)}
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution {R F G : Type*} [CommRing R] [IsDomain R] [Field F] [Group G]
    [MulSemiringAction G F] (g : R →+* F) (hg : Function.Injective g) (act : G → R → R)
    (hequiv : ∀ σ y, g (act σ y) = σ • g y)
    (hunit : ∀ B : R, B ≠ 0 → (∀ σ, act σ B = B) → IsUnit B)
    {b : R} (hb0 : b ≠ 0) {f : ℕ} (hf : 0 < f) (c T : Rˣ) (n : ℤ)
    (hfix : ∀ σ : G, σ • (g b ^ f * (g ↑c)⁻¹ * g ↑T ^ n) = g b ^ f * (g ↑c)⁻¹ * g ↑T ^ n) :
    IsUnit b := by
  set B := b ^ f * ↑c⁻¹ * ↑(T ^ n) with hB
  have hgT : g ↑(T ^ n) = g ↑T ^ n := by
    have h := congrArg Units.val (map_zpow (Units.map (g : R →* F)) T n)
    rw [Units.val_zpow_eq_zpow_val] at h
    exact h
  have hgB : g B = g b ^ f * (g ↑c)⁻¹ * g ↑T ^ n := by
    rw [hB, map_mul, map_mul, map_pow, map_units_inv, hgT]
  have hB0 : B ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _ hb0) (Units.ne_zero _)) (Units.ne_zero _)
  have hBu : IsUnit B := hunit B hB0 fun σ => hg (by rw [hequiv, hgB, hfix])
  have hbf : b ^ f = B * ↑c * ↑(T ^ (-n)) := by
    rw [hB]
    have e1 : (↑c⁻¹ : R) * ↑c = 1 := Units.inv_mul c
    have e2 : (↑(T ^ n) : R) * ↑(T ^ (-n)) = 1 := by
      rw [← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]
    calc b ^ f = b ^ f * ((↑c⁻¹ * ↑c) * (↑(T ^ n) * ↑(T ^ (-n)))) := by rw [e1, e2, one_mul, mul_one]
      _ = _ := by ring
  have hbfu : IsUnit (b ^ f) := by
    rw [hbf]
    exact (hBu.mul c.isUnit).mul (Units.isUnit _)
  exact (isUnit_pow_iff hf.ne').1 hbfu
end GroundTheory.PAdicHodge.ACris
