-- Prove2me | solution 1 for OAI.Computability.BorderVNP.Diagonal.exists_chosen_signed_calendar
-- status  : ACCEPTED   (prove)
-- author  : @plainreed
-- created : 2026-12-08T20:47:32.627013+00:00
-- url     : https://prove2.me/submissions/8f41bc88-298a-47c5-b969-f5ed6ec12e9d

import Mathlib
import Definitions.hex_1e.hex_55.Def_BorderChosen433D01
import Definitions.hex_c2.hex_b1.Def_BorderChosen433D02
import Definitions.hex_0c.hex_29.Def_BorderChosen433D03
import Definitions.hex_e4.hex_fa.Def_BorderMachine433D01
import Definitions.hex_0a.hex_62.Def_BorderMachine433D02
import Definitions.hex_c6.hex_46.Def_BorderMachine433D04
import Definitions.hex_29.hex_51.Def_BorderPhysical433D01
import Definitions.hex_e5.hex_f7.Def_BorderPhysical433D02
import Definitions.hex_a9.hex_2e.Def_BorderSite433
import Definitions.hex_ff.hex_b6.Def_BorderStretchReader433
import Theorems.hex_3f.hex_ab.Thm_OAI_Computability_BorderVNP_Diagonal_exists_signed_seed_schedule
import Definitions.hex_a9.hex_20.Def_OAIQ682EF000

/- Derived from OpenAI, openai/math 3344da59991ed94f9ba711217b29c1d760badfa6
   (Apache 2.0). Adapted to Prove2Me, Lean 4.33.1. -/
set_option linter.all false
set_option autoImplicit false

namespace OAI.Computability.VPVNP.MotifGrid
end OAI.Computability.VPVNP.MotifGrid
namespace OAI.Computability.BorderVNP.CellSparse
end OAI.Computability.BorderVNP.CellSparse
namespace OAI.BinPackingGames.Foundations.Complexity.CookLevin.BoundedExecution
end OAI.BinPackingGames.Foundations.Complexity.CookLevin.BoundedExecution
namespace OAI.Computability.BorderVNP.TeamTapeHandoff
end OAI.Computability.BorderVNP.TeamTapeHandoff
namespace OAI.Computability.BorderVNP.Shortening.StaticRows
end OAI.Computability.BorderVNP.Shortening.StaticRows
namespace OAI.Computability.BorderVNP.TeamTapeInputRoute
end OAI.Computability.BorderVNP.TeamTapeInputRoute
namespace OAI.Computability.BorderVNP.TeamLocalClock
end OAI.Computability.BorderVNP.TeamLocalClock
namespace OAI.Computability.BorderVNP.TeamPrivateFragment
end OAI.Computability.BorderVNP.TeamPrivateFragment
namespace OAI.Computability.BorderVNP.TeamRecords
end OAI.Computability.BorderVNP.TeamRecords
namespace OAI.Computability.VPVNP.LiveProgram
end OAI.Computability.VPVNP.LiveProgram
namespace OAI.Computability.BorderVNP.Packing.Directory
end OAI.Computability.BorderVNP.Packing.Directory
namespace OAI.Computability.BorderVNP.GeometryFrameEncoding
end OAI.Computability.BorderVNP.GeometryFrameEncoding
namespace OAI.Computability.BorderVNP.GridPlacement
end OAI.Computability.BorderVNP.GridPlacement
namespace OAI.Computability.BorderVNP.Crossing.Profile.Cell
end OAI.Computability.BorderVNP.Crossing.Profile.Cell
namespace OAI.Computability.BorderVNP.CellSparse.Packet.Source
end OAI.Computability.BorderVNP.CellSparse.Packet.Source
namespace OAI.Computability.BorderVNP.Crossing.CellBox
end OAI.Computability.BorderVNP.Crossing.CellBox
namespace OAI.Computability.BorderVNP.Packing.BankBoxOrdinal
end OAI.Computability.BorderVNP.Packing.BankBoxOrdinal
-- OAI.Computability.BorderVNP.CoverLorentzIndex
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

/-- The group cardinal equals the number of congruence tile addresses. -/
theorem deck_card (d : ℕ) : Nat.card (Deck d) = tileCount d := rfl

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMClock
section

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

open Filter

/-- A fixed polynomial in the logarithm fits within the input length,
with a threshold independent of every private computation or message. -/
theorem eventually_polylog_le (A k : ℕ) : ∀ᶠ n : ℕ in atTop, A * (n.log2 + 1)^k ≤ n := by
  have hk := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) k
    (r := 2) (by norm_num)).def (c := ((A+1 : ℕ) : ℝ)⁻¹ / 2^k) (by positivity)
  obtain ⟨L, hL⟩ := eventually_atTop.mp hk
  filter_upwards [eventually_ge_atTop (2^(max L 1))] with n hn
  have hn0 : 0 < n := (Nat.two_pow_pos _).trans_le hn
  have hlarge : max L 1 ≤ n.log2 := (Nat.le_log2 hn0.ne').mpr hn
  have hpos : 1 ≤ n.log2 := (le_max_right _ _).trans hlarge
  have hh := hL n.log2 ((le_max_left ..).trans hlarge)
  simp only [Real.norm_eq_abs, abs_pow, abs_of_nonneg (show 0 ≤ (n.log2 : ℝ) by positivity), abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))] at hh
  have hreal : ((A+1 : ℕ) : ℝ) * 2^k * (n.log2 : ℝ)^k ≤ (2:ℝ)^n.log2 := by
    have hp : 0 < ((A+1 : ℕ) : ℝ) := by positivity
    have htwo : 0 < (2:ℝ)^k := by positivity
    calc
      _ ≤ ((A+1 : ℕ) : ℝ) * 2^k * (((A+1 : ℕ) : ℝ)⁻¹ / 2^k * (2:ℝ)^n.log2) :=
        mul_le_mul_of_nonneg_left hh (by positivity)
      _ = (2:ℝ)^n.log2 := by field_simp
  have hnat : (A+1) * 2^k * n.log2^k ≤ 2^n.log2 := by exact_mod_cast hreal
  calc
    A * (n.log2 + 1)^k ≤ (A+1) * (2*n.log2)^k := by gcongr <;> omega
    _ = (A+1) * 2^k * n.log2^k := by rw [mul_pow, Nat.mul_assoc]
    _ ≤ 2^n.log2 := hnat
    _ ≤ n := (Nat.le_log2 hn0.ne').mp le_rfl

end BurstRAM

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamScales
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamScales

open Filter

/-- Dividing the exterior budget among all other teams cannot exceed it. -/
theorem exterior_links_le (ξ : ℝ) (R n : ℕ) : (R - 1) * link ξ R n ≤ width n (1 - ξ) :=
  (Nat.mul_le_mul_right _ (Nat.sub_le R 1)).trans (Nat.mul_div_le _ _)

/-- Each exterior link retains the indicated power of the input length. -/
theorem link_lower {ξ e : ℝ} {R n : ℕ} (hn : 1 ≤ n) (hR : 0 < R)
    (hRe : (R : ℝ) ≤ (n : ℝ) ^ e) :
    width n (1 - ξ - e) ≤ link ξ R n := by
  rw [link, Nat.le_div_iff_mul_le hR, width, width]
  apply Nat.le_floor
  rw [Nat.cast_mul]
  calc
    _ ≤ (n : ℝ) ^ (1 - ξ - e) * (n : ℝ) ^ e := mul_le_mul
      (Nat.floor_le (Real.rpow_nonneg (by positivity) _)) hRe (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_add (by exact_mod_cast hn : 0 < (n : ℝ)), sub_add_cancel]

/-- Literal, optional pin field, and physical exterior fields give at most three blocks
of initialization records per processor. -/
theorem input_fields_le {α ξ : ℝ} {n : ℕ} (hn : 1 ≤ n) (hξ : 0 ≤ ξ) (hα : ξ ≤ α)
    (R : ℕ) : 2 * literal α n + (R - 1) * link ξ R n ≤ 3 * block ξ n := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hw : ∀ {a b : ℝ}, a ≤ b → width n a ≤ width n b :=
    fun hab => Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hn' hab)
  have ht : literal α n ≤ block ξ n := hw (by linarith)
  have hl := (exterior_links_le ξ R n).trans (hw (show 1 - ξ ≤ 1 - ξ / 3 by linarith))
  change _ ≤ 3 * width n (1 - ξ / 3)
  change literal α n ≤ width n (1 - ξ / 3) at ht
  omega

/-- Any fixed coefficient is eventually absorbed by increasing the exponent by a positive amount. -/
theorem eventually_rpow_gap {a b : ℝ} (hab : a < b) (c : ℝ) :
    ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ a ≤ (n : ℝ) ^ b := by
  have h := (tendsto_rpow_atTop (sub_pos.mpr hab)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.eventually_ge_atTop c, eventually_ge_atTop 1] with n hc hn
  calc
    _ ≤ (n : ℝ) ^ (b - a) * (n : ℝ) ^ a :=
      mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg (by positivity) _)
    _ = _ := by rw [← Real.rpow_add (by exact_mod_cast hn : 0 < (n : ℝ)), sub_add_cancel]

/-- For any fixed number of literal fields, all their deliveries are eventually
smaller than the exterior budget, uniformly in the team size. -/
theorem eventually_literals_le {α ξ : ℝ} (h : ξ < α / 3) (c : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, c * r * literal α n ≤ exterior ξ r n := by
  filter_upwards [eventually_rpow_gap (show 1 - α / 3 < 1 - ξ by linarith) c] with n hn
  have hc : c * literal α n ≤ width n (1 - ξ) := by
    apply Nat.le_floor
    rw [Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_left
      (Nat.floor_le (Real.rpow_nonneg (by positivity : 0 ≤ (n : ℝ)) (1 - α / 3)))
      (by positivity : 0 ≤ (c : ℝ))).trans hn
  intro r
  simpa [exterior, mul_left_comm, mul_assoc] using Nat.mul_le_mul_left r hc

/-- With a positive pack exponent the team graph eventually contains arbitrarily
many vertices. This ensures there are intermediate teams for physical relay routing. -/
theorem eventually_many_teams {α : ℝ} (hα : 0 < α) (τ : ℝ) {K : ℕ} (hK : 0 < K) (m : ℕ) :
    ∀ᶠ n : ℕ in atTop, m ≤ teams α τ K n := by
  have h := (tendsto_rpow_atTop hα).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.eventually_ge_atTop (m : ℝ)] with n hn
  exact (Nat.le_floor hn).trans (Nat.le_mul_of_pos_right _ (pow_pos hK _))

end TeamScales

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeScales
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube

open Filter

/-- Any fixed power of the product-label count fits the prescribed exponent
with a small allowance for the alphabet rounding. -/
theorem eventually_labelCount_power {α : ℝ} (hα : 0 < α) (a k : ℕ) :
    ∀ᶠ n : ℕ in atTop, (labelCount α a n : ℝ)^k ≤ (n : ℝ)^(4*α*a*k) := by
  filter_upwards [TeamScales.eventually_rpow_gap (show 3*α < 4*α by linarith) 2,
    eventually_ge_atTop 1] with n hg hn
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have h1 : 1 ≤ (n:ℝ)^(3*α) := Real.one_le_rpow hn' (by positivity)
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ (n:ℝ)^(3*α) by positivity)
  have h : (alphabet α n : ℝ) ≤ (n:ℝ)^(4*α) := by unfold alphabet; linarith
  calc
    _ ≤ (((n:ℝ)^(4*α))^a)^k := by unfold labelCount; push_cast; gcongr
    _ = _ := by
      rw [← Real.rpow_natCast _ a, ← Real.rpow_mul (by positivity),
        ← Real.rpow_natCast _ k, ← Real.rpow_mul (by positivity)]

end Cube

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalAdvice
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter

private theorem eventually_rpow_le_stretch {σ : ℝ} (hσ : 0 < σ) (a : ℝ) :
    ∀ᶠ n : ℕ in atTop, 2 * (n : ℝ) ^ a ≤ (2 : ℝ) ^ ((n : ℝ) ^ σ) := by
  have hs := (tendsto_rpow_atTop hσ).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have ho := ((isLittleO_rpow_exp_pos_mul_atTop (a / σ)
    (Real.log_pos (by norm_num : (1 : ℝ) < 2))).comp_tendsto hs).bound
    (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [ho] with n hn
  change ‖((n : ℝ) ^ σ) ^ (a / σ)‖ ≤ 1 / 2 * ‖Real.exp (Real.log 2 * (n : ℝ) ^ σ)‖ at hn
  rw [← Real.rpow_mul (Nat.cast_nonneg _), show σ * (a / σ) = a by field_simp,
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    at hn
  linarith

private theorem clog_stretch_le {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 ≤ ρ) :
    ∀ᶠ n : ℕ in atTop, Nat.clog 2 (stretch ρ n + 1) ≤ stretch σ n := by
  filter_upwards [eventually_rpow_le_stretch hσ ρ, eventually_ge_atTop 1] with n hn hnpos
  have hone := Real.one_le_rpow (show 1 ≤ (n : ℝ) by exact_mod_cast hnpos) hρ
  have hf := Nat.lt_floor_add_one ((2 : ℝ) ^ ((n : ℝ) ^ σ))
  change _ < (stretch σ n : ℝ) + 1 at hf
  have hexp : (n : ℝ) ^ ρ ≤ (stretch σ n : ℝ) := by
    linarith
  have hlt : (n : ℝ) ^ ρ < (stretch σ n : ℝ) := by
    by_cases heq : (n : ℝ) ^ ρ = 1
    · have h : 2 ≤ (2 : ℝ) ^ ((n : ℝ) ^ σ) := by linarith
      have hh : 2 ≤ stretch σ n := Nat.le_floor h
      rw [heq]
      exact_mod_cast (by omega : 1 < stretch σ n)
    · linarith
  have hb := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hlt
  rw [Real.rpow_natCast] at hb
  have hlo := Nat.floor_le (by positivity : 0 ≤ (2 : ℝ) ^ ((n : ℝ) ^ ρ))
  change (stretch ρ n : ℝ) ≤ _ at hlo
  have hlt' : stretch ρ n < 2 ^ stretch σ n := by exact_mod_cast hlo.trans_lt hb
  exact Nat.clog_le_of_le_pow hlt'

/-- A single threshold in `n` suffices for all sufficiently small quantities
with a *fixed* polynomial bound in `M`, including their constant factors.
The coefficients and exponents of the polynomial may depend on the chosen
shortening, field characteristic, and fixed algorithm. -/
theorem advice_polynomial_lt_batch {σ ρ : ℝ} (hσ : 0 < σ) (hσρ : σ < ρ) (A d : ℕ) :
    ∀ᶠ n : ℕ in atTop, A * adviceScale σ ρ n ^ d < stretch ρ n := by
  have hgap := (tendsto_rpow_atTop (sub_pos.mpr hσρ)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  let K : ℕ := A * 3 ^ d + 2
  filter_upwards [clog_stretch_le hσ (hσ.trans hσρ).le, eventually_rpow_le_stretch hσ 1,
    hgap.eventually_ge_atTop (d + (K : ℝ) + 1), eventually_ge_atTop 1] with n hlog hn hgap hnpos
  rw [Real.rpow_one] at hn
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hnpos
  have hpos := zero_lt_one.trans_le hn'
  let x : ℝ := (n : ℝ) ^ σ
  have hx : 1 ≤ x := Real.one_le_rpow hn' hσ.le
  have hm : (adviceScale σ ρ n : ℝ) ≤ 3 * 2 ^ x := by
    have hb := Nat.floor_le (by positivity : 0 ≤ (2 : ℝ) ^ ((n : ℝ) ^ σ))
    have hb' : (stretch σ n : ℝ) ≤ 2 ^ x := hb
    have hl' : (Nat.clog 2 (stretch ρ n + 1) : ℝ) ≤ stretch σ n := by exact_mod_cast hlog
    simp only [adviceScale, Nat.cast_add]
    change 2 * (n : ℝ) ≤ 2 ^ x at hn
    linarith
  have hKnat : K ≤ 2 ^ K := (Nat.lt_pow_self (by decide : 1 < 2)).le
  have hK : (K : ℝ) ≤ (2 : ℝ) ^ (K : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hKnat
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have hdom : x * d + K ≤ (n : ℝ) ^ ρ := by
    have hg := mul_le_mul_of_nonneg_right hgap hxpos.le
    change (_ : ℝ) * x ≤ (n : ℝ) ^ (ρ - σ) * (n : ℝ)^σ at hg
    rw [← Real.rpow_add hpos, sub_add_cancel] at hg
    have hKx := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg K)
    nlinarith
  have hbig : (A : ℝ) * (adviceScale σ ρ n : ℝ) ^ d + 1 < (2 : ℝ) ^ ((n : ℝ) ^ ρ) := by
    let y : ℝ := 2 ^ (x * d)
    have hy : 1 ≤ y := Real.one_le_rpow (by norm_num) (by positivity)
    have hpd := pow_le_pow_left₀ (Nat.cast_nonneg _) hm d
    rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ)^x) d, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)] at hpd
    have hp := mul_le_mul_of_nonneg_left hpd (Nat.cast_nonneg A)
    calc
      _ < (K : ℝ) * y := by
        change (A : ℝ) * _ ≤ (A : ℝ) * (3 ^ d * y) at hp
        simp only [K, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        nlinarith
      _ ≤ (2 : ℝ) ^ (K : ℝ) * y := mul_le_mul_of_nonneg_right hK (by positivity)
      _ = (2 : ℝ) ^ (x * d + K) := by rw [Real.rpow_add (by norm_num)]; dsimp [y]; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hdom
  exact Nat.succ_le_iff.mp (Nat.le_floor (by push_cast; linarith : ((A * adviceScale σ ρ n ^ d + 1 : ℕ) : ℝ) ≤ _))

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalAdmissibleRange
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter

/-- Shrinking the batch exponent preserves all the uniform estimates. -/
theorem AdmissibleRange.shrink {p : ℕ → ℕ → Prop} {u v : ℝ}
    (h : AdmissibleRange v p) (huv : u ≤ v) : AdmissibleRange u p := by
  filter_upwards [h,eventually_ge_atTop 1] with n hn one
  intro r hr room
  exact hn r hr (room.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast one : (1:ℝ) ≤ n) huv)))

theorem stretch_one (ρ : ℝ) (n : ℕ) : 1 ≤ stretch ρ n :=
  Nat.le_floor (show ((1:ℕ):ℝ) ≤ (2:ℝ)^((n:ℝ)^ρ) from
    by simpa using Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2) (Real.rpow_nonneg (Nat.cast_nonneg _) _))

/-- Evaluate a previously chosen length window at the actual rounded team size. -/
theorem AdmissibleRange.stretched {p : ℕ → ℕ → Prop} {ω ρ : ℝ}
    (h : AdmissibleRange ω p) (inside : ρ ≤ ω) :
    ∀ᶠ n : ℕ in atTop, p n (stretch ρ n) := by
  filter_upwards [h.shrink inside] with n hn
  exact hn _ (stretch_one ..) (Nat.floor_le (by positivity))

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedCoverScale
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CoverScale

open Cover Filter TeamScales
open scoped Classical

variable (I : Type*) [Fintype I]

/-- Exact volume at offset `k` from the first stable depth. -/
theorem sites_stable (k : ℕ) : sites I (k + 1) = factor I ^ k * sites I 1 := by
  simp only [sites, Fintype.card_fun, ← Nat.card_eq_fintype_card (α := Deck _), deck_card]
  rw [tileCount_eq k, mul_pow, factor, ← pow_mul (7 ^ 3) k,
    ← pow_mul (7 ^ 3) (Fintype.card I), Nat.mul_comm k (Fintype.card I)]

/-- Every additional stable level contributes exactly one growth factor. -/
theorem sites_add {h : ℕ} (hh : 1 ≤ h) (loss : ℕ) :
    sites I (h + loss) = factor I ^ loss * sites I h := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hh
  calc
    _ = factor I ^ (k + loss) * sites I 1 := by
      rw [show h + loss = (k + loss) + 1 by omega, sites_stable]
    _ = factor I ^ loss * (factor I ^ k * sites I 1) := by rw [pow_add]; ring
    _ = _ := by rw [← sites_stable, show k + 1 = h by omega]

private theorem sites_pos (h : ℕ) : 0 < sites I h := Fintype.card_pos

/-- The rounded cover count lies between the target and the target divided
by one tower step. -/
theorem initial_sites [Nonempty I] {r n : ℕ}
    (h : (sites I 1 : ℝ) ≤ (r : ℝ) * (n : ℝ) ^ (9 / 10 : ℝ)) :
    (r : ℝ) * (n : ℝ) ^ (9 / 10 : ℝ) / factor I < sites I (initialDepth I r n) ∧
    (sites I (initialDepth I r n) : ℝ) ≤ (r : ℝ) * (n : ℝ) ^ (9 / 10 : ℝ) := by
  let x := (r : ℝ) * (n : ℝ) ^ (9 / 10 : ℝ) / sites I 1
  have hb : 0 < (sites I 1 : ℝ) := by exact_mod_cast sites_pos I 1
  have hx : 1 ≤ x := (le_div_iff₀ hb).mpr (by simpa using h)
  have hfloor : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  let k := Nat.log (factor I) ⌊x⌋₊
  have hlo : (factor I : ℝ) ^ k ≤ x := by
    have hz := Nat.pow_log_le_self (factor I) (by omega : ⌊x⌋₊ ≠ 0)
    exact (show (factor I : ℝ) ^ k ≤ (⌊x⌋₊ : ℝ) by exact_mod_cast hz).trans
      (Nat.floor_le (zero_le_one.trans hx))
  have hhi : x < (factor I : ℝ) ^ (k + 1) := by
    have hz := Nat.lt_pow_succ_log_self (one_lt_factor I) ⌊x⌋₊
    simpa using (Nat.floor_lt (zero_le_one.trans hx)).mp hz
  change _ < (sites I (k + 1) : ℝ) ∧ (sites I (k + 1) : ℝ) ≤ _
  rw [sites_stable, Nat.cast_mul, Nat.cast_pow]
  refine ⟨(div_lt_iff₀ (by exact_mod_cast (zero_lt_one.trans (one_lt_factor I)))).mpr ?_,
    (le_div_iff₀ hb).mp hlo⟩
  have hhi' := (div_lt_iff₀ hb).mp hhi
  simpa only [pow_succ, mul_right_comm] using hhi'

/-- For any prescribed terminal depth, all sufficiently large processor
lengths admit the same depth formula for every positive team size. The last
inequality controls the final volume after the full epoch loss. -/
theorem eventually_depths [Nonempty I] (loss m : ℕ) {τ α : ℝ} (hτ : 0 ≤ τ)
    (he : τ * Real.logb 2 ((factor I : ℝ) ^ loss) ≤ α / 10)
    (hα : α / 10 < 9 / 10) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r →
      let start := initialDepth I r n
      let terminal := start - loss * epochs τ n
      m + 1 ≤ terminal ∧ terminal + loss * epochs τ n = start ∧
      (r : ℝ) * (n : ℝ) ^ (9 / 10 : ℝ) / factor I < sites I start ∧
      (sites I start : ℝ) ≤ (r : ℝ) * (n : ℝ) ^ (9 / 10 : ℝ) ∧
      (r : ℝ) * (n : ℝ) ^ (9 / 10 - α / 10 : ℝ) / factor I < sites I terminal := by
  have hbase : 1 ≤ (factor I : ℝ) := by exact_mod_cast (one_lt_factor I).le
  have hb : 0 < (sites I 1 : ℝ) := by exact_mod_cast sites_pos I 1
  have hg := eventually_rpow_gap hα ((factor I : ℝ) ^ m * sites I 1)
  filter_upwards [hg, eventually_ge_atTop 1] with n hn hn1
  intro r hr start terminal
  have hr1 : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hn1)
  let L := loss * epochs τ n
  have hL : (factor I : ℝ) ^ L ≤ (n : ℝ) ^ (α / 10) := by
    rw [show L = loss * epochs τ n by rfl, pow_mul]
    exact epoch_growth_le (one_le_pow₀ hbase) hn1 hτ he
  have htarget : (factor I : ℝ) ^ (m + L) * sites I 1 ≤ (r : ℝ) * (n : ℝ) ^ (9 / 10 : ℝ) := by
    calc
      _ = ((factor I : ℝ) ^ m * sites I 1) * (factor I : ℝ) ^ L := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hL (by positivity)
      _ ≤ (n : ℝ) ^ (9 / 10 : ℝ) := hn
      _ ≤ _ := le_mul_of_one_le_left (Real.rpow_nonneg hnpos.le _) hr1
  have hoff : m + L ≤ Nat.log (factor I) ⌊(r : ℝ) * (n : ℝ) ^ (9 / 10 : ℝ) / sites I 1⌋₊ := by
    apply Nat.le_log_of_pow_le (one_lt_factor I)
    apply Nat.le_floor
    simpa only [Nat.cast_pow] using (le_div_iff₀ hb).mpr htarget
  have hstart : m + L + 1 ≤ start := Nat.succ_le_succ hoff
  have ht : m + 1 ≤ terminal := by dsimp only [terminal]; change m + 1 ≤ start - L; omega
  have hsum : terminal + L = start := by dsimp only [terminal]; change start - L + L = start; omega
  have hbottom := (le_mul_of_one_le_left hb.le (one_le_pow₀ hbase (n := m + L))).trans htarget
  obtain ⟨hlo, hhi⟩ := initial_sites I hbottom
  refine ⟨ht, hsum, hlo, hhi, ?_⟩
  have heq : (sites I start : ℝ) = (factor I : ℝ) ^ L * sites I terminal := by
    rw [← hsum, sites_add I (show 1 ≤ terminal by omega), Nat.cast_mul, Nat.cast_pow]
  have hfactor : 0 < (factor I : ℝ) := zero_lt_one.trans_le hbase
  change (r : ℝ) * (n : ℝ) ^ (9 / 10 : ℝ) / factor I < sites I start at hlo
  rw [heq] at hlo
  apply (div_lt_iff₀ hfactor).mpr
  apply lt_of_mul_lt_mul_right (a := (n : ℝ) ^ (α / 10)) _ (Real.rpow_nonneg hnpos.le _)
  calc
    _ = (r : ℝ) * (n : ℝ) ^ (9 / 10 : ℝ) := by
      rw [mul_assoc, ← Real.rpow_add hnpos, sub_add_cancel]
    _ < ((factor I : ℝ) ^ L * sites I terminal) * factor I := (div_lt_iff₀ hfactor).mp hlo
    _ ≤ ((n : ℝ) ^ (α / 10) * sites I terminal) * factor I := by gcongr
    _ = _ := by ring

end Packing.CoverScale

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingLoad
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Routing

open Finset

variable {R : ℕ}

/-- Each relay handles at most one bit per full round and one more in the
last, possibly incomplete round. -/
theorem pairLoad_le (hR : 2 < R) (u w v : Fin R) (width : ℕ) :
    pairLoad hR u w v width ≤ width / (R - 2) + 1 := by
  by_cases h : u ≠ w
  · rw [pairLoad, pairBits, dite_eq_left h]
    rw [← card_range (width / (R - 2) + 1)]
    apply card_le_card_of_injOn (fun j ↦ j / (R - 2))
    · intro j hj
      have hj' := mem_range.mp (mem_filter.mp hj).1
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hj'.le))
    · intro i hi j hj hij
      have he := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
      have hm := congrArg Fin.val (((pool u w).orderEmbOfFin (pool_card h)).injective he)
      change i % (R - 2) = j % (R - 2) at hm
      change i / (R - 2) = j / (R - 2) at hij
      calc
        i = i % (R - 2) + (R - 2) * (i / (R - 2)) := (Nat.mod_add_div ..).symm
        _ = j % (R - 2) + (R - 2) * (j / (R - 2)) := by rw [hm, hij]
        _ = j := Nat.mod_add_div ..
  · simp [pairLoad, pairBits, h]

/-- In one direction on a block, the endpoint's total demand is divided by
the relay count, with at most one extra bit for each possible partner. -/
theorem legLoad_le (hR : 2 < R) (width : Fin R → Fin R → ℕ) (u v : Fin R) :
    legLoad hR width u v ≤ (∑ w, demand width u w) / (R - 2) + R := by
  have hsum : (∑ w, demand width u w / (R - 2)) ≤ (∑ w, demand width u w) / (R - 2) := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < R - 2)).2
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun _ _ ↦ Nat.div_mul_le_self _ _
  calc
    legLoad hR width u v ≤ ∑ w, (demand width u w / (R - 2) + 1) :=
      sum_le_sum fun w _ ↦ pairLoad_le hR u w v _
    _ = (∑ w, demand width u w / (R - 2)) + R := by simp [sum_add_distrib]
    _ ≤ _ := Nat.add_le_add_right hsum R

/-- Equation (8.2), with integer division and both uses of the same physical
block counted. `X` denotes the exterior communication budget of one team. -/
theorem blockLoad_le (hR : 2 < R) (width : Fin R → Fin R → ℕ) (X : ℕ)
    (budget : ∀ u, ∑ w, demand width u w ≤ X / 64) (u v : Fin R) :
    legLoad hR width u v + legLoad hR width v u ≤ 2 * (X / (64 * (R - 2)) + R) := by
  have dir (x y : Fin R) : legLoad hR width x y ≤ X / (64 * (R - 2)) + R := by
    rw [← Nat.div_div_eq_div_mul]
    exact (legLoad_le hR width x y).trans (Nat.add_le_add_right (Nat.div_le_div_right (budget x)) _)
  rw [two_mul]
  exact Nat.add_le_add (dir u v) (dir v u)

end Routing

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDirectory
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

/-- Sparse output never exceeds the number of candidates. -/
theorem Layout.directory_length_le (d : Layout) (p l : ℕ → ℕ × ℕ) :
    (d.directory p l).length ≤ d.candidates := by
  unfold directory
  simpa only [List.length_map, List.length_range] using List.length_filter_le _ ((List.range d.candidates).map (d.row p l))

end Packing.Directory

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.CompressionBudget
section

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression

open Filter Asymptotics

/-- Every fixed power of the binary logarithm is eventually absorbed by any
positive gap between two real power exponents, with any prescribed coefficient. -/
theorem eventually_absorb_polylog (A : ℝ) (k : ℕ) {a b ε : ℝ} (hab : a < b) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, A * (n : ℝ) ^ a * (n.log2 + 1 : ℝ) ^ k ≤ ε * (n : ℝ) ^ b := by
  let D := ⌈(b - a)⁻¹⌉₊ + 1
  let M := ⌈A / ε⌉₊
  have hD : 0 < (D : ℝ) := by dsimp [D]; positivity
  have hgap : (D : ℝ)⁻¹ ≤ b - a := by
    have hceil := Nat.le_ceil ((b - a)⁻¹)
    have hle : (b - a)⁻¹ ≤ (D : ℝ) := by dsimp [D]; push_cast; linarith
    simpa only [inv_inv] using (inv_le_inv₀ hD (inv_pos.mpr (sub_pos.mpr hab))).mpr hle
  filter_upwards [BurstRAM.eventually_polylog_le (M ^ D) (k * D), eventually_ge_atTop 1] with n hn hn1
  have hbase : 1 ≤ (n : ℝ) := by exact_mod_cast hn1
  have hnpos : 0 < (n : ℝ) := by linarith
  have hpoly : ((M : ℝ) * (n.log2 + 1 : ℝ) ^ k) ^ D ≤ n := by
    rw [mul_pow, ← pow_mul]
    exact_mod_cast hn
  have hsmall : (M : ℝ) * (n.log2 + 1 : ℝ) ^ k ≤ (n : ℝ) ^ (b - a) := by
    apply le_trans _ (Real.rpow_le_rpow_of_exponent_le hbase hgap)
    apply (Real.le_rpow_inv_iff_of_pos (by positivity) hnpos.le hD).mpr
    simpa only [Real.rpow_natCast] using hpoly
  have hA : A ≤ ε * M := by
    have hm := Nat.le_ceil (A / ε)
    rwa [div_le_iff₀ hε, mul_comm] at hm
  calc
    _ ≤ (ε * M) * (n : ℝ) ^ a * (n.log2 + 1 : ℝ) ^ k := by gcongr
    _ = ε * (n : ℝ) ^ a * ((M : ℝ) * (n.log2 + 1 : ℝ) ^ k) := by ring
    _ ≤ ε * (n : ℝ) ^ a * (n : ℝ) ^ (b - a) := by gcongr
    _ = ε * (n : ℝ) ^ b := by rw [mul_assoc, ← Real.rpow_add hnpos]; ring_nf

end Compression

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedPotential
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing

open Filter TeamScales

/-- A positive gap between exponents absorbs constants even when the target power is rounded
to an integral processor width. -/
theorem eventually_le_rounded_width {a b ε : ℝ} (hab : a < b) (hb : 0 < b) (hε : 0 < ε)
    (A : ℝ) : ∀ᶠ n : ℕ in atTop, A * (n : ℝ) ^ a ≤ ε * width n b := by
  have hgap := VPVNP.Compression.eventually_absorb_polylog A 0 hab
    (show 0 < ε / 2 by positivity)
  have hbig := ((tendsto_rpow_atTop hb).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 2
  filter_upwards [hgap, hbig] with n hn hn'
  simp only [pow_zero, mul_one] at hn
  have hf := Nat.lt_floor_add_one ((n : ℝ) ^ b)
  change _ < (width n b : ℝ) + 1 at hf
  change 2 ≤ (n : ℝ) ^ b at hn'
  exact hn.trans (by nlinarith [mul_nonneg hε.le (show 0 ≤ 2 * (width n b : ℝ) - (n : ℝ)^b by linarith)])

end Packing

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.PolynomialBounds
section

namespace OAI
namespace Computability
namespace VPVNP

namespace PolynomiallyBounded

variable {f g : ℕ → ℕ}

theorem const (c : ℕ) : PolynomiallyBounded (fun _ => c) :=
  ⟨c, 0, 0, fun _ _ => by simp⟩

theorem id : PolynomiallyBounded (fun n => n) :=
  ⟨1, 1, 0, fun _ _ => by simp⟩

theorem add (hf : PolynomiallyBounded f) (hg : PolynomiallyBounded g) :
    PolynomiallyBounded (fun n => f n + g n) := by
  obtain ⟨A, a, N, hA⟩ := hf
  obtain ⟨B, b, M, hB⟩ := hg
  refine ⟨A + B, max a b, max 1 (max N M), fun n hn => ?_⟩
  have hn₁ : 1 ≤ n := (le_max_left ..).trans hn
  have hN : N ≤ n := (le_max_left ..).trans ((le_max_right ..).trans hn)
  have hM : M ≤ n := (le_max_right ..).trans ((le_max_right ..).trans hn)
  rw [Nat.add_mul]
  apply Nat.add_le_add
  · exact (hA n hN).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn₁ (le_max_left ..)))
  · exact (hB n hM).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn₁ (le_max_right ..)))

theorem mul (hf : PolynomiallyBounded f) (hg : PolynomiallyBounded g) :
    PolynomiallyBounded (fun n => f n * g n) := by
  obtain ⟨A, a, N, hA⟩ := hf
  obtain ⟨B, b, M, hB⟩ := hg
  refine ⟨A * B, a + b, max N M, fun n hn => ?_⟩
  calc
    f n * g n ≤ (A * n ^ a) * (B * n ^ b) :=
      Nat.mul_le_mul (hA n ((le_max_left ..).trans hn)) (hB n ((le_max_right ..).trans hn))
    _ = (A * B) * n ^ (a + b) := by rw [pow_add]; ac_rfl

theorem pow (hf : PolynomiallyBounded f) (b : ℕ) :
    PolynomiallyBounded (fun n => f n ^ b) := by
  obtain ⟨A, a, N, hA⟩ := hf
  exact ⟨A ^ b, a * b, N, fun n hn =>
    by simpa only [mul_pow, pow_mul] using Nat.pow_le_pow_left (hA n hn) b⟩

/-- Absorb the finite initial segment of a bounded function into its leading constant. -/
theorem exists_global_bound (hf : PolynomiallyBounded f) :
    ∃ A d : ℕ, ∀ n, f n ≤ A * (n + 1) ^ d := by
  obtain ⟨A, d, N, hA⟩ := hf
  let B := ∑ i ∈ Finset.range N, f i
  refine ⟨A + B, d, fun n => ?_⟩
  by_cases hn : N ≤ n
  · exact (hA n hn).trans (Nat.mul_le_mul (Nat.le_add_right ..)
      (Nat.pow_le_pow_left (Nat.le_succ _) d))
  · have hB : f n ≤ B := Finset.single_le_sum (fun i _ => Nat.zero_le (f i))
      (Finset.mem_range.mpr (Nat.lt_of_not_ge hn))
    exact hB.trans ((Nat.le_add_left B A).trans
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _))))

end PolynomiallyBounded

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingCapacity
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Routing

open Filter TeamScales

private theorem fit_integer {r R t H : ℕ} (hr : 1 ≤ r) (hR : 2 < R)
    (hlink : 8 * R ≤ t / R) (hhead : 4 * H ≤ r * (t / R)) :
    H + 2 * (r * t / (64 * (R - 2)) + R) ≤ r * (t / R) := by
  let k := t / R
  let q := r * t / (64 * (R - 2))
  have hround : t < (k + 1) * R :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < R)).mp (Nat.lt_succ_self k)
  have hround' : t ≤ (2 * k) * R := by
    apply hround.le.trans (Nat.mul_le_mul_right R ?_)
    change 8 * R ≤ k at hlink
    omega
  have hden : 8 * R ≤ 64 * (R - 2) := by omega
  have hq := (Nat.mul_le_mul_left q hden).trans (Nat.div_mul_le_self (r*t) (64*(R-2)))
  have hq' : (4*q) * (2*R) ≤ (r*k) * (2*R) := by
    calc
      _ = q * (8 * R) := by ring
      _ ≤ r * t := hq
      _ ≤ r * (2 * k * R) := Nat.mul_le_mul_left r hround'
      _ = _ := by ring
  have hquarter : 4 * q ≤ r*k := Nat.le_of_mul_le_mul_right hq' (by omega)
  have hk : k ≤ r*k := Nat.le_mul_of_pos_left k hr
  change 4*H ≤ r*k at hhead
  change 8*R ≤ k at hlink
  change H + 2*(q + R) ≤ r*k
  omega

/-- Under the scale inequalities of §7, every team block has room for the
broadcast and both relay directions. The threshold is independent of the
number of processors per team and the contents of the demand lists. -/
theorem eventually_fit_block {α ξ : ℝ} (hξ : 0 ≤ ξ)
    (hgap : ξ + 2 * α < 1 / 25) :
    ∀ᶠ n : ℕ in atTop, ∀ (r R H : ℕ) (hR : 2 < R), 1 ≤ r →
      (R : ℝ) ≤ (n : ℝ) ^ (2 * α) → (H : ℝ) ≤ r * (n : ℝ) ^ (24 / 25 : ℝ) →
      ∀ width : Fin R → Fin R → ℕ, (∀ u, ∑ w, demand width u w ≤ exterior ξ r n / 64) →
      ∀ u v : Fin R, H + legLoad hR width u v + legLoad hR width v u ≤ r * link ξ R n := by
  have hb : 0 < 1 - ξ - 2 * α := by linarith
  have small := Packing.eventually_le_rounded_width
    (show 2 * α < 1 - ξ - 2 * α by linarith) hb zero_lt_one 8
  have head := Packing.eventually_le_rounded_width
    (show (24 / 25 : ℝ) < 1 - ξ - 2 * α by linarith) hb zero_lt_one 4
  filter_upwards [small, head, eventually_ge_atTop 1] with n hs hh hn
  intro r R H hR hr hteam hheader width budget u v
  have low := link_lower (ξ := ξ) hn (by omega : 0 < R) hteam
  rw [one_mul] at hs hh
  have hs' : 8 * R ≤ link ξ R n := by
    apply le_trans _ low
    exact_mod_cast (calc
      (8 : ℝ) * R ≤ 8 * (n : ℝ) ^ (2 * α) := by gcongr
      _ ≤ _ := hs)
  have hh' : 4 * H ≤ r * link ξ R n := by
    apply le_trans _ (Nat.mul_le_mul_left r low)
    exact_mod_cast (calc
      (4 : ℝ) * H ≤ 4 * (r * (n : ℝ) ^ (24 / 25 : ℝ)) := by gcongr
      _ = (r : ℝ) * (4 * (n : ℝ) ^ (24 / 25 : ℝ)) := by ring
      _ ≤ (r : ℝ) * TeamScales.width n (1 - ξ - 2 * α) := by gcongr)
  rw [Nat.add_assoc]
  exact (Nat.add_le_add_left (blockLoad_le hR width (exterior ξ r n) budget u v) H).trans
    (fit_integer hr hR hs' hh')

end Routing

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.VerifierMachineCook
section

namespace OAI
namespace Computability
namespace VPVNP

namespace CookCircuit

open BinPackingGames.Foundations.Complexity

variable {σ : Type*}

private theorem next_size_le (b : Builder σ) (i : ℕ) (g : CookLevin.Gate) :
    (next b i g).size ≤ b.size + 4 := by
  cases g <;> simp only [next, emit] <;> omega

private theorem compile_size_le (gs : List CookLevin.Gate) (start : ℕ) (b : Builder σ) :
    (compile start b gs).size ≤ b.size + 4 * gs.length := by
  induction gs generalizing start b with
  | nil => simp [compile]
  | cons g gs ih =>
    have h := ih (start + 1) (next b start g)
    have h' := next_size_le b start g
    simp only [compile, List.length_cons]
    omega

theorem toTranscript_size_le (C : CookLevin.Circuit) : transcriptSize C ≤ 4 * C.gates.length := by
  simpa [transcriptSize, initial] using
    compile_size_le C.gates C.inputs (initial (fun i : Fin C.inputs => Sum.inl i))

end CookCircuit

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeGroupLoad
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube

open Finset

/-- Padding uses less than one extra block per label pair. -/
theorem pairWidth_bounds {W : ℝ} (hW : 0 ≤ W) {b Z : ℕ} (hb : 0 < b) (hZ : 0 < Z) :
    4*W ≤ (pairWidth W b Z : ℝ)*Z^2 ∧
      (pairWidth W b Z : ℝ)*Z^2 < 4*W + b*Z^2 := by
  let D := (b * Z^2 : ℕ)
  have hD : (0 : ℝ) < D := by dsimp [D]; positivity
  have lo := (div_le_iff₀ hD).mp (Nat.le_ceil (4*W/D))
  have hi := Nat.ceil_lt_add_one (show 0 ≤ 4*W/D by positivity)
  have hi' := (mul_lt_mul_iff_left₀ hD).mpr hi
  rw [add_mul,div_mul_cancel₀ _ hD.ne',one_mul] at hi'
  simp only [pairWidth,Nat.cast_mul]
  dsimp [D] at lo hi'
  push_cast at lo hi' ⊢
  constructor <;> linarith only [lo,hi']

end Cube

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeBudget
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube

/-- The packet incidences occupy at most all padded slots. -/
theorem packet_count (n d blocks b : ℕ) :
    Fintype.card (Packet n d blocks) * (2^n*b) ≤ padded n d blocks b := by
  classical
  have hi := Fintype.card_congr (packetEquiv n d blocks b)
  have cardTail : Fintype.card ((Fin n → Bool) × Fin b) = 2^n*b := by simp
  change _ = Fintype.card ((Packet n d blocks) × ((Fin n → Bool) × Fin b)) at hi
  rw [Fintype.card_prod (Packet n d blocks) _] at hi
  rw [cardTail] at hi
  rw [← hi]
  simp only [Fintype.card_prod, Fintype.card_fin]
  have h := Fintype.card_subtype_le (fun p : Label (n+1) d × Label (n+1) d ↦
    ∀ i, p.1 i ≠ p.2 i)
  change Fintype.card (FullPair (n+1) d) ≤ _ at h
  simpa only [padded, Label, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, sq, mul_comm]
    using Nat.mul_le_mul_right (blocks*b) h

end Cube

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicPaddedCapacity
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicCapacity

open Cover Epoch Crossing
open scoped Classical

/-- Congruence reduction gives enough distinct initial tiles for every
intermediate stage, uniformly in the varying cover level. -/
theorem tiles_mono (I : Type*) [Fintype I] {l z : ℕ} (h : l ≤ z) :
    Fintype.card (I → Deck l) ≤ Fintype.card (I → Deck z) :=
  Fintype.card_le_of_surjective (fun x i => deckReduction h (x i))
    (Function.Surjective.piMap fun _ : I => deckReduction_surjective h)

/-- Subdivision and pack replication multiply the linear volume only by
their fixed arities. -/
theorem Shape.subdivide_volume (s : Shape) (extra V : ℕ) :
    (s.subdivide extra).volume V ≤ (2*extra+1)*s.volume V := by
  simp only [Shape.volume,Shape.subdivide]
  nlinarith

theorem Shape.parallel_volume (s : Shape) {fan : ℕ} (hf : 1 ≤ fan) (V : ℕ) :
    (s.parallel fan).volume V ≤ fan*s.volume V := by
  simp only [Shape.volume,Shape.parallel]
  nlinarith [Nat.mul_le_mul_right (V+1) hf]

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

theorem sewFactor_pos (bins : ℕ) : 1 ≤ sewFactor e bins := by unfold sewFactor; omega

/-- Concrete stable row capacity of a combine: K complete old arrays plus the
fixed cut and bank rectangles. Unused cable names are all charged in this bound. -/
theorem Shape.sew_volume (s : Shape) (bins V seeds : ℕ) (hs : seeds ≤ V*bins) :
    (s.sew e seeds).volume V ≤ sewFactor e bins*s.volume V := by
  let N := s.volume V
  let bank := Fintype.card (StaticRows.TemplateSite e)+Fintype.card (StaticRows.TemplateEdge e)
  let bands := 3*(2*D+1)
  have hsites : s.sites+V+1 ≤ N := by dsimp [N,Shape.volume]; omega
  have hedges : bands*s.edges ≤ bands*N := Nat.mul_le_mul_left _ (by dsimp [N,Shape.volume]; omega)
  have htiles : V ≤ N := by dsimp [N,Shape.volume]; omega
  have hb : seeds*bank ≤ bins*bank*N := (Nat.mul_le_mul_right _ hs).trans (by
    rw [show V*bins*bank = bins*bank*V by ring]
    exact Nat.mul_le_mul_left _ htiles)
  calc
    _ = s.sites+V+1 + bands*s.edges + seeds*bank := by
      simp only [Shape.volume,Shape.sew,StaticRows.edgeCapacity_eq,StaticRows.siteCapacity,bank,bands]; ring
    _ ≤ N + bands*N + bins*bank*N := Nat.add_le_add (Nat.add_le_add hsites hedges) hb
    _ = _ := by change _ = (bands+bins*bank+1)*N; ring

/-- Capacity growth throughout the subrounds, even if every possible band
and bank is reserved at every stage. -/
theorem combineRows_le {fan : ℕ} (hf : 1 ≤ fan) (V bins : ℕ) (seeds : ℕ → ℕ)
    (hs : ∀ j, seeds j ≤ V*bins) (base : Shape) (j : ℕ) :
    (combineRows e fan seeds base j).volume V ≤ (sewFactor e bins*fan)^j * base.volume V := by
  induction j with
  | zero => simp [combineRows]
  | succ j ih =>
    calc
      _ ≤ sewFactor e bins*((combineRows e fan seeds base j).parallel fan).volume V :=
        Shape.sew_volume e _ _ _ _ (hs j)
      _ ≤ sewFactor e bins*(fan*((sewFactor e bins*fan)^j*base.volume V)) :=
        Nat.mul_le_mul_left _ ((Shape.parallel_volume _ hf _).trans (Nat.mul_le_mul_left _ ih))
      _ = _ := by rw [pow_succ]; ring

theorem epochFactor_pos {fan : ℕ} (hf : 1 ≤ fan) (rounds extra bins : ℕ) :
    1 ≤ epochFactor e fan rounds extra bins := by
  exact Nat.mul_pos (Nat.one_le_pow _ _ (Nat.mul_pos (sewFactor_pos e bins) hf)) (by omega)

/-- Actual stable rectangle capacity at every epoch boundary. -/
theorem epochRows_le {fan : ℕ} (hf : 1 ≤ fan) (rounds extra V bins : ℕ) (seeds : ℕ → ℕ → ℕ)
    (hs : ∀ t j, seeds t j ≤ V*bins) (initial : Shape) (t : ℕ) :
    (epochRows e fan rounds extra seeds initial t).volume V ≤
      (epochFactor e fan rounds extra bins)^t * initial.volume V := by
  induction t with
  | zero => simp [epochRows]
  | succ t ih =>
    let old := epochRows e fan rounds extra seeds initial t
    calc
      _ ≤ (sewFactor e bins*fan)^rounds * (old.subdivide extra).volume V :=
        combineRows_le e hf V bins (seeds t) (hs t) _ rounds
      _ ≤ (sewFactor e bins*fan)^rounds *
          ((2*extra+1)*((epochFactor e fan rounds extra bins)^t*initial.volume V)) :=
        Nat.mul_le_mul_left _ ((old.subdivide_volume _ _).trans (Nat.mul_le_mul_left _ ih))
      _ = _ := by rw [pow_succ]; unfold epochFactor; ring

/-- Raw histogram inputs include the K children of the currently processed
node. One remaining combining step already pays for this replication. Thus
there is a single geometric-growth power per epoch, including padded holes. -/
theorem joinedRows_le {fan : ℕ} (hf : 1 ≤ fan) (rounds extra V bins : ℕ) (seeds : ℕ → ℕ → ℕ)
    (hs : ∀ t j, seeds t j ≤ V*bins) (initial : Shape) {t T j : ℕ} (ht : t<T) (hj : j<rounds) :
    let old := epochRows e fan rounds extra seeds initial t
    let sub := combineRows e fan (seeds t) (old.subdivide extra) j
    (sub.parallel fan).volume V ≤ (epochFactor e fan rounds extra bins)^T * initial.volume V := by
  intro old sub
  let C := sewFactor e bins*fan
  let G := epochFactor e fan rounds extra bins
  have hp : 1 ≤ C := Nat.mul_pos (sewFactor_pos e bins) hf
  have hfan : fan ≤ C := Nat.le_mul_of_pos_left fan (sewFactor_pos e bins)
  have pow : fan*C^j ≤ C^rounds := (Nat.mul_le_mul_right _ hfan).trans
    ((by rw [←pow_succ']; exact Nat.pow_le_pow_right hp hj : C*C^j ≤ C^rounds))
  have oldcap := epochRows_le e hf rounds extra V bins seeds hs initial t
  have subcap := combineRows_le e hf V bins (seeds t) (hs t) (old.subdivide extra) j
  calc
    _ ≤ fan*(C^j*((2*extra+1)*(G^t*initial.volume V))) :=
      (sub.parallel_volume hf _).trans (Nat.mul_le_mul_left _ (subcap.trans (Nat.mul_le_mul_left _
        ((old.subdivide_volume _ _).trans (Nat.mul_le_mul_left _ oldcap)))))
    _ = (fan*C^j)*((2*extra+1)*(G^t*initial.volume V)) := by ring
    _ ≤ C^rounds*((2*extra+1)*(G^t*initial.volume V)) := Nat.mul_le_mul_right _ pow
    _ = G^(t+1)*initial.volume V := by rw [pow_succ']; dsimp [G,epochFactor,C]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (epochFactor_pos e hf _ _ _) ht)

end Shortening.PublicCapacity

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeGroupChargeRoom
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open Filter TeamScales

/-- One processor on one team already supplies half the real exterior scale. -/
theorem eventually_exterior_volume_lower {ξ : ℝ} (hξ : 0 < 1 - ξ) :
    ∀ᶠ k : ℕ in atTop, ∀ r R : ℕ, 1 ≤ r → 1 ≤ R →
      (k : ℝ) ^ (1 - ξ) / 2 ≤ (exterior ξ r k * R : ℕ) := by
  filter_upwards [eventually_rpow_gap hξ 2] with k hk
  rw [Real.rpow_zero, mul_one] at hk
  have hfloor := Nat.lt_floor_add_one ((k : ℝ) ^ (1 - ξ))
  change _ < (width k (1 - ξ) : ℝ) + 1 at hfloor
  intro r R hr hR
  have hwidth : width k (1 - ξ) ≤ exterior ξ r k * R :=
    (Nat.le_mul_of_pos_left _ hr).trans (Nat.le_mul_of_pos_right _ hR)
  exact le_trans (by linarith only [hk, hfloor] : (k : ℝ) ^ (1 - ξ) / 2 ≤ width k (1 - ξ))
    (by exact_mod_cast hwidth)

/-- The sum of the rounded physical capacities is at most five volume budgets. -/
theorem eventually_padded_charge {α ξ : ℝ} (hα : 0 < α) (a bc : ℕ) (hbc : 0 < bc)
    (hgap : 8 * α * a < 1 - ξ) :
    ∀ᶠ k : ℕ in atTop, ∀ W : ℝ, (k : ℝ) ^ (1 - ξ) / 2 ≤ W →
      let Z := (alphabet α k) ^ a
      ((blocksFor W bc Z * bc * Z ^ 2 : ℕ) : ℝ) ≤ 5 * W := by
  filter_upwards [eventually_labelCount_power hα a 2,
    eventually_rpow_gap hgap (2 * bc), eventually_ge_atTop 1] with k hZ hgapk hk
  intro W hW Z
  have hpos : 0 < (k : ℝ) := by exact_mod_cast hk
  have hd : 0 < alphabet α k := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hpos _)
  have hZpos : 0 < Z := pow_pos hd a
  have hWpos : 0 ≤ W := (by positivity : 0 ≤ (k : ℝ) ^ (1 - ξ) / 2).trans hW
  have hZ' : (Z : ℝ) ^ 2 ≤ (k : ℝ) ^ (8 * α * a) := by
    have he : 4 * α * a * (2 : ℕ) = 8 * α * a := by push_cast; ring
    rw [he] at hZ
    exact hZ
  have hround : (bc : ℝ) * Z ^ 2 ≤ W := by
    have h := (mul_le_mul_of_nonneg_left hZ' (by positivity : 0 ≤ 2 * (bc : ℝ))).trans hgapk
    linarith only [h, hW]
  have hp := (pairWidth_bounds hWpos hbc hZpos).2
  rw [pairWidth, Nat.mul_comm bc] at hp
  change ((blocksFor W bc Z * bc : ℕ) : ℝ) * Z ^ 2 < _ at hp
  rw [Nat.cast_mul, Nat.cast_pow]
  linarith only [hp, hround]

/-- Uniform thresholds for the coordinate fraction, single-group load, padded
volume and incoming data of a physical team schedule. -/
theorem eventually_group_charge_room {α ξ : ℝ} (hα : 0 < α) (hξ : ξ < α / 3)
    (a bc M : ℕ) (hbc : 0 < bc) (hgap : 8 * α * a < 1 - ξ) :
    ∀ᶠ k : ℕ in atTop, ∀ r R : ℕ, 1 ≤ r → 1 ≤ R → (R : ℝ) ≤ (k : ℝ) ^ (2 * α) →
      let d := alphabet α k
      let W := exterior ξ r k * R
      (a : ℝ) / d ≤ 1 / 10 ^ 6 ∧ 1024 * (10 * (M + 1) + 4) * R ≤ d ∧
        blocksFor W bc (d ^ a) * bc * (d ^ a) ^ 2 ≤ 5 * W ∧
        ∀ width : ℕ, width ≤ 3 * R * r * literal α k → 4096 * width ≤ W := by
  have hext : 0 < 1 - ξ := lt_of_le_of_lt (by positivity) hgap
  let C : ℕ := 1024 * (10 * (M + 1) + 4)
  filter_upwards [eventually_rpow_gap (show 0 < 3 * α by positivity) (10 ^ 6 * (a : ℝ)),
    eventually_rpow_gap (show 2 * α < 3 * α by linarith) C,
    eventually_padded_charge hα a bc hbc hgap, eventually_exterior_volume_lower hext,
    eventually_literals_le hξ 12288, eventually_ge_atTop 1] with k ha hC hpad hW hdata hk
  intro r R hr hR hRmax d W
  have hceil : (k : ℝ) ^ (3 * α) ≤ d := Nat.le_ceil _
  have hd : 0 < (d : ℝ) := (Real.rpow_pos_of_pos (by exact_mod_cast hk) _).trans_le hceil
  rw [Real.rpow_zero, mul_one] at ha
  refine ⟨(div_le_iff₀ hd).mpr (by linarith only [ha, hceil]), ?_, ?_, ?_⟩
  · have h := (mul_le_mul_of_nonneg_left hRmax (Nat.cast_nonneg C)).trans (hC.trans hceil)
    exact_mod_cast h
  · exact_mod_cast hpad W (hW r R hr hR)
  · intro width hwidth
    calc
      4096 * width ≤ 4096 * (3 * R * r * literal α k) := Nat.mul_le_mul_left _ hwidth
      _ = (12288 * r * literal α k) * R := by ring
      _ ≤ W := Nat.mul_le_mul_right R (hdata r)

end Cube.Physical

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.VerifierMachineNetwork
section

namespace OAI
namespace Computability
namespace VPVNP

namespace VerifierNetwork

open BinPackingGames.Foundations.Complexity.CookLevin

namespace Frame

variable {σ τ ρ : Type*} [Fintype σ] [Fintype τ] [Fintype ρ]

theorem circuitSize_le (f : Frame σ τ) (out : τ) : f.circuitSize out ≤ 4 * f.size :=
  CookCircuit.toTranscript_size_le _

end Frame
end VerifierNetwork

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.GeometryFrameEncoding
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryFrameEncoding

open VPVNP VerifierNetwork

variable {σ τ : Type*} {o w : ℕ}

variable [Fintype σ]

/-- Translating all outputs together costs at most four gates per source gate. -/
theorem size_le (f : Frame σ (Outputs o w)) (pins : σ → τ ⊕ Bool) :
    (compile f pins).size ≤ 4 * f.size := f.circuitSize_le _

end GeometryFrameEncoding

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchVerifierConjunction
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchVerifier

open VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin

variable {σ : Type*}

/-- Each check contributes its own expression size and at most one conjunction. -/
theorem every_size {k : ℕ} (f : Fin k → Expr σ) (D : ℕ) (h : ∀ i, (f i).size ≤ D) :
    (every f).size ≤ (D+1)*k + 1 := by
  induction k with
  | zero => simp [every, StatementCircuit.Expr.size]
  | succ k ih =>
    have h' := ih (fun i => f i.succ) (fun i => h i.succ)
    have h₀ := h 0
    simp only [every, StatementCircuit.Expr.size, Nat.mul_succ]
    omega

end ParseBatchVerifier

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalResidueRAMLoad
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP VPVNP.BurstRAM VPVNP.BooleanTranscript RoutingISA

variable {w u v k : ℕ}

/-- The exact advice length contains three words per gate and no table of
the verifier's values on different queries. -/
theorem adviceData_length (rs : List Row) : (adviceData (w := w) rs).length = 3*rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [adviceData, Nat.mul_succ] at ih ⊢; omega

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingWireMessages
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Routing

namespace WireLayout

variable {R r link : ℕ} (L : WireLayout R r link)

/-- Header bits occupy the unshifted prefix. -/
theorem position_header (b : Block R) (i : Fin L.header) :
    (L.position b (.inl i)).val = i.val := rfl

/-- Ordinal of a used leg with the lower team as its endpoint. -/
theorem position_low (b : Block R) (p : Hop L.three L.width b.val.1 b.val.2) :
    (L.position b (.inr (.inl p))).val = L.header + (legEquiv L.three L.width _ _ p).val := rfl

/-- Ordinal of a used leg with the higher team as its endpoint. -/
theorem position_high (b : Block R) (p : Hop L.three L.width b.val.2 b.val.1) :
    (L.position b (.inr (.inr (.inl p)))).val =
      L.header + (legLoad L.three L.width b.val.1 b.val.2 + (legEquiv L.three L.width _ _ p).val) := rfl

/-- Unused bits start immediately after both complete legs. -/
theorem position_padding (b : Block R) (i : Fin (L.slack b)) :
    (L.position b (.inr (.inr (.inr i)))).val =
      L.header + (legLoad L.three L.width b.val.1 b.val.2 +
        (legLoad L.three L.width b.val.2 b.val.1 + i.val)) := rfl

end WireLayout
end Routing

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallyBitsPack
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyBits

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA
open DiagonalResidueRAM (word word_val TraceOK)
open VPVNP.TapeWord (value value_lt)

variable {w : ℕ}

/-- The decoder has linear cost in the number of input bits and output words. -/
theorem ticks_le (count width : ℕ) : ticks count width ≤ 8*count*(width+1)+8 := by
  unfold ticks widthTicks
  split <;> nlinarith

end DiagonalTallyBits

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalResidueRAMPayload
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP VPVNP.BurstRAM VPVNP.BooleanTranscript RoutingISA

variable {w u v k : ℕ}

/-- Literal length is independent of query values and private guesses. -/
theorem payload_length (base start : ℕ) (c : Circuit (Fin u ⊕ Fin v) k) (src : Fin u → ℕ) :
    (payload w base start c src).length = 6+3*k+u := by
  simp [payload,headerWords,adviceData_length]; omega

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.GeometryOutput
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryOutput

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM
open DiagonalTallyBits (WordsAt BitsAt outputMemory)

variable {w : ℕ}

/-- The entire deterministic output pass has linear word-and-bit cost. -/
theorem ticks_le (count width : ℕ) : ticks count width ≤ 15*count*(width+1)+39 := by
  have := DiagonalTallyBits.ticks_le count width
  unfold ticks
  nlinarith

end GeometryOutput

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.GeometryAdvicePrepare
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryAdvicePrepare

open VPVNP VPVNP.BurstRAM VPVNP.BooleanTranscript RoutingISA DiagonalResidueRAM

variable {w u k : ℕ}

/-- Staging and evaluation cost linearly many ticks in the serialized bit count,
the query length, and the number of shared gates. -/
theorem stageTicks_le (u k count w : ℕ) :
    stageTicks u k count w ≤ 8*count*(w+1)+7*u+14*k+58 := by
  have h := DiagonalTallyBits.ticks_le count w
  unfold stageTicks prepareTicks
  omega

end GeometryAdvicePrepare

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISATickBudget
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

/-- With the rounded processor link, the total capacity of all incident block
scans is at most the exterior budget, even when the division has a remainder. -/
theorem BroadcastFrame.total_capacity_le (f : BroadcastFrame) (ξ : ℝ) (n : ℕ)
    (link : f.link = TeamScales.link ξ f.teams n) :
    f.teams*f.capacity ≤ TeamScales.exterior ξ f.processors n := by
  let bits := TeamScales.width n (1-ξ)
  change f.link = bits/f.teams at link
  change f.teams*(f.link*f.processors) ≤ f.processors*bits
  rw [link]
  calc
    _ = f.processors*(bits/f.teams*f.teams) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)

/-- True budget of the fixed native reference copy and comparison with every
incident physical header, uniformly in the processor count. -/
theorem BroadcastFrame.readTicks_le_exterior (f : BroadcastFrame) {w base : ℕ}
    (fit : f.Fits w base) (ξ : ℝ) (n : ℕ) (link : f.link = TeamScales.link ξ f.teams n) :
    f.readTicks ≤ 90*(TeamScales.exterior ξ f.processors n+f.teams+1) := by
  have total := f.total_capacity_le ξ n link
  have many : f.teams*f.header ≤ TeamScales.exterior ξ f.processors n :=
    (Nat.mul_le_mul_left _ fit.cap).trans total
  have one : f.header ≤ TeamScales.exterior ξ f.processors n :=
    (Nat.le_mul_of_pos_left _ (by have := fit.three; omega)).trans many
  have eq : f.readTicks = 53+42*f.header+6*f.teams+42*(f.teams*f.header) := by
    unfold readTicks
    change 49 + ((2+f.header*(41+1))+(2+f.teams*(6+f.header*(41+1)))) = _
    ring
  rw [eq]
  omega

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionLegCapacity
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open Finset Filter VPVNP.BurstRAM

private theorem index_injective {R a b c d : ℕ} (hb : b < R) (hd : d < R)
    (h : a*R+b = c*R+d) : a = c ∧ b = d := by
  have smaller {x y p q : ℕ} (hxy : x < y) (hp : p < R) : x*R+p < y*R+q := by
    have h := Nat.mul_le_mul_right R (Nat.succ_le_of_lt hxy)
    rw [Nat.succ_mul] at h
    omega
  have eq : a = c := by
    rcases lt_trichotomy a c with hlt | eq | hgt
    · exact False.elim ((smaller (q := d) hlt hb).ne h)
    · exact eq
    · exact False.elim ((smaller (q := b) hgt hd).ne h.symm)
  subst c
  exact ⟨rfl,by omega⟩

/-- A valid row-major pair key identifies precisely one unordered pair. -/
theorem TableLayout.pairKey_eq_iff (l : TableLayout) {a b c d : ℕ}
    (ha : a < l.teams) (hb : b < l.teams) (hc : c < l.teams) (hd : d < l.teams) :
    l.pairKey a b = l.pairKey c d ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · intro h
    obtain ⟨lo,hi⟩ := index_injective (max_lt ha hb) (max_lt hc hd) h
    change min a b = min c d at lo
    omega
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · rfl
    · simp only [TableLayout.pairKey, min_comm, max_comm]

private theorem demand_rows (l : TableLayout) (row : ℕ → TableRow)
    (labels : ∀ i < l.count, (row i).first < l.teams ∧ (row i).second < l.teams) (u v : Fin l.teams) :
    Routing.demand (l.widthMatrix row) u v = ∑ i ∈ range l.count,
      if (row i).first ≠ (row i).second ∧
        ((row i).first = u.val ∧ (row i).second = v.val ∨ (row i).first = v.val ∧ (row i).second = u.val)
      then (row i).width else 0 := by
  by_cases e : u = v
  · subst v
    rw [Routing.demand, ite_eq_left rfl]
    symm
    apply sum_eq_zero
    intro i _
    split
    next h => exact False.elim (h.1 ((h.2.elim id id).1.trans (h.2.elim id id).2.symm))
    next => rfl
  · have mono : Monotone (@Fin.val l.teams) := fun _ _ h => h
    simp only [Routing.demand, ite_eq_right e, TableLayout.widthMatrix, TableLayout.pairWidth,
      mono.map_min, mono.map_max]
    apply sum_congr rfl
    intro i hi
    obtain ⟨ha,hb⟩ := labels i (mem_range.mp hi)
    simp only [← show l.pairKey u.val v.val = min u.val v.val*l.teams+max u.val v.val from rfl,
      l.pairKey_eq_iff ha hb u.isLt v.isLt]

private theorem row_width_sum {R : ℕ} (r : TableRow) (u : Fin R) (ha : r.first < R) (hb : r.second < R) :
    (∑ v : Fin R, if r.first ≠ r.second ∧
      (r.first = u.val ∧ r.second = v.val ∨ r.first = v.val ∧ r.second = u.val)
      then r.width else 0) = r.exteriorWidth u := by
  by_cases eq : r.first = r.second
  · simp [eq, TableRow.exteriorWidth]
  simp only [TableRow.exteriorWidth, ne_eq, eq, not_false_eq_true, true_and]
  by_cases a : r.first = u.val
  · have b : r.second ≠ u.val := fun h => eq (a.trans h.symm)
    let t : Fin R := ⟨r.second,hb⟩
    have partner (v : Fin R) : r.second = v.val ↔ v = t :=
      ⟨fun e => Fin.ext e.symm,fun e => (congrArg Fin.val e).symm⟩
    simp [a, b, partner]
  · by_cases b : r.second = u.val
    · let t : Fin R := ⟨r.first,ha⟩
      have partner (v : Fin R) : r.first = v.val ↔ v = t :=
        ⟨fun e => Fin.ext e.symm,fun e => (congrArg Fin.val e).symm⟩
      simp [a, b, partner]
    · simp [a, b]

/-- Summing the table-driven demand over all partners counts every incident
nonlocal descriptor once, with its entire width, and counts local rows zero times. -/
theorem TableLayout.demand_sum_eq (l : TableLayout) (row : ℕ → TableRow)
    (labels : ∀ i < l.count, (row i).first < l.teams ∧ (row i).second < l.teams) (u : Fin l.teams) :
    ∑ v, Routing.demand (l.widthMatrix row) u v = ∑ i ∈ range l.count, (row i).exteriorWidth u := by
  simp_rw [demand_rows l row labels]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  exact row_width_sum _ _ (labels i (mem_range.mp hi)).1 (labels i (mem_range.mp hi)).2

/-- At the manuscript's rounded link scale, the actual per-team widths of the
descriptor table guarantee room for the common prefix and both directions of
every physical block. The threshold precedes the team count and table. -/
theorem eventually_table_leg_capacity {α ξ : ℝ} (hξ : 0 ≤ ξ) (gap : ξ+2*α < 1/25) :
    ∀ᶠ n : ℕ in atTop, ∀ (l : TableLayout) (row : ℕ → TableRow),
      (∀ i < l.count, (row i).first < l.teams ∧ (row i).second < l.teams) → ∀
      (hR : 2 < l.teams) (f : BroadcastFrame), 1 ≤ f.processors →
      (l.teams : ℝ) ≤ (n : ℝ) ^ (2*α) → (f.header : ℝ) ≤ f.processors * (n : ℝ) ^ (24/25 : ℝ) →
      f.link = TeamScales.link ξ l.teams n →
      (∀ u : Fin l.teams, ∑ i ∈ range l.count, (row i).exteriorWidth u ≤
        TeamScales.exterior ξ f.processors n / 64) →
      ∀ u v, f.header + Routing.legLoad hR (l.widthMatrix row) u v +
        Routing.legLoad hR (l.widthMatrix row) v u ≤ f.capacity := by
  filter_upwards [Routing.eventually_fit_block hξ gap] with n h
  intro l row labels hR f procs teams header link budget u v
  have widthBudget (x : Fin l.teams) := (l.demand_sum_eq row labels x).le.trans (budget x)
  simpa only [BroadcastFrame.capacity, link, Nat.mul_comm f.processors] using
    h f.processors l.teams f.header hR procs teams header (l.widthMatrix row) widthBudget u v

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionHeaderFields
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.JointHeader

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM

variable {R d b w : ℕ}

/-- The canonical claim bank has exactly one field per team and coordinate. -/
theorem field_count (claims : Fin R → Fin d → ℕ) (b : ℕ) :
    (DiagonalTallyRAM.broadcast b claims).length = R*d := by simp [DiagonalTallyRAM.broadcast]

/-- Every canonical subtotal word has the public field width, including zero-width words. -/
theorem field_width (claims : Fin R → Fin d → ℕ) (b : ℕ) :
    ∀ xs ∈ DiagonalTallyRAM.broadcast b claims, xs.length = b := by
  intro xs h
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
  exact length_wordBits _

/-- Number of literal subtotal bits broadcast in row-major order. -/
theorem flat_length (claims : Fin R → Fin d → ℕ) (b : ℕ) :
    (DiagonalTallyRAM.broadcast b claims).flatten.length = R*d*b := by
  rw [List.length_flatten, List.map_eq_replicate_iff.mpr (field_width claims b),
    List.sum_replicate_nat, field_count]

/-- One mode bit, the auxiliary bit string, and the full common subtotal bank. -/
theorem evaluation_length (aux : List Bool) (b : ℕ) (claims : Fin R → Fin d → ℕ) :
    (evaluation aux b claims).length = 1+aux.length+R*d*b := by
  simp only [evaluation,spelling,List.length_cons,List.length_append,flat_length]; omega

end TeamContraction.JointHeader

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankBoxOrdinal
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankBoxOrdinal

open PackedHistogram ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open scoped BigOperators

variable {s k w : ℕ} {α : Type*}

/-- The stable table is the concatenation of the sites owned by this cell. -/
theorem table_eq_filtered (owner : Fin s → ℕ) (boxes : Fin s → List α) (cell : ℕ) :
    table owner boxes cell = ((List.finRange s).filter fun i => owner i = cell).flatMap boxes := by
  unfold table entries
  rw [List.ofFn_eq_map]
  generalize List.finRange s = xs
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    by_cases he : owner i = cell <;> simp [he,ih]

/-- The directory's public count includes all local list entries, even unused ones. -/
theorem table_length (owner : Fin s → ℕ) (boxes : Fin s → List α) (cell : ℕ) :
    (table owner boxes cell).length = ∑ i, if owner i = cell then (boxes i).length else 0 := by
  simp only [table,entries,List.length_flatten,List.map_ofFn,List.sum_ofFn,Function.comp_def]
  apply Finset.sum_congr rfl
  intro i _
  split <;> rfl

end Packing.BankBoxOrdinal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryGuardedFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP.VerifierNetwork ParseBatchVerifier
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {σ S V : Type*} [Fintype σ] [Fintype S] [Fintype V] {active reserve : ℕ}

/-- Only the padding checks and one final conjunction are added to the shared frame. -/
theorem paddedFrame_size (f : Frame (σ ⊕ S) (V ⊕ Unit)) (order : S ≃ Fin active) (fit : active ≤ reserve) :
    (paddedFrame f order fit).size ≤ f.size + 3*(reserve-active)+3 := by
  have hv := every_size (fun j : Fin (reserve-active) =>
    (StatementCircuit.Expr.not (.input (.inl (.inr (padPos fit j)))) : Expr ((σ ⊕ Fin reserve) ⊕ (V ⊕ Unit)))) 2 (fun _ => le_rfl)
  have check : (padCheck (σ := σ) (V := V) fit).size ≤ 3*(reserve-active)+3 := by
    simp only [padCheck,StatementCircuit.Expr.size]; omega
  have h := Frame.step_size_le (Frame.initial (id : ((σ ⊕ Fin reserve) ⊕ (V ⊕ Unit)) → _))
    (fun _ : Unit => padCheck fit) _ (fun _ => check)
  simp only [Frame.initial_size,zero_add,Fintype.card_unit,one_mul] at h
  simpa only [paddedFrame,padPost,Frame.subst_size,Frame.withInput_size,Frame.select_size,Frame.initial_size,
    Nat.zero_add,Nat.add_assoc] using Nat.add_le_add_left h f.size

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryGeometryTable
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP.VerifierNetwork GeometryFrameEncoding Crossing

variable {σ S V : Type*} [Fintype σ] [Fintype S] [Fintype V] {active reserve o b : ℕ}

/-- The final compiled geometry advice uses the history and emitter gates exactly once, plus
three gates per padding bit and a constant guard cost. -/
theorem exportRows_size (history : Frame (σ ⊕ S) (V ⊕ Unit)) (order : S ≃ Fin active) (fit : active ≤ reserve)
    (emit : Frame ((σ ⊕ Fin reserve) ⊕ V) (Fin o × Fin b)) (x : σ → Bool) :
    (GeometryFrameEncoding.compile (exportRows history order fit emit) (profilePins x)).size ≤
      4*(history.size+emit.size+3*(reserve-active)+3) := by
  apply (GeometryFrameEncoding.size_le ..).trans
  have h := paddedFrame_size history order fit
  simp only [exportRows,Frame.subst_size,parallelFrame_size,Frame.initial_size,Frame.withInput_size]
  omega

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeRouteIncidentLoad
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.RouteRecords

open Physical RoutingISA Finset Filter VPVNP.BurstRAM

variable {l : GroupWeights.Layout} {teams : TeamNative.Layout} {orig assigned : ℕ → ℕ}
variable {a blocks b K h : ℕ} {decl : LengthDeclaration a l.groups}
variable {A : Type*} [Fintype A] {label : Fin l.cells → Label (a+1) l.groups} {recv : A → Fin l.cells} {width : A → ℕ}

/-- The paper's literal scale absorbs all three outgoing source fields of a team.
Together with the checked receiving/shared load this gives the actual two-hop
capacity on every unordered team block, uniformly after a single threshold. -/
theorem eventually_leg_capacity_of_incidence {α ξ : ℝ} (hξ : 0 ≤ ξ) (literalGap : ξ < α/3) (gap : ξ+2*α < 1/25) :
    ∀ᶠ n : ℕ in atTop, FitsLinksAt α ξ n := by
  filter_upwards [TeamScales.eventually_literals_le literalGap 768,eventually_table_leg_capacity hξ gap] with n source leg
  intro tab row labels hR f hp ht hh hl bounds
  apply leg tab row labels hR f hp ht hh hl
  intro u
  have bound := bounds u
  have sent := source f.processors
  rw [Nat.mul_assoc] at sent
  omega

end Cube.RouteRecords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchStretchScale
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchVerifier

open Filter Diagonal

/-- Every sufficiently large stretched-exponential batch meets the polynomial
replication requirement in Lemma 2.3, even at the full candidate gate size. -/
theorem eventually_replication {σ ρ : ℝ} (hσ : 0 < σ) (hσρ : σ < ρ) :
    ∀ᶠ n : ℕ in atTop, (n + stretch σ n + 2)^24 ≤ stretch ρ n := by
  filter_upwards [advice_polynomial_lt_batch hσ hσρ (3^24) 24, eventually_ge_atTop 1] with n h hn
  have hnM : n + stretch σ n ≤ adviceScale σ ρ n := by unfold adviceScale; omega
  have hM : 1 ≤ adviceScale σ ρ n := by omega
  calc
    _ ≤ (3 * adviceScale σ ρ n)^24 := Nat.pow_le_pow_left (by omega) 24
    _ ≤ _ := by rw [mul_pow]; exact h.le

/-- The exact degree-three query network fits the initial `r*n^(1+Δ)` volume
budget at the chosen stretched-exponential batch size. -/
theorem eventually_parse_volume {ρ Δ : ℝ} (hρ : 0 < ρ) (hΔ : 3*ρ < Δ) :
    ∀ᶠ n : ℕ in atTop, let r := stretch ρ n
      (180000000 * (n*r) * (Nat.clog 2 (2*n*r)+3)^3 : ℕ) ≤
        (r : ℝ)*(n : ℝ)^(1+Δ) := by
  have hlog := ((isLittleO_log_rpow_atTop hρ).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).def (Real.log_pos (by norm_num : 1 < (2 : ℝ)))
  filter_upwards [hlog, TeamScales.eventually_rpow_gap hΔ (180000000*343), eventually_ge_atTop 1]
    with n hlog hgap hn
  let r := stretch ρ n
  let x := (n : ℝ)^ρ
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hnp : 0 < (n : ℝ) := zero_lt_one.trans_le hn'
  have hx : 1 ≤ x := Real.one_le_rpow hn' hρ.le
  have hnr : 1 ≤ r := Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ x from by simpa only [Nat.cast_one] using Real.one_le_rpow (by norm_num : 1 ≤ (2 : ℝ)) (zero_le_one.trans hx))
  have hr' : 1 ≤ (r : ℝ) := by exact_mod_cast hnr
  have hrp := zero_lt_one.trans_le hr'
  have hl : Real.logb 2 n ≤ x := by
    apply (div_le_iff₀ (Real.log_pos (by norm_num : 1 < (2 : ℝ)))).mpr
    simpa only [x, Function.comp_apply, Real.norm_of_nonneg (Real.log_nonneg hn'),
      Real.norm_of_nonneg (Real.rpow_nonneg hnp.le ρ), mul_comm] using hlog
  have hrl : Real.logb 2 r ≤ x := (Real.logb_le_iff_le_rpow (by norm_num) hrp).mpr (Nat.floor_le (by positivity))
  have hN : 1 ≤ 2 * (n : ℝ) * r := by nlinarith
  have hlr := Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num : 1 < (2 : ℝ)) hN)
  have hcast : (2*(n : ℝ)*r) = ((2*n*r : ℕ) : ℝ) := by push_cast; rfl
  have hceil := Real.natCeil_logb_natCast 2 (2*n*r)
  simp only [Nat.cast_ofNat] at hceil
  rw [hcast, hceil, ← hcast, Real.logb_mul (by positivity) hrp.ne',
    Real.logb_mul (by norm_num) hnp.ne', Real.logb_self_eq_one (by norm_num)] at hlr
  have hb : (Nat.clog 2 (2*n*r) : ℝ)+3 ≤ 7*x := by linarith
  have hcube := pow_le_pow_left₀ (by positivity) hb 3
  have hx3 : x^3 = (n : ℝ)^(3*ρ) := by
    rw [← Real.rpow_mul_natCast hnp.le]; congr 1; ring
  have hbudget : 180000000 * ((Nat.clog 2 (2*n*r) : ℝ)+3)^3 ≤ (n : ℝ)^Δ := calc
    _ ≤ 180000000 * (7*x)^3 := mul_le_mul_of_nonneg_left hcube (by norm_num)
    _ = (180000000*343) * (n : ℝ)^(3*ρ) := by rw [← hx3]; ring
    _ ≤ _ := hgap
  change ((180000000*(n*r)*(Nat.clog 2 (2*n*r)+3)^3 : ℕ) : ℝ) ≤ _
  push_cast
  rw [Real.rpow_add hnp, Real.rpow_one]
  calc
    _ = ((r : ℝ)*n) * (180000000 * ((Nat.clog 2 (2*n*r) : ℝ)+3)^3) := by ring
    _ ≤ ((r : ℝ)*n) * (n : ℝ)^Δ := mul_le_mul_of_nonneg_left hbudget (by positivity)
    _ = _ := by ring

end ParseBatchVerifier

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeRouteExteriorBootstrap
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.JointHeader

open Diagonal.Layout Routing

variable {R r link : ℕ}

/-- Encoding an empty payload in any later computed layout recovers exactly the initial physical bits. -/
theorem exterior_zero (L : WireLayout (R+1) r link) (bits : List Bool) (len : bits.length=L.header) :
    exterior L bits len (fun _ _ _ => false) = bootstrap bits := by
  funext ⟨block,addr⟩
  obtain ⟨slot,rfl⟩ := (L.coordinates block).surjective addr
  change L.regionValues _ block ((L.coordinates block).symm (L.coordinates block slot)) =
    bits[(finProdFinEquiv (L.coordinates block slot)).val]?.getD false
  rw [Equiv.symm_apply_apply]
  have ordinal : finProdFinEquiv (L.coordinates block slot) = L.position block slot :=
    finProdFinEquiv.apply_symm_apply _
  simp only [ordinal]
  rcases slot with j | p | p | j
  · simp only [L.position_header]
    rw [List.getElem?_eq_getElem (by have := j.isLt; omega)]
    rfl
  · simp only [L.position_low]
    rw [List.getElem?_eq_none (by omega)]
    rfl
  · simp only [L.position_high]
    rw [List.getElem?_eq_none (by omega)]
    rfl
  · simp only [L.position_padding]
    rw [List.getElem?_eq_none (by omega)]
    rfl

end TeamContraction.JointHeader

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.GeometryAdviceCharge
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryAdviceRate

open VPVNP VPVNP.BurstRAM GeometryFrameEncoding GeometryAdvice
open TeamScales TeamContraction

/-- The live interpreter's cost, including serialization, is linear in the
number of wires times the machine word width. The upper bound permits the
four-gate AND/NOT expansion of each geometry frame gate. -/
theorem charge_le {g k u o b W : ℕ} (hk : k ≤ 4*g) (hb : 1 ≤ b) :
    ticks k u o b W + packetWords k u o b*W ≤ 3072*(g+u+o*b+1)*(W+1) := by
  let words := packetWords k u o b
  have hs := GeometryAdvicePrepare.stageTicks_le u k words W
  have ho := GeometryOutput.ticks_le o b
  have hinit : beginStripe.slots ≤ 100 := by decide
  have hbit : copyStripeBit.slots+1 = 10 := by decide
  have hrow : o ≤ o*b := Nat.le_mul_of_pos_right _ hb
  have hwords : words ≤ 12*(g+u+o*b+1) := by unfold words packetWords; omega
  have charge : ticks k u o b W + words*W ≤ 256*words*(W+1) := by
    unfold ticks
    change beginStripe.slots + words*W*(copyStripeBit.slots+1)+1 +
      GeometryAdvicePrepare.stageTicks u k words W + GeometryOutput.ticks o b + words*W ≤ _
    rw [hbit]
    have hu : u ≤ words := by unfold words packetWords; omega
    have hk' : k ≤ words := by unfold words packetWords; omega
    have hob : o*b ≤ words := by unfold words packetWords; omega
    have seven : 7 ≤ words := by unfold words packetWords; omega
    nlinarith
  calc
    _ ≤ 256*words*(W+1) := charge
    _ ≤ 256*(12*(g+u+o*b+1))*(W+1) := by gcongr
    _ = _ := by ring

/-- Both compact indices used in the site prefix fit the rounded physical address width. -/
theorem indexWidths {r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) :
    1 ≤ logWidth r n ∧ Nat.clog 2 (n+1) ≤ logWidth r n ∧ Nat.clog 2 r ≤ logWidth r n := by
  have he : logWidth r n = Nat.clog 2 (2*n*r) := by
    unfold logWidth
    rw [← Real.natCeil_logb_natCast]
    norm_cast
  rw [he]
  have hn' := Nat.le_mul_of_pos_right (2*n) hr
  have hr' := Nat.le_mul_of_pos_left r (by omega : 0 < 2*n)
  exact ⟨Nat.clog_pos (by decide) (by omega),
    Nat.clog_mono_right _ (by omega), Nat.clog_mono_right _ hr'⟩

/-- The actual program prefix, two input cuts, three startup fields, site metadata
and the separate residue-advice bit all lie in this initial interval. -/
theorem prefix_le (p : UniversalMachine.Program) (args regs W : ℕ) {r n : ℕ}
    (hr : 1 ≤ r) (hn : 1 ≤ n) :
    entryLiteral p (W+1) n (ProcessorSlots.prefixCapacity r args regs W n+1) ≤
      (UniversalMachine.programPrefix p).length + (args+regs+12)*W + 12*logWidth r n+16 := by
  obtain ⟨_,h₁,h₂⟩ := indexWidths hr hn
  unfold entryLiteral cutWidth setupWidth ProcessorSlots.prefixCapacity TeamContraction.Wires.frameWidth
  nlinarith

end GeometryAdviceRate

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.GeometryAdviceRate
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryAdviceRate

open Filter TeamScales VPVNP TeamContraction

/-- Every serialized bit has a processor and an offset in its stripe. -/
theorem stripe_capacity (bits : ℕ) {r : ℕ} (hr : 1 ≤ r) : bits ≤ r*stripeWidth bits r :=
  (ceilDiv_le_iff_le_mul hr).mp (le_max_right ..)

private theorem charge_bound {g k u o b W r n D E : ℕ} {A B σ : ℝ} (hσ : 0 ≤ σ)
    (hr : 1 ≤ r) (hn : 1 ≤ n) (hb : 1 ≤ b) (hk : k ≤ 4*g)
    (hsize : ((g+u+o*b : ℕ) : ℝ) ≤ A*r*(n:ℝ)^σ*(logWidth r n : ℝ)^D)
    (hword : (W : ℝ) ≤ B*(logWidth r n : ℝ)^E) :
    ((ticks k u o b W + packetWords k u o b*W : ℕ) : ℝ) ≤
      r * (3072*(A+1)*(B+1)*(n:ℝ)^σ*(logWidth r n : ℝ)^(D+E)) := by
  let L : ℝ := logWidth r n
  let H := (r : ℝ)*(n:ℝ)^σ*L^D
  have hL : 1 ≤ L := by dsimp only [L]; exact_mod_cast (indexWidths hr hn).1
  have hN : 1 ≤ (n:ℝ)^σ := Real.one_le_rpow (by exact_mod_cast hn) hσ
  have hH : 1 ≤ H := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hr) hN) (one_le_pow₀ hL)
  have hS : ((g+u+o*b+1 : ℕ) : ℝ) ≤ (A+1)*H := by
    have hs : ((g+u+o*b : ℕ) : ℝ) ≤ A*H := by simpa [H,L,mul_assoc] using hsize
    rw [Nat.cast_add_one,add_mul,one_mul]
    linarith
  have hW : ((W+1 : ℕ) : ℝ) ≤ (B+1)*L^E := by
    rw [Nat.cast_add_one,add_mul,one_mul]
    exact add_le_add hword (one_le_pow₀ hL)
  have h := charge_le (W := W) (u := u) (o := o) hk hb
  calc
    _ ≤ (3072:ℝ)*((g+u+o*b+1:ℕ):ℝ)*((W+1:ℕ):ℝ) := by exact_mod_cast h
    _ ≤ (3072:ℝ)*((A+1)*H)*((B+1)*L^E) := by
      have nonneg := (Nat.cast_nonneg (g+u+o*b+1)).trans hS
      gcongr
    _ = _ := by simp only [H,L,pow_add]; ring

end GeometryAdviceRate

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionReferencePacket
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins

variable {w d : ℕ}

private theorem packetPrefix_length (p : ReferencePacket w d) :
    ((p.entry ++ List.ofFn p.extension).flatMap wordBits).length = p.offset := by
  rw [OAI.Computability.BorderVNP.TeamTapeHandoff.wordData_length, List.length_append, List.length_ofFn, ReferencePacket.offset, Nat.mul_comm]

/-- The reference field occupies exactly the last `d` bits. -/
theorem ReferencePacket.bits_length (p : ReferencePacket w d) : p.bits.length = p.offset+d := by
  rw [ReferencePacket.bits,List.length_append,packetPrefix_length,List.length_ofFn]

variable {pc reg k routines m g R r a : ℕ} {Q Γ : Type} [Fintype Q]
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ m g)
variable (S : SiteData R r reg k w a)

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeRouteHeaderCapacity
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.RouteRecords

open Physical TeamScales TeamContraction TeamContraction.JointHeader TeamContraction.ProcessorSlots Filter

private theorem unordered_le_square (d : ℕ) : Fintype.card (Sym2 (Fin d)) ≤ d^2 := by
  simpa only [Fintype.card_prod,Fintype.card_fin,pow_two] using
    Fintype.card_le_of_surjective (Sym2.mk (α := Fin d)).uncurry Sym2.mk_surjective

/-- Count the actual binary positions of the compact declaration using the
word width admitted by its native decoder. -/
theorem declaration_length_le_word (a d cap w : ℕ) (fit : cap < 2^w) :
    DeclarationBits.length a d cap ≤ Nat.clog 2 (a+1) + d^2*(a+1)*w := by
  have digit := Nat.clog_le_of_le_pow (show cap+1 ≤ 2^w from fit)
  exact Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul_right _ (unordered_le_square d)) digit) _

/-- All term-dependent bit values have the same declared physical width. -/
theorem emittedHeader_length {a d cap teams dim reserve : ℕ} (profile : Fin reserve → Bool)
    (raw : Broadcast a d cap) (tally : ℕ) (claims : Fin teams → Fin dim → ℕ) (extra : ℕ) :
    (emittedHeader profile raw tally claims extra).length =
      reserve + DeclarationBits.length a d cap + (1+teams*dim*tally+extra) := by
  simp only [emittedHeader,JointHeader.padded,List.length_append,List.length_replicate,evaluation_length,List.length_ofFn,DeclarationBits.spelling_length]
  omega

/-- The actual reference packet's bit allocation and subtotal-prefix estimate
also bound the machine word width, because the packet carries all extended
frame words. -/
theorem header_room_of_packet {w pin teams dim tally r rest : ℕ} (packet : ReferencePacket w pin)
    (room : packet.bits.length+rest+1+teams*(dim*tally) ≤ r) :
    w ≤ r ∧ 1+teams*dim*tally ≤ r := by
  have hw : w ≤ packet.bits.length := by
    rw [ReferencePacket.bits_length,ReferencePacket.offset]
    exact (Nat.le_mul_of_pos_right w (by omega)).trans (Nat.le_add_right _ _)
  rw [← Nat.mul_assoc] at room
  omega

/-- A single threshold accommodates every admitted profile, cube declaration
and subtotal choice. The alphabet is the one the native label scan uses. -/
theorem eventually_emitted_headers (a : ℕ) {α : ℝ} (pos : 0 < α) (small : 8*α ≤ 19/20) :
    ∀ᶠ n : ℕ in atTop, HeaderFitsAt α a n := by
  let C := Nat.clog 2 (a+1)+(a+1)+2
  filter_upwards [eventually_labelCount_power pos 1 2,
    TeamScales.eventually_rpow_gap (by norm_num : (19/20:ℝ) < 24/25) C,eventually_ge_atTop 1]
    with n labels gap hn
  intro r reserve teams dim tally extra w cap hr profileFit capFit word subtotal profile raw claims
  let M := (n:ℝ)^(19/20:ℝ)
  have nn : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have rr : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have Mone : 1 ≤ M := Real.one_le_rpow nn (by norm_num)
  have room : 1 ≤ (r:ℝ)*M := one_le_mul_of_one_le_of_one_le rr Mone
  have sq : ((alphabet α n:ℕ):ℝ)^2 ≤ M := by
    have h : ((alphabet α n:ℕ):ℝ)^2 ≤ (n:ℝ)^(8*α) := by
      simpa only [labelCount,pow_one,Nat.cast_one,Nat.cast_ofNat,mul_one,show 4*α*2=8*α by ring] using labels
    exact h.trans (Real.rpow_le_rpow_of_exponent_le nn small)
  have declared := declaration_length_le_word a (alphabet α n) cap w capFit
  have decl : (DeclarationBits.length a (alphabet α n) cap:ℝ) ≤
      (Nat.clog 2 (a+1):ℝ) + ((alphabet α n:ℕ):ℝ)^2*((a+1:ℕ):ℝ)*(w:ℝ) := by exact_mod_cast declared
  have cut : (DeclarationBits.length a (alphabet α n) cap:ℝ) ≤
      ((Nat.clog 2 (a+1):ℝ)+((a+1:ℕ):ℝ))*((r:ℝ)*M) := by
    have ww : (w:ℝ) ≤ r := by exact_mod_cast word
    calc
      _ ≤ _ := decl
      _ ≤ (Nat.clog 2 (a+1):ℝ)*((r:ℝ)*M) + M*((a+1:ℕ):ℝ)*r := by
        gcongr
        exact le_mul_of_one_le_right (by positivity) room
      _ = _ := by ring
  have tail : ((1+teams*dim*tally:ℕ):ℝ) ≤ (r:ℝ)*M :=
    (show ((1+teams*dim*tally:ℕ):ℝ) ≤ (r:ℝ) by exact_mod_cast subtotal).trans
      (le_mul_of_one_le_right (by positivity) Mone)
  rw [emittedHeader_length]
  push_cast only [Nat.cast_add] at profileFit cut tail ⊢
  have sum : (reserve:ℝ) + (DeclarationBits.length a (alphabet α n) cap:ℝ) +
      ((1:ℝ)+(teams*dim*tally:ℕ)+extra) ≤ (C:ℝ)*(r*M) := by
    dsimp only [C]; push_cast
    dsimp only [M] at *
    push_cast at *
    nlinarith only [profileFit,cut,tail]
  calc
    _ ≤ (C:ℝ)*(r*M) := by simpa only [Nat.cast_one,Nat.cast_mul] using sum
    _ = (r:ℝ)*(C*M) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left gap (by positivity)

end Cube.RouteRecords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.GeometryAdviceAllocation
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryAdvice.Allocation

open VPVNP VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM
open GeometryFrameEncoding
variable {w u o b : ℕ}

/-- The entire reservation is polynomial in the circuit's input/output and gate counts
and the machine word width. This bound includes even zero-width output words. -/
theorem stop_le (fresh u k o b w : ℕ) :
    stop fresh u k o b w ≤ fresh + (8+4*k+2*u+o*(b+1))*(w+2) := by
  unfold stop packed dense dest temp GeometryOutput.packetCount
  nlinarith only [Nat.zero_le k,Nat.zero_le u,Nat.zero_le o,Nat.zero_le b,Nat.zero_le w,
    Nat.zero_le (k*w),Nat.zero_le (u*w),Nat.zero_le (o*w)]

end GeometryAdvice.Allocation

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.GeometryTableReservation
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryFrameEncoding.Table

open VPVNP BooleanTranscript VPVNP.BurstRAM DiagonalResidueRAM
open VPVNP.Ref (read_reindex)

variable {σ : Type*} {o b n : ℕ}

/-- The reserved count equals the exact numerical ceiling whenever the
proved compilation bound fits that ceiling. -/
theorem reserve_size (t : Table σ o b) (ceiling : ℕ) (fit : t.size≤ceiling) :
    (t.reserve ceiling).size=ceiling := by change t.size+(ceiling-t.size)=_; omega

end GeometryFrameEncoding.Table

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalScheduledSizes
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales TeamContraction
open scoped Classical

/-- On every positive length, the public schedule has exactly the stated
number of teams, including the floor in the initial copy multiplicity. -/
theorem physicalSchedule_teams {σ ρ α τ : ℝ} (hσ : 0 < σ) (hσρ : σ < ρ)
    (K : ℕ) (hK : 1 ≤ K) (hτ : 0 ≤ τ) (hg : τ * Real.logb 2 K ≤ α)
    (ha : 0 ≤ α) (hα : 2*α ≤ 1) (reg wordDegree tallyDegree multDegree : ℕ)
    {n : ℕ} (hn : 1 ≤ n) :
    (physicalSchedule hσ hσρ K hK hτ hg hα reg wordDegree tallyDegree multDegree).teamsPred n + 1 =
      teams α τ K n := by
  apply Nat.sub_add_cancel
  apply Nat.one_le_iff_ne_zero.mpr
  unfold teams
  have hw : 1 ≤ width n α := by
    apply Nat.le_floor
    simpa using Real.one_le_rpow (by exact_mod_cast hn : (1:ℝ) ≤ n) ha
  exact Nat.mul_ne_zero (by omega) (pow_ne_zero _ (by omega))

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionJointPacket
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins

/-- The certificate charge counts six header words, three words per shared gate, one
word per public query address, 81 extension words, and one bit per reference position. -/
theorem ReferencePacket.certificate_charge {q v gates w d : ℕ} (base start : ℕ)
    (c : BooleanTranscript.Circuit (Fin q ⊕ Fin v) gates) (src : Fin q → ℕ)
    (extension : Fin 81 → Word w) (star : Fin d → Bool) :
    (ReferencePacket.ofCircuit base start c src extension star).bits.length =
      w*(6+3*gates+q+81)+d := by
  rw [ReferencePacket.bits_length, ReferencePacket.offset]
  change w*((DiagonalResidueRAM.payload w base start c src).length+81)+d = _
  rw [DiagonalResidueRAM.payload_length]

/-- Both the literal bits and the real boot/gather/install ticks have one common
explicit charge, linear in gate count, query arity and pin width at a fixed RAM width. -/
theorem ReferencePacket.joint_charge_le {q v gates w d : ℕ} (base start : ℕ)
    (c : BooleanTranscript.Circuit (Fin q ⊕ Fin v) gates) (src : Fin q → ℕ)
    (extension : Fin 81 → Word w) (star : Fin d → Bool) :
    let bits := (ReferencePacket.ofCircuit base start c src extension star).bits.length
    jointBudget bits w + bits ≤ 4096*(w+1)*(gates+q+d+1) := by
  intro bits
  have count : bits = w*(6+3*gates+q+81)+d := ReferencePacket.certificate_charge ..
  have setup : literalAdviceSetup.slots ≤ 100 := by decide
  have copy : literalAdviceBit.slots+1 ≤ 16 := by decide
  have frame : ExtendedFrame.setup.slots ≤ 64 := by decide
  have ht := Nat.mul_le_mul_left bits copy
  unfold jointBudget
  rw [count] at ht ⊢
  nlinarith

variable {pc reg k routines m g R r w a d : ℕ} {Q Γ : Type} [Fintype Q]
variable (physical : VPVNP.UniversalMachine.Program)
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ m g)
variable (S : SiteData R r reg k w a)

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionJointRate
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM ResidueRates Diagonal Filter

/-- Bits and native ticks of the physical startup, native matrix reader, and common
subtotal fields are bounded by a polynomial in the staged-reader charge and team count. -/
theorem ReferencePacket.staged_budget {g v : ℕ} (teams : ℕ) (x : ReaderSizes)
    (base entry : ℕ) (c : BooleanTranscript.Circuit (Fin x.publicBits ⊕ Fin v) g)
    (src : Fin x.publicBits → ℕ) (extension : Fin 81 → Word x.word)
    (star : Fin ((x.h+2)*x.pin) → Bool) :
    let p := ReferencePacket.ofCircuit base entry c src extension star
    p.bits.length + jointBudget p.bits.length x.word + x.stagedCharge g + subtotalPrefix teams x ≤
      10000*(teams+1)*(x.stagedCharge g+1)^2 := by
  intro p
  let C := x.stagedCharge g
  have paid := ReferencePacket.joint_charge_le base entry c src extension star
  change jointBudget p.bits.length x.word + p.bits.length ≤
    4096*(x.word+1)*(g+x.publicBits+(x.h+2)*x.pin+1) at paid
  have hg : g+x.publicBits ≤ C := by dsimp [C,ReaderSizes.stagedCharge]; omega
  have hp : (x.h+2)*x.pin ≤ x.publicBits := by dsimp only [ReaderSizes.publicBits]; omega
  have hh : (x.h+x.labels)*x.tally ≤ x.publicBits := by dsimp only [ReaderSizes.publicBits]; omega
  have hw : x.word ≤ C := by
    have sq := Nat.le_self_pow (by decide : 2 ≠ 0) (x.publicBits+x.guessBits+g+x.word+1)
    dsimp [C,ReaderSizes.stagedCharge]
    omega
  have pm : 4096*(x.word+1)*(g+x.publicBits+(x.h+2)*x.pin+1) ≤ 8192*(C+1)^2 := by
    calc
      _ ≤ 4096*(C+1)*(2*(C+1)) := by gcongr; omega
      _ = _ := by ring
  have ct : teams*((x.h+x.labels)*x.tally) ≤ teams*C := Nat.mul_le_mul_left teams (by omega)
  change p.bits.length + jointBudget p.bits.length x.word + C + (1+teams*((x.h+x.labels)*x.tally)) ≤ _
  change _ ≤ 10000*(teams+1)*(C+1)^2
  calc
    _ ≤ 8192*(C+1)^2 + C+1+teams*C := by omega
    _ ≤ _ := by nlinarith [Nat.zero_le (teams*C*C)]

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionChosenPacket
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial ResidueBox ResiduePins ResidueEntryInput
open DiagonalResidueRAM ResidueRates VPVNP VPVNP.BurstRAM TeamContraction.ProcessorSlots Filter
open scoped Classical BigOperators

variable {K : Type*} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {G : PaidIdentity K D m}
variable {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
variable {R : CommonField G aux q k s ord} {chart : AdvisedBranch R}
variable [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E] {teams r multBits tally W pin : ℕ}

local notation "h" => pairedTableParameters (k+1) s
local notation "query" => Board.Physical h pin tally (G.Entry ⊕ ι)
local notation "guess" reader => Guess (Fin h) (ChosenReader.gridRank reader) (Nat.clog 2 R.p+1) (Nat.clog 2 R.p)

private theorem circuitBudget {g pubbits v : ℕ} (x : ReaderSizes) (hpub : pubbits = x.publicBits)
    (teams base entry : ℕ) (c : BooleanTranscript.Circuit (Fin pubbits ⊕ Fin v) g)
    (src : Fin pubbits → ℕ) (extension : Fin 81 → Word x.word) (star : Fin ((x.h+2)*x.pin) → Bool) :
    let p := ReferencePacket.ofCircuit base entry c src extension star
    p.bits.length+jointBudget p.bits.length x.word+x.stagedCharge g+subtotalPrefix teams x ≤
      10000*(teams+1)*(x.stagedCharge g+1)^2 := by
  subst pubbits
  exact ReferencePacket.staged_budget teams x base entry c src extension star

/-- The charge covers precisely the selected program, complete reference packet,
native startup, and the augmented common-prefix claim bits. -/
theorem ChosenReader.nativePacket_budget (reader : ChosenReader chart teams r multBits tally W pin)
    (base entry row col totals : ℕ) (extension : Fin 81 → Word W) :
    let p := reader.nativePacket base entry row col totals extension
    p.bits.length+jointBudget p.bits.length W+reader.charge+1+teams*((h+Fintype.card (G.Entry ⊕ ι))*tally) ≤
      10000*(teams+1)*(reader.charge+1)^2 := by
  let pow := R.p^reader.power
  let x : ReaderSizes := ⟨h,adviceGateBudget (2*(k+1)) k s,Fintype.card (G.Entry ⊕ ι),
    multBits,pin,tally,Module.finrank (ZMod R.p) chart.E,reader.gridRank,W,R.p,pow,
    chart.pinRadius teams r,(pow-1)*chart.degreeSum,reader.gridCard⟩
  have hpub : Fintype.card query = x.publicBits := by simp [Board.Physical,ReaderSizes.publicBits,x]
  have ht := circuitBudget x hpub teams base entry (typedCircuit query (guess reader) reader.circuit)
    (sourceAddress row col totals ∘ (Fintype.equivFin query).symm) extension
    ((boxPinCodec h reader.rankFits reader.boxFits).encode reader.star)
  intro p
  change p.bits.length+jointBudget p.bits.length W+reader.charge+
    (1+teams*((h+Fintype.card (G.Entry ⊕ ι))*tally)) ≤ 10000*(teams+1)*(reader.charge+1)^2 at ht
  omega

/-- The exact uniform quantifier order of the stretch schedule: for each fixed
polynomial chart bound and stage constants there is one threshold before the choice
of chart, field, selected reader, scalar operands, or extension values. -/
theorem StretchSchedule.eventually_nativePackets (S : StretchSchedule) (f : ℕ → ℕ)
    (hf : PolynomiallyBounded f) (A C factor : ℕ) :
    ∀ᶠ n : ℕ in atTop, let batch := stretch S.ρ n
      let T := f (adviceScale S.σ S.ρ n)
      ∀ {k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
        {R : CommonField G aux q k s ord} (chart : AdvisedBranch R) [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
        (reader : ChosenReader chart (S.teamsPred n+1) batch (S.multBits n) (S.tally n) (S.word n) (T+6)),
        reader.charge ≤ A*(T+1)^C → ∀ (base entry row col totals : ℕ) (extension : Fin 81 → Word (S.word n)),
        let packet := reader.nativePacket base entry row col totals extension
        factor*(packet.bits.length+jointBudget packet.bits.length (S.word n)+reader.charge+1+
          (S.teamsPred n+1)*((pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι))*(S.tally n))) < batch := by
  obtain ⟨a,b,teamsFit⟩ := S.resources
  let H (M : ℕ) := a*(M+1)^b
  let J (M : ℕ) := A*(f M+1)^C
  let cost (M : ℕ) := factor*(10000*(H M+1)*(J M+1)^2)
  have hh : PolynomiallyBounded H := (PolynomiallyBounded.const a).mul ((PolynomiallyBounded.id.add (.const 1)).pow b)
  have hj : PolynomiallyBounded J := (PolynomiallyBounded.const A).mul ((hf.add (.const 1)).pow C)
  have hcost : PolynomiallyBounded cost := (PolynomiallyBounded.const factor).mul
    (((PolynomiallyBounded.const 10000).mul (hh.add (.const 1))).mul ((hj.add (.const 1)).pow 2))
  obtain ⟨L,e,glob⟩ := hcost.exists_global_bound
  filter_upwards [teamsFit,advice_polynomial_lt_batch S.positive S.separated (L*2^e) e,eventually_ge_atTop 1] with n teamBound room hn
  intro batch T k s ord R chart _ _ reader charge base entry row col totals extension packet
  let M := adviceScale S.σ S.ρ n
  have hM : 1 ≤ M := by dsimp only [M,adviceScale]; omega
  have hTeam : S.teamsPred n+1 ≤ H M := by dsimp only [H,M]; omega
  have hCharge : reader.charge ≤ J M := charge
  have bound := reader.nativePacket_budget base entry row col totals extension
  calc
    _ ≤ factor*(10000*(S.teamsPred n+1+1)*(reader.charge+1)^2) := Nat.mul_le_mul_left _ bound
    _ ≤ cost M := by dsimp only [cost]; gcongr
    _ ≤ L*(M+1)^e := glob M
    _ ≤ L*(2*M)^e := by gcongr; omega
    _ = (L*2^e)*M^e := by rw [mul_pow,Nat.mul_assoc]
    _ < _ := room

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionStartupArena
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins

namespace StartupArena

variable (A : StartupArena)

/-- The complete one-team allocation, used to bound the machine's word width. -/
theorem next_eq : A.next = A.processors*(2*A.literal+(A.teams-1)*A.link)+112+
    A.copied+A.header+2*(A.processors*A.literal) := by
  unfold next hbase ibase broadcastBase dense frame stride count; omega

end StartupArena
end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionChosenArena
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial ResidueBox ResiduePins ResidueEntryInput DiagonalResidueRAM
open VPVNP BurstRAM RAMTape TeamContraction TeamContraction.ProcessorSlots
open RoutingISA RoutingISA.Pins
open scoped Classical

variable {K : Type*} [Field K] {dim labels : ℕ} {ι : Type} [Fintype ι]
variable {paid : PaidIdentity K dim labels} {aux : ι → K} {q k s : ℕ}
variable {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))} {R : CommonField paid aux q k s ord}
variable {chart : AdvisedBranch R} [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
variable {teams r multBits tally W pinWidth pc reg routines m g a link n e : ℕ} {Q Γ : Type} [Fintype Q]



variable (reader : ChosenReader chart (teams+1) r multBits tally W pinWidth)
variable (P : TeamOpcode.Program pc reg 32 routines) (lib : Fin routines → TeamSite.Macro Q Γ m g)
variable (S : SiteData teams r reg 32 W a) (fit : Fits P lib r W a teams link n e)

/-- Serializing a chosen reader at arbitrary addresses always has the same exact length. -/
theorem ChosenReader.packetAt_length (loc : ReaderPlacement W) :
    (reader.packetAt loc).bits.length = reader.packetBitCount := by
  unfold ChosenReader.packetAt ChosenReader.nativePacket ChosenReader.packetBitCount
  exact ReferencePacket.certificate_charge _ _ _ _ _ _

variable (valuation entry totals : Fin (teams+1) → ℕ) (extension : Fin (teams+1) → Fin 81 → Word W)
variable (L : Routing.WireLayout (teams+1) r link)







variable (D : Packing.Directory.Layout) (boot geom : GeometryAdvice.Stripe)
variable (bootBits geomBits : Fin (teams+1) → List Bool)
variable (strings : Fin D.entries → Fin D.description → Bool)




end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionStartupRate
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.StartupArena

open Filter TeamScales

/-- At the manuscript widths the entire startup uses less than one processor-length
per processor and leaves another full such region below the word modulus. This estimate
is uniform even at the minimum logarithmic word width, with no restriction on the
number of processors. The second, wide boot copy may use one local block per processor. -/
theorem eventually_fits {ξ α : ℝ} (hx : 0 < ξ) (hxa : ξ ≤ α) :
    ∀ᶠ n : ℕ in atTop, ∀ (r teams header copied w : ℕ),
      0 < r → 2 < teams → header ≤ r*TeamScales.link ξ teams n → copied ≤ r*block ξ n →
      logWidth r n ≤ w →
      let arena : StartupArena := ⟨teams,r,TeamScales.literal α n,TeamScales.link ξ teams n,header,copied⟩
      arena.next < r*n ∧ arena.next+r*n < 2^w := by
  have large := eventually_rpow_gap (by linarith : 1-ξ/3 < 1) 20
  filter_upwards [large,eventually_ge_atTop 226] with n room hn
  intro r teams header copied w hr three hc cp wide arena
  have input := input_fields_le (by omega : 1 ≤ n) hx.le hxa teams
  let H := block ξ n
  have small : 20*H ≤ n := by
    have floor : (H : ℝ) ≤ (n : ℝ)^(1-ξ/3) := Nat.floor_le (Real.rpow_nonneg (by positivity) _)
    rw [Real.rpow_one] at room
    exact_mod_cast (show 20*(H:ℝ) ≤ (n:ℝ) by linarith)
  have nativeInput : r*(2*TeamScales.literal α n+(teams-1)*TeamScales.link ξ teams n) ≤ r*(3*H) := Nat.mul_le_mul_left _ input
  have pins : 2*(r*TeamScales.literal α n) ≤ r*(3*H) := by
    rw [←Nat.mul_left_comm]
    apply Nat.mul_le_mul_left
    omega
  have maxLink : TeamScales.link ξ teams n ≤ 3*H := (Nat.le_mul_of_pos_left _ (by omega : 0<teams-1)).trans (by omega)
  have hdr := hc.trans (Nat.mul_le_mul_left r maxLink)
  have blockRoom : 10*H+112 < n := by omega
  have per : r*(10*H+112) < r*n := Nat.mul_lt_mul_of_pos_left blockRoom hr
  have constant : 112 ≤ r*112 := Nat.le_mul_of_pos_left _ hr
  have start : arena.next < r*n := by
    rw [StartupArena.next_eq]
    change r*(2*TeamScales.literal α n+(teams-1)*TeamScales.link ξ teams n)+112+copied+header+2*(r*TeamScales.literal α n) < r*n
    change copied ≤ r*H at cp
    calc
      _ ≤ r*(3*H)+r*112+r*H+r*(3*H)+r*(3*H) := by omega
      _ = r*(10*H+112) := by ring
      _ < r*n := per
  have log : logWidth r n = Nat.clog 2 (2*n*r) := by
    unfold logWidth
    rw [← Real.natCeil_logb_natCast]
    norm_cast
  have fit : 2*n*r ≤ 2^w := (Nat.le_pow_clog (by decide) _).trans
    (Nat.pow_le_pow_right (by decide) (log ▸ wide))
  exact ⟨start, (Nat.add_lt_add_right start (r*n)).trans_le (by rw [show r*n+r*n = 2*n*r by ring]; exact fit)⟩

end TeamContraction.ProcessorSlots.StartupArena

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionEarlyWorkspace
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open Filter TeamScales Packing.Directory
open GeometryAdviceRate (packetWords)

/-- A private site contributes two slice records. The initial site block width `g`
satisfies `r*t₀ ≤ V*g` since the initial slot sequence contains the literal field of
every processor. This bounds all live slices by their actual site count. -/
theorem demand_reserve_le {D : Packing.Directory.Layout} {packs V r : ℕ}
    (procs : D.processors = r) (count : D.entries = packs*V)
    (fields : D.fields = 2) (block : 0 < D.block) (slots : r*D.literal ≤ V*D.block) :
    7*D.candidates ≤ 14*(packs*V+D.teams*(V+2*r)) := by
  have h : r*(D.literal/D.block) ≤ V := by
    apply Nat.le_of_mul_le_mul_right (c := D.block) _ block
    rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)).trans slots
  calc
    _ = 14*(packs*V+D.teams*(r*(D.literal/D.block)+2*r)) := by
      rw [Layout.candidates,procs,count,fields]; ring
    _ ≤ _ := by gcongr

/-- The initial site count and the pack growth from (7.1) give sublinear space per
processor for all seven words of every unfiltered demand candidate. -/
theorem eventually_raw_demand {α τ : ℝ} (ha : 0 < α) (ha' : α < 1/1000) (ht : 0 ≤ τ)
    {K : ℕ} (hK : 1 ≤ K) (growth : τ*Real.logb 2 K ≤ α) (A : ℝ) (factor : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (r V : ℕ) (D : Packing.Directory.Layout),
      D.teams = teams α τ K n → D.processors = r → D.entries = K^epochs τ n*V → D.fields = 2 →
      0 < D.block → r*D.literal ≤ V*D.block → (V:ℝ) ≤ A*r*(n:ℝ)^(9/10:ℝ) →
      factor*(7*D.candidates) ≤ r*n := by
  have gap := eventually_rpow_gap (by linarith : 2*α+(9/10:ℝ) < 1) ((factor:ℝ)*14*(2*(abs A)+2))
  filter_upwards [gap,eventually_ge_atTop 1] with n large hn
  intro r V D ts ps cnt fs bk slots cap
  let low : ℝ := (n:ℝ)^(9/10:ℝ)
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hnpos : 0 < (n:ℝ) := by linarith
  have one : 1 ≤ low := Real.one_le_rpow hn' (by norm_num)
  have small : 1 ≤ width n α := Nat.le_floor (by simpa using Real.one_le_rpow hn' ha.le)
  have room : (D.teams:ℝ) ≤ (n:ℝ)^(2*α) := ts ▸ teams_le hK hn ht growth
  have packs : K^epochs τ n ≤ D.teams := ts ▸ Nat.le_mul_of_pos_left _ small
  have copies : (↑(K^epochs τ n):ℝ) ≤ (n:ℝ)^(2*α) := (show (↑(K^epochs τ n):ℝ) ≤ D.teams by exact_mod_cast packs).trans room
  have hv : (V:ℝ) ≤ (abs A)*r*low := cap.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_abs_self A) (Nat.cast_nonneg r)) (by positivity : 0 ≤ (n:ℝ)^(9/10:ℝ)))
  have vr : (V:ℝ)+2*r ≤ ((abs A)+2)*r*low := by
    calc
      _ ≤ (abs A)*r*low+2*r*low := add_le_add hv (le_mul_of_one_le_right (by positivity) one)
      _ = _ := by ring
  have raw := demand_reserve_le ps cnt fs bk slots
  have hraw : (7*D.candidates : ℝ) ≤ 14*((K^epochs τ n:ℕ)*(V:ℝ)+D.teams*(V+2*(r:ℝ))) := by exact_mod_cast raw
  rw [Real.rpow_one] at large
  have target : (factor:ℝ)*(7*D.candidates) ≤ (r:ℝ)*n := by
    calc
      _ ≤ (factor:ℝ)*(14*((K^epochs τ n:ℕ)*(V:ℝ)+D.teams*(V+2*(r:ℝ)))) := mul_le_mul_of_nonneg_left hraw (Nat.cast_nonneg factor)
      _ ≤ (factor:ℝ)*(14*((n:ℝ)^(2*α)*((abs A)*r*low)+(n:ℝ)^(2*α)*(((abs A)+2)*r*low))) := by gcongr
      _ = (r:ℝ)*(((factor:ℝ)*14*(2*(abs A)+2))*(n:ℝ)^(2*α+(9/10:ℝ))) := by
        dsimp only [low]; rw [Real.rpow_add hnpos]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left large (Nat.cast_nonneg r)
  exact_mod_cast target

/-- The end of the real packed-word geometry allocation consumes at most six times
its serialized bit count after the unfiltered demand reserve. -/
theorem geometry_stop_le (base rows u k o b w : ℕ) (hb : 1 ≤ b) (hw : 1 ≤ w) :
    GeometryAdvice.Allocation.stop (base+7*rows) u k o b w ≤
      base+7*rows+6*(packetWords k u o b*w) := by
  have ho : o ≤ o*b := Nat.le_mul_of_pos_right _ hb
  have n : 8+4*k+2*u+o*(b+1) ≤ 2*packetWords k u o b := by
    rw [Nat.mul_add,Nat.mul_one]; unfold packetWords; omega
  apply (GeometryAdvice.Allocation.stop_le ..).trans
  apply Nat.add_le_add_left
  calc
    _ ≤ (2*packetWords k u o b)*(3*w) := by gcongr; omega
    _ = _ := by ring

/-- With the directory at the first free address and geometry placed immediately
after its maximum capacity, their combined end and all intervening writes fit below
the machine word modulus. The remaining interval beyond this end can be made any
fixed fraction of the reserved `r*n` words. -/
theorem eventually_geometry_stop {α τ : ℝ} (ha : 0 < α) (ha' : α < 1/1000) (ht : 0 ≤ τ)
    {K : ℕ} (hK : 1 ≤ K) (growth : τ*Real.logb 2 K ≤ α) (A : ℝ) (factor : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (r V base u k o b w : ℕ) (D : Packing.Directory.Layout),
      D.teams = teams α τ K n → D.processors = r → D.entries = K^epochs τ n*V → D.fields = 2 →
      0 < D.block → r*D.literal ≤ V*D.block → (V:ℝ) ≤ A*r*(n:ℝ)^(9/10:ℝ) →
      1 ≤ b → 1 ≤ w → packetWords k u o b*w ≤ r*width n (95/100:ℝ) →
      let stop := GeometryAdvice.Allocation.stop (base+7*D.candidates) u k o b w
      factor*(stop-base) ≤ r*n ∧ (0 < factor → base+r*n < 2^w → stop < 2^w) := by
  have geom := eventually_rpow_gap (by norm_num : (95/100:ℝ) < 1) ((factor:ℝ)*12)
  filter_upwards [eventually_raw_demand ha ha' ht hK growth A (2*factor),geom] with n raw room
  intro r V base u k o b w D ts ps cnt fs bk lit cap hb hw serialized stop
  have rc := raw r V D ts ps cnt fs bk lit cap
  rw [Real.rpow_one] at room
  have half : 12*factor*width n (95/100:ℝ) ≤ n := by
    have round : (width n (95/100:ℝ):ℝ) ≤ (n:ℝ)^(95/100:ℝ) := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    rw [Nat.mul_comm 12 factor]
    exact_mod_cast (mul_le_mul_of_nonneg_left round (show 0 ≤ (factor:ℝ)*12 by positivity)).trans room
  have gc : 2*factor*(6*(packetWords k u o b*w)) ≤ r*n := by
    calc
      _ ≤ 2*factor*(6*(r*width n (95/100:ℝ))) := by gcongr
      _ = r*(12*factor*width n (95/100:ℝ)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ half
  have endRoom := geometry_stop_le base D.candidates u k o b w hb hw
  change stop ≤ base+7*D.candidates+6*(packetWords k u o b*w) at endRoom
  have scale : 2*factor*(stop-base) ≤ 2*(r*n) := by
    calc
      _ ≤ 2*factor*(7*D.candidates+6*(packetWords k u o b*w)) := by gcongr; omega
      _ = 2*factor*(7*D.candidates)+2*factor*(6*(packetWords k u o b*w)) := Nat.mul_add ..
      _ ≤ _ := by omega
  have bound : factor*(stop-base) ≤ r*n := by rw [Nat.mul_assoc] at scale; omega
  exact ⟨bound,fun pos fit => by have h := (Nat.le_mul_of_pos_left (stop-base) pos).trans bound; omega⟩

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedRoutingCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open CellAddressCircuit CellAddressViews GeometryFrameEncoding VPVNP.VerifierNetwork
open scoped Classical

variable {s m n C d k w J A o L R : ℕ} {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)

private theorem lookup_poly {x y z : ℕ} (hx : x ≤ L) (hy : y ≤ L) (hz : z ≤ L) :
    ((x+1+y)+((y+z)+1+x)+z^2*(24*((y+z)+1+x)+1)+y*(60*x+16*y+33)+z^2*(24*(y+z)+1)) ≤
      500*(L+1)^3 := by
  calc
    _ ≤ ((L+1+L)+((L+L)+1+L)+L^2*(24*((L+L)+1+L)+1)+L*(60*L+16*L+33)+L^2*(24*(L+L)+1)) := by gcongr
    _ ≤ _ := by nlinarith only [Nat.zero_le (L^3),Nat.zero_le (L^2),Nat.zero_le L]

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankPacketCharges
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankCharges

open Crossing CellSparse BankPacket BankCircuit Shortening Shortening.StaticRows Shortening.CombiningStep
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- The single factor contains its tag, two lengths, the lane addresses, and all
two-to-the-arity gadget positions. Its length is independent of the IDs' values. -/
theorem factor_length (position : e.Entry → ℕ) (i : Fin e.count) (v : (e.net i).Site) :
    (Packet.factor (PaidBox.tableFactor e position i v)).length =
      3 + PaidBox.arity e i v + 2^(PaidBox.arity e i v) := by
  simp [PaidBox.tableFactor,CellBox.factor,CellBox.rows,Packet.factor,Packet.vector,PaidBox.arity]
  omega

variable [NeZero D] {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
    {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

end Packing.BankCharges

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedPaidBoxWordLimit
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.BoxRoster

open Crossing CellSparse CellPacketGeometry
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- The complete public one-copy factor stream obeys the fixed identity's
word bound for every numbering of its scalar table entries. -/
theorem paidBoxWords_le {Orig : Type} (number : e.Entry → ℕ) (a : Fin e.count) (v : (e.net a).Site) :
    (SiteWords.boxWords (Orig := Orig) [Sum.inl [PaidBox.tableFactor e number a v]]).length ≤ paidWordLimit e := by
  simp only [SiteWords.boxWords,List.map_cons,List.map_nil,Packet.Source.boxPart,List.flatMap_cons,
    Packet.Source.Part.publicBuffer,List.flatMap_nil,List.append_nil,Packet.fieldList,List.length_cons,
    BankCharges.factor_length]
  exact (Finset.le_sup (s := Finset.univ)
    (f := fun z : (e.net a).Site => (3 + PaidBox.arity e a z + 2^PaidBox.arity e a z) + 1)
    (Finset.mem_univ v)).trans (Finset.le_sup (s := Finset.univ)
      (f := fun b : Fin e.count => Finset.univ.sup fun z : (e.net b).Site =>
        (3 + PaidBox.arity e b z + 2^PaidBox.arity e b z) + 1) (Finset.mem_univ a))

end Packing.Inherited.BoxRoster

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicPopulationBudget
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicPopulation

open Cover Cover.AddressCircuit
open scoped Classical

/-- Cover depth is bounded by the binary logarithm of the actual product tile count. -/
theorem depth_le_clog_tiles (I : Type*) [Fintype I] [DecidableEq I] [Nonempty I] (l : ℕ) :
    l ≤ Nat.clog 2 (Fintype.card (I → Deck l)) + 2 := by
  cases l with
  | zero => omega
  | succ l =>
    cases l with
    | zero => omega
    | succ l =>
      have hp : 2^l ≤ Fintype.card (Deck (l+2)) := by
        rw [← Nat.card_eq_fintype_card,deck_card,tileCount_eq]
        exact (Nat.pow_le_pow_left (by decide : 2 ≤ 7^3) _).trans
          (Nat.le_mul_of_pos_right _ tileCount_two_bounds.1)
      have hs : Fintype.card (Deck (l+2)) ≤ Fintype.card (I → Deck (l+2)) :=
        Fintype.card_le_of_injective (Function.const I) Function.const_injective
      have h := Nat.clog_mono_right 2 (hp.trans hs)
      rw [Nat.clog_pow _ _ (by decide)] at h
      exact Nat.add_le_add_right h 2

end Shortening.PublicPopulation

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryLiveTemplate
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.LiveWords

open CellSparse Packet Packing.BankPacket Packing.Word

variable {E I Orig : Type} {s C : ℕ}
variable {α β γ δ η : Type*}

private theorem group_values (xs : List α) (owner : α → β) (values : α → List γ)
    (f : β → δ) (g : γ → η) : (group xs owner values).map (Prod.map f g) =
      group xs (f ∘ owner) (fun i => (values i).map g) := by
  simp [group,List.map_flatMap,List.map_map,Function.comp_def]

/-- The batched site histogram is the length of the actual stable cell list. -/
theorem merged_length {A : Type*} (owner : Fin s → Fin C) (boxes : Fin s → List A) (c : Fin C) :
    total owner (fun i => (boxes i).length) c = ((SiteWords.owned c owner (List.finRange s)).flatMap boxes).length := by
  have h := Packing.BankBoxOrdinal.table_length (fun i => (owner i).val) boxes c.val
  rw [Packing.BankBoxOrdinal.table_eq_filtered] at h
  simpa only [total,SiteWords.owned,Fin.val_inj] using h.symm

/-- Evaluating every fixed public source word gives the exact typed global sparse
stream, including the dynamic merged list counts. -/
theorem Template.atoms_eval (T : Template E I Orig s C) (owner : Fin s → Fin C)
    (args : E → ℕ) (fields : Fin s → I → ℕ) :
    let eval := Atom.eval owner (fun i => (T.boxes i).length) (fun i => (T.format i).length)
      (T.arguments args fields)
    T.atoms.map (Prod.map (Sum.elim owner id) eval) = (T.directory owner args fields).words := by
  intro eval
  let D := T.directory owner args fields
  have hboxes (c) : total owner (fun i => (T.boxes i).length) c = (D.cellBoxes c).length :=
    merged_length owner T.boxes c
  have hrows (c) : total owner (fun i => (T.format i).length) c = (D.cellRecords c).length := by
    simpa [D,Template.directory,SiteWords.Directory.cellRecords] using
      merged_length owner (fun i => (T.format i).map (RecordCode.read (fields i))) c
  have hr (i : Fin s) : (rowAtoms T i).map eval = (D.rows i).flatMap Packet.record := by
    let xs := tape (T.format i)
    have idx : (List.finRange xs.length).map (fun j => xs[j.val].eval (fields i)) = xs.map (WidthExpr.eval (fields i)) := by
      simpa only [List.map_map,List.get_eq_getElem,Function.comp_def] using
        congrArg (List.map (WidthExpr.eval (fields i))) (List.map_get_finRange xs)
    have tail := congrArg (List.drop 1) ((idx.trans (tape_eval (fields i) (T.format i))))
    simpa only [rowAtoms,List.map_map,List.map_drop,Function.comp_def,eval,Atom.eval,arguments,Sum.elim_inr,
      Packet.fieldList,List.drop_succ_cons,List.drop_zero,D,Template.directory,xs] using tail
  have ht (c : Fin C) : (reportAtoms T c).map eval = Packet.fieldList Packet.vector (D.reports c) := by
    simp [reportAtoms,eval,Atom.eval,arguments,D,Template.directory,Packet.fieldList,Packet.vector,
      List.map_flatMap,List.flatMap_map,List.map_map,Function.comp_def]
  have head (c : Fin C) : ([.field (.inl (T.privateWires c)),.boxes c] : List (Atom T.Fields C)).map eval =
      [D.privateWires c,(D.cellBoxes c).length] := by simp [eval,Atom.eval,arguments,D,directory,hboxes c]
  have count (c : Fin C) : ([.rows c] : List (Atom T.Fields C)).map eval = [(D.cellRecords c).length] := by
    simp only [List.map_cons,List.map_nil,eval,Atom.eval,hrows]
  have box (i : Fin s) : ((SiteWords.boxWords (T.boxes i)).map Atom.literal).map eval =
      SiteWords.boxWords (T.boxes i) := by simp [eval,List.map_map,Function.comp_def,Atom.eval]
  change _ = D.words
  simp only [atoms,List.map_append,group_values,head,box,count,hr,ht]
  rfl

end CellPacketGeometry.LiveWords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalExternalSewScale
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Filter Packing TeamScales Crossing
open scoped Classical

variable (I : Type) [Fintype I] [Nonempty I]

private theorem eventually_blockWidth (e : ℝ) (he : 1/10 < e) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r →
      let V := CoverScale.sites I (CoverScale.initialDepth I r n)
      blockWidth (r*n) V ≤ width n e := by
  let F := CoverScale.factor I
  have hF : 0 < (F : ℝ) := by exact_mod_cast (zero_lt_one.trans (CoverScale.one_lt_factor I))
  have hslack := eventually_le_rounded_width he (by linarith) (show (0 : ℝ) < 1 by norm_num) (F : ℝ)
  have hbase := eventually_rpow_gap (show (0 : ℝ) < 9/10 by norm_num) (CoverScale.sites I 1 : ℝ)
  filter_upwards [hslack,hbase,eventually_ge_atTop 1] with n hw hb hn
  simp only [one_mul] at hw
  simp only [Real.rpow_zero,mul_one] at hb
  intro r hr V
  have hr' : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hn)
  have hb' := hb.trans (le_mul_of_one_le_left (Real.rpow_nonneg hn'.le _) hr')
  have hv := (CoverScale.initial_sites I hb').1
  change (r : ℝ)*(n : ℝ)^(9/10 : ℝ)/F < (V : ℝ) at hv
  have hV : 0 < V := Fintype.card_pos
  apply (ceilDiv_le_iff_le_mul hV).mpr
  apply Nat.cast_le (α := ℝ) |>.mp
  simp only [Nat.cast_mul]
  calc
    (r : ℝ)*n = ((r : ℝ)*(n : ℝ)^(9/10 : ℝ)/F) * ((F : ℝ)*(n : ℝ)^(1/10 : ℝ)) := by
      rw [div_mul_eq_mul_div,mul_div_assoc]
      field_simp
      rw [← Real.rpow_add hn']
      norm_num
    _ ≤ (V : ℝ)*(width n e : ℝ) := mul_le_mul hv.le hw (by positivity) (by positivity)

/-- Uniform site-block hypotheses for the exact ceiling allocation, for either
all processor slots or any positive retained prefix no larger than `r*n`. -/
theorem eventually_block_fields {α τ : ℝ} {K : ℕ} (hα : 0 < α) (hα' : α < 1/1000)
    (hτ : 0 ≤ τ) (hτ' : τ < α/100) (hK : 1 ≤ K) (fan : τ * Real.logb 2 K ≤ α) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → ∀ slots : ℕ, 0 < slots → slots ≤ r*n →
      let V := CoverScale.sites I (CoverScale.initialDepth I r n)
      let g := blockWidth slots V
      0 < g ∧ slots ≤ V*g ∧ g ≤ literal α n ∧ g ≤ link (τ/5) (teams α τ K n) n := by
  have hlit := eventually_blockWidth I (1-α/3) (by linarith)
  have hext := eventually_blockWidth I (1-τ/5-2*α) (by linarith)
  have ht := eventually_many_teams hα τ hK 1
  filter_upwards [hlit,hext,ht,eventually_ge_atTop 1] with n h₁ h₂ ht hn
  intro r hr slots hs hslots V g
  have hv : 0 < V := Fintype.card_pos
  have hroom : slots ≤ V*g := (ceilDiv_le_iff_le_mul hv).mp le_rfl
  have hg : 0 < g := by
    by_contra! hz
    rw [Nat.le_zero.mp hz,mul_zero] at hroom
    omega
  have htotal : r*n ≤ V*blockWidth (r*n) V := (ceilDiv_le_iff_le_mul hv).mp le_rfl
  have hmono : g ≤ blockWidth (r*n) V := (ceilDiv_le_iff_le_mul hv).mpr (hslots.trans htotal)
  refine ⟨hg,hroom,hmono.trans (h₁ r hr),?_⟩
  exact hmono.trans ((h₂ r hr).trans (link_lower hn ht (teams_le hK hn hτ fan)))

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenStageSchedule
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Adaptive

open Cover Finset
open scoped Classical

universe u v

namespace Levels

variable {b : ℕ} (word : Fin b → ℕ)

/-- The exact input-output quotient equation for each finite stage. -/
theorem step (terminal last : ℕ) (i : Fin b) :
    level word terminal last i.val + 1 = (level word terminal last (i.val+1) + 1) + 2*word i := by
  unfold level
  rw [remaining_step]
  omega

/-- At the initial pack the scheduled depth is the final depth plus the entire drop. -/
theorem start (terminal last : ℕ) : level word terminal last 0 = terminal + totalDrop word last := by
  simp [level,totalDrop,remaining,Nat.add_assoc]

/-- Every output level is at least the final rounded level. -/
theorem terminal_le (terminal last j : ℕ) : terminal ≤ level word terminal last j := by
  unfold level; omega

/-- Every intermediate level is at most the starting level. -/
theorem le_start (terminal last j : ℕ) : level word terminal last j ≤ level word terminal last 0 := by
  apply Nat.add_le_add_left
  apply sum_le_sum
  intro i _
  simp only [Nat.zero_le,ite_true]
  split_ifs <;> omega

end Levels
end Shortening.Adaptive

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicScheduleLevels
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicCapacity

open Adaptive Cover Packing TeamScales Filter
open scoped Classical

variable {rounds : ℕ} (word : Fin rounds → ℕ) (last : ℕ)

/-- At the actual rounded initial depth, all seed levels fit the initial
quotient. Every executed node has a positive auxiliary depth, satisfies its
fixed decoding cutoff, and uses the high input prescribed by the stage path. -/
theorem eventually_schedule_levels (I : Type*) [Fintype I] [Nonempty I] (cut : ℕ)
    {τ α : ℝ} (hτ : 0 ≤ τ)
    (hg : τ*Real.logb 2 ((CoverScale.factor I : ℝ)^Levels.totalDrop word last) ≤ α/10)
    (hα : α/10 < 9/10) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r →
      let start := CoverScale.initialDepth I r n
      (∀ t j, seedDepth word last start t j ≤ start+1) ∧
      ∀ t < epochs τ n, ∀ j : Fin rounds,
        ∃ d : ℕ, 1 ≤ d ∧ d+2*word j = seedDepth word last start t j ∧
          cut ≤ d+2*word j+2*word j ∧
          d+2*word j+2*word j = Levels.level word (terminalDepth word last start t) last j.val+1 := by
  let loss := Levels.totalDrop word last
  let bound := max loss (cut+2*Finset.univ.sup word)
  filter_upwards [CoverScale.eventually_depths I loss bound hτ hg hα] with n depth
  intro r hr start
  obtain ⟨hfloor,hstart,_,_,_⟩ := depth r hr
  change bound+1 ≤ start-loss*epochs τ n at hfloor
  change (start-loss*epochs τ n)+loss*epochs τ n = start at hstart
  have hls : loss ≤ start := (le_max_left _ _ : loss ≤ bound).trans (by omega)
  constructor
  · intro t j
    have once : loss ≤ loss*(t+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos t)
    have boundHigh : terminalDepth word last start t+loss ≤ start := by
      change start-loss*(t+1)+loss ≤ start
      omega
    have atStart := Levels.le_start word (terminalDepth word last start t) last (j.val+1)
    rw [Levels.start] at atStart
    exact Nat.succ_le_succ (atStart.trans boundHigh)
  · intro t ht j
    have used := Nat.mul_le_mul_left loss (show t+1 ≤ epochs τ n by omega)
    have terminal : bound+1 ≤ terminalDepth word last start t := by
      change bound+1 ≤ start-loss*(t+1)
      omega
    have wordCap := Finset.le_sup (f := word) (Finset.mem_univ j)
    have floorCap : cut+2*word j ≤ bound :=
      (Nat.add_le_add_left (Nat.mul_le_mul_left 2 wordCap) cut).trans (le_max_right _ _)
    have low := Levels.terminal_le word (terminalDepth word last start t) last (j.val+1)
    have step := Levels.step word (terminalDepth word last start t) last j
    let s := seedDepth word last start t j
    change _ = s+2*word j at step
    have good : cut+2*word j+1 ≤ s := by
      change _ ≤ Levels.level word (terminalDepth word last start t) last (j.val+1)+1
      omega
    exact ⟨s-2*word j,by omega,by omega,by omega,by omega⟩

end Shortening.PublicCapacity

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryFixedReferences
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry

variable {N M : ℕ} {Q : Type}

namespace LiveWords

open CellSparse CellSparse.Packet Packing.BankPacket SiteWords

variable {E I Orig : Type} {s C : ℕ}

/-- The public bank capacity equals the same number of source pins on every branch. -/
theorem Template.wordCapacity (T : Template E I Orig s C) (owner : Fin s → Fin C) (args : E → ℕ)
    (fields : Fin s → I → ℕ) : (T.directory owner args fields).words.length = T.atoms.length := by
  simpa only [List.length_map] using (congrArg List.length (T.atoms_eval owner args fields)).symm

end LiveWords
end CellPacketGeometry

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryTotals
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.SiteWords

open CellSparse CellSparse.Packet
variable {C : ℕ} {S Orig : Type} {A : Type*}

end CellPacketGeometry.SiteWords

namespace CellPacketGeometry.LiveWords

open CellSparse CellSparse.Packet
variable {s C p d : ℕ} {E I Orig : Type}

/-- The number of emitted header, box, and reserved tail descriptors, before grouping. -/
theorem Template.chunkLabels_length (T : Template E I Orig s C) :
    T.chunkLabels.length = 5*C+((List.finRange s).flatMap T.boxes).length := by
  simp [Template.chunkLabels,List.length_flatMap,Nat.mul_comm]
  omega

end CellPacketGeometry.LiveWords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryRegroup
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.SiteWords

open CellSparse CellSparse.Packet
variable {s C : ℕ} {Orig : Type} {A : Type*}

/-- Erasing the site key gives exactly the original chronological word stream. -/
theorem Directory.recordPieces_words (D : Directory (Fin s) Orig C) (anchor : Fin s → Fin s) :
    (D.recordPieces anchor).map Prod.snd = D.recordRows := by
  simp [Directory.recordPieces,Directory.recordRows,siteRows,List.map_flatMap,List.map_map,Function.comp_def]

end CellPacketGeometry.SiteWords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryBankPlaced
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankPacket

open Word Inherited CellSparse

variable {I : Type*}

/-- The scalar address tags are precisely those used by the true physical relocation pass. -/
theorem RecordCode.placed_words (off idx : WidthExpr I) (r : RecordCode I) :
    (r.placed off idx).words = (markedCode r).map (placedWord off idx) := by
  cases r with
  | zero | equal | box => rfl
  | profile n p w h rs =>
    have raw (xs : List (WidthExpr I)) : (rawCode xs).map (placedWord off idx) = xs := by
      simp [rawCode,List.map_map,Function.comp_def,placedWord]
    have port (z : PortCode I) : (portCode z).map (placedWord off idx) = OAI.Computability.BorderVNP.Packing.BankPacket.portWords (z.placed off) := rfl
    have route (z : RouteCode I) : (routeCode z).map (placedWord off idx) = OAI.Computability.BorderVNP.Packing.BankPacket.routeWords (z.placed off) := rfl
    simp [placed,words,markedCode,List.map_flatMap,List.flatMap_map,raw,port,route,placedWord]

/-- The output gate charge grows by at most two nodes per serialized word
when both final offsets come directly from shared source fields. -/
theorem moved_nodes (off idx : I) (k : Kind) (v : WidthExpr I) :
    (placedWord (.field off) (.field idx) (k,v)).nodes ≤ v.nodes+2 := by
  cases k <;> simp [placedWord,WidthExpr.nodes] <;> omega

end Packing.BankPacket

namespace Packing.BankJoint

open BankPacket Crossing Shortening.StaticRows CellSparse Word

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m) (first : Fin D × Bool)

end Packing.BankJoint

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverDeckPackWidth
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open PackedDeckCandidate

/-- The public word length is at most twelve times the logarithm of its
ordinary layout parameters. -/
theorem packWidth_le (n P k H : ℕ) : packWidth n P k H ≤ 12*Nat.clog 2 (n+P+k+H+2) := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  rw [mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) 12

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryBoundaries
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.Schema

open CellSparse CellSparse.Packet

variable {C p d H dest : ℕ} {S Orig E : Type} {D : SiteWords.Directory S Orig C}
variable {pin : Orig → E} {arg : E → ℕ} {mem : ℕ → ℕ}
variable {fit : C+D.words.length+C ≤ 2^p} {space : C+(coords (D.referenceRows pin).length).length+C ≤ 2^d}
variable {π : Equiv.Perm (Fin (2^p))}

end CellPacketGeometry.Schema

namespace CellPacketGeometry.LiveWords

open CellSparse CellSparse.Packet

variable {E I Orig : Type} {s C : ℕ}

/-- The length-only control gives the exact word count of the real report section. -/
theorem Template.reportWordCount_eq (T : Template E I Orig s C) (owner : Fin s → Fin C)
    (args : E → ℕ) (fields : Fin s → I → ℕ) (c : Fin C) :
    T.reportWordCount c = (fieldList vector ((T.directory owner args fields).reports c)).length := by
  simp [Template.reportWordCount,Template.directory,fieldList,vector,List.length_flatMap,List.map_map,
    Function.comp_def,Nat.add_comm]

end CellPacketGeometry.LiveWords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionCoverWorkspace
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open Filter TeamScales Packing
open GeometryAdviceRate (packetWords)

/-- The unfiltered demand rows are placed at the true startup end. The subsequent
geometry packet and its outputs therefore stay addressable at the actual initial
cover depth and ceiling block width. The estimate uses the full count of occupied
processor slots, including at least all literal slots. -/
theorem eventually_cover_workspace (I : Type) [Fintype I] [Nonempty I]
    {α τ : ℝ} (ha : 0 < α) (ha' : α < 1/1000) (ht : 0 < τ) (hts : τ < α/100)
    {K : ℕ} (hK : 1 ≤ K) (fan : τ*Real.logb 2 K ≤ α) (factor : ℕ) (positive : 0 < factor) :
    ∀ᶠ n : ℕ in atTop, ∀ (r header copied w slots u k o b : ℕ) (D : Directory.Layout),
      0 < r → 0 < slots → r*literal α n ≤ slots → slots ≤ r*n →
      let N := teams α τ K n
      let V := CoverScale.sites I (CoverScale.initialDepth I r n)
      let arena : StartupArena := ⟨N,r,literal α n,link (τ/5) N n,header,copied⟩
      D.teams = N → D.processors = r → D.entries = K^epochs τ n*V → D.fields = 2 →
      D.block = blockWidth slots V → D.literal = literal α n →
      header ≤ r*arena.link → copied ≤ r*block (τ/5) n → logWidth r n ≤ w → 1 ≤ b → 1 ≤ w →
      packetWords k u o b*w ≤ r*width n (95/100:ℝ) →
      let fresh := arena.next+7*D.candidates
      let stop := GeometryAdvice.Allocation.stop fresh u k o b w
      arena.frame+112 ≤ arena.next ∧ arena.next+7*D.candidates = fresh ∧
      factor*(stop-arena.next) ≤ r*n ∧ stop < 2^w := by
  have cover := eventually_rpow_gap (by norm_num : (0:ℝ) < 9/10) (CoverScale.sites I 1)
  have stages := eventually_geometry_stop ha ha' ht.le hK fan 1 factor
  have blocks := Diagonal.ExternalSew.eventually_block_fields I ha ha' ht.le hts hK fan
  have arenas := StartupArena.eventually_fits (by linarith : 0<τ/5) (by linarith : τ/5≤α)
  filter_upwards [cover,stages,blocks,arenas,eventually_many_teams ha τ hK 3] with n cn ns nb na three
  intro r header copied w slots u k o b D hr hs enough short N V arena team procs entries fields width lit
    hdr packet wide hb hw data fresh stop
  have ci : (CoverScale.sites I 1 : ℝ) ≤ (r:ℝ)*(n:ℝ)^(9/10:ℝ) := by
    rw [Real.rpow_zero,mul_one] at cn
    exact cn.trans (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hr))
  have cap := (CoverScale.initial_sites I ci).2
  obtain ⟨gpos,blockFits,_,_⟩ := nb r hr slots hs short
  have a := na r N header copied w hr three hdr packet wide
  have cost := ns r V arena.next u k o b w D team procs entries fields (width ▸ gpos)
    (lit ▸ (enough.trans (width ▸ blockFits))) (by simpa only [one_mul] using cap) hb hw data
  refine ⟨?_,rfl,cost.1,cost.2 positive a.2⟩
  dsimp only [StartupArena.next,StartupArena.hbase,StartupArena.ibase,StartupArena.broadcastBase,StartupArena.dense]
  omega

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISACubeArena
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally

/-- The bounds between the actual computation, singleton bits, vertex triples,
public tables, and ordered streams hold for all dimensions and lengths. -/
theorem Layout.separated (l : Layout) :
    l.packetEnd+8+l.h = l.singleBank ∧ l.singleBank ≤ l.vertexBase ∧
    l.vertexBase+3*l.vertexCap = l.publicBase ∧ l.publicBase ≤ l.pairBase ∧
    l.pairBase+l.header.d^2*l.pairStride = l.cellBank ∧ l.cellBank ≤ l.stop := by
  refine ⟨rfl,Nat.le_add_right ..,rfl,?_,rfl,Nat.le_add_right ..⟩
  simp only [pairBase,TableLayout.reserveEnd,records,hostDirectory,pairDirectory,ownerBase,teamTotals,
    groupWeights,powerBase,ordinalBase,widthBase,dataMean,cableMean,demands,nodes,heads,Nat.add_assoc]
  exact Nat.le_add_right ..

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISAFragmentArena
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentArena

/-- The complete numerical memory span. -/
theorem Layout.footprint (l : Layout) : l.limit = l.start+7*l.capacity+4*l.cells+l.cells*l.stride+1 := by
  simp only [limit,counts,external,cursors,triples,pairs,quads]
  ring

/-- The address allocation, including all unfilled per-cell windows, is
polynomial in the length-only scalar maxima. -/
theorem Layout.polynomial_room (l : Layout) {q : ℕ} (m : l.cables ≤ q) (d : l.deliveries ≤ q)
    (c : l.cells ≤ q) (s : l.stride ≤ q) : l.limit ≤ l.start+32*(q+1)^2 := by
  rw [l.footprint,capacity]
  have prod := Nat.mul_le_mul c s
  nlinarith

end RoutingISA.FragmentArena

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedReconstructionClock
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM VerifierNetwork TeamContraction TeamScales GeometryAdvice GeometryAdviceRate Filter
open Packing

private theorem scan_bound (J R V : ℕ) (cap : J ≤ R*V) :
    deliveryScanTicks J R V ≤ (RoutingISA.PrivatePlacement.setup.slots+Directory.ISA.setup.slots+
      8*Directory.ISA.candidate.slots+200)*(R*V+1) := by
  unfold deliveryScanTicks
  nlinarith only [Nat.mul_le_mul_right 15 cap,
    Nat.zero_le (RoutingISA.PrivatePlacement.setup.slots*(R*V)),
    Nat.zero_le (Directory.ISA.setup.slots*(R*V)),Nat.zero_le Directory.ISA.candidate.slots,Nat.zero_le (R*V)]

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicPaddedWords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicCapacity

open Cover Epoch Crossing TeamScales Filter Finset
open scoped Classical

/-- The ordinary address logarithm of §7 equals the binary ceiling logarithm. -/
theorem public_logWidth (n r : ℕ) : logWidth r n = Nat.clog 2 (2*n*r) := by
  unfold logWidth
  rw [← Real.natCeil_logb_natCast]
  norm_cast

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- For all large lengths and all team sizes, the true static row-name range
is at most the ordinary processor address range. The fixed extra constant
for the initial grid is absorbed before any team size is selected. -/
theorem eventually_row_names {fan : ℕ} (hf : 1 ≤ fan) (rounds extra bins : ℕ)
    {α τ : ℝ} (hα : α < 1/1000) (hτ : 0 ≤ τ)
    (hg : τ * Real.logb 2 (epochFactor e fan rounds extra bins) ≤ α/10) (A : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, ∀ (V : ℕ) (seeds : ℕ → ℕ → ℕ) (initial : Shape),
      (∀ t j, seeds t j ≤ V*bins) →
      (initial.volume V : ℝ) ≤ A*(r*(n : ℝ)^(9/10 : ℝ)) →
      ∀ t < epochs τ n, ∀ j < rounds,
        let old := epochRows e fan rounds extra seeds initial t
        let rows := (combineRows e fan (seeds t) (old.subdivide extra) j).parallel fan
        rows.volume V ≤ r*n := by
  let G := epochFactor e fan rounds extra bins
  have tend := (tendsto_rpow_atTop (show 0 < (1/20:ℝ) by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1,tend.eventually_ge_atTop A] with n hn hA
  intro r V seeds initial hs hi t ht j hj old rows
  have cap : (rows.volume V : ℝ) ≤ (G : ℝ)^epochs τ n * initial.volume V := by
    exact_mod_cast joinedRows_le e hf rounds extra V bins seeds hs initial ht hj
  have hG := epoch_growth_le (by exact_mod_cast epochFactor_pos e hf rounds extra bins : 1 ≤ (G : ℝ)) hn hτ hg
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans_le hn'
  have he : (n : ℝ)^(α/10) ≤ (n : ℝ)^(1/20 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn' (by linarith)
  change A ≤ (n : ℝ)^(1/20 : ℝ) at hA
  have hcap := cap.trans (mul_le_mul (hG.trans he) hi (by positivity) (by positivity))
  have final : (rows.volume V : ℝ) ≤ (r : ℝ)*n := by
    apply hcap.trans
    calc
      _ ≤ (n : ℝ)^(1/20 : ℝ)*((n : ℝ)^(1/20 : ℝ)*(r*(n : ℝ)^(9/10 : ℝ))) := by gcongr
      _ = _ := by
        rw [show (n : ℝ)^(1/20 : ℝ)*((n : ℝ)^(1/20 : ℝ)*(r*(n : ℝ)^(9/10 : ℝ))) =
          r*((n : ℝ)^(1/20 : ℝ)*(n : ℝ)^(1/20 : ℝ)*(n : ℝ)^(9/10 : ℝ)) by ring,
          ←Real.rpow_add hn0,←Real.rpow_add hn0]
        norm_num
  exact_mod_cast final

end Shortening.PublicCapacity

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryRecordPins
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.LiveWords

open CellSparse CellSparse.Packet Packing.BankPacket SiteWords

variable {s C : ℕ} {E I Orig : Type}

/-- Reading the actual site owner of each fixed input reference recovers all
keys in the chronological physical scalar stream. -/
theorem Template.recordSlots_keys (T : Template E I Orig s C) (anchor : Fin s → Fin s)
    {cells : Fin s → Fin C} (args : E → ℕ) (fields : Fin s → I → ℕ) :
    T.recordSlots.map anchor = ((T.directory cells args fields).recordPieces anchor).map Prod.fst := by
  simp only [Template.recordSlots,Directory.recordPieces,List.map_flatMap,List.map_map,Function.comp_def]
  apply List.flatMap_congr
  intro i _
  simp only [tag,Template.directory,List.map_replicate,List.map_map,Function.comp_def,List.map_const',OAI.Computability.BorderVNP.CellPacketGeometry.LiveWords.row_length]

/-- Total input field count of the site sort, including the fields of every
live origin, terminal, retained layer and physical padding row. -/
theorem Template.recordSlots_length (T : Template E I Orig s C) (anchor : Fin s → Fin s)
    {owner : Fin s → Fin C} (args : E → ℕ) (fields : Fin s → I → ℕ) :
    ((T.directory owner args fields).recordPieces anchor).length = T.recordSlots.length := by
  simpa only [List.length_map] using (congrArg List.length (T.recordSlots_keys (cells := owner) anchor args fields)).symm

end CellPacketGeometry.LiveWords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicBottomCapacity
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicCapacity

open Cover Epoch Crossing Packing DeckGrid GridPlacement
open scoped Classical

variable {q D z leaves copies s hops : ℕ} {P : Type} {bits : P → ℕ}

/-- The repeated bottom bundle has a fixed number of public rows per tile. -/
theorem grid_volume {tiles : ℕ} (ht : 1 ≤ tiles) (directions : ℕ) :
    (gridShape tiles directions).volume tiles ≤ (directions+3)*tiles := by
  simp only [gridShape,Shape.volume]
  nlinarith

variable (position : (Fin q → Deck (z+1)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
variable (input : P ≃ Fin leaves) (order : Fin (Fintype.card (Fin q → Deck (z+1))) ≃ (Fin q → Deck (z+1)))

variable {I : Type} [Fintype I] (enum : Fin q ≃ I)

end Shortening.PublicCapacity

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicWordRange
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicCapacity

open Cover Cover.AddressCircuit Epoch TeamScales PublicSegments PublicPopulation
open scoped Classical

/-- The same three-address word also holds both successor pointer arrays,
including the seed and band rectangles reserved at this very stage. -/
theorem successorPointers_fit {D m : ℕ} {K : Type*} [Field K] (e : Crossing.PaidIdentity K D m)
    (s : Shape) (V seeds bins r n : ℕ) (hn : 1 ≤ n) (hr : 1 ≤ r)
    (hcap : s.volume V ≤ r*n) (hseeds : seeds ≤ V*bins) (hfixed : sewFactor e bins ≤ n) :
    StaticRows.siteCapacity e s.sites seeds ≤ 2^(3*logWidth r n) ∧
      StaticRows.edgeCapacity e s.edges seeds ≤ 2^(3*logWidth r n) := by
  let U := 2*n*r
  have hU : 1 ≤ U := by dsimp [U]; nlinarith [Nat.mul_le_mul hn hr]
  have hnu : n ≤ U := by dsimp [U]; nlinarith [Nat.mul_le_mul_left n hr]
  have hsu : s.volume V ≤ U := hcap.trans (by dsimp [U]; nlinarith)
  have cap : (s.sew e seeds).volume V ≤ U^2 :=
    (Shape.sew_volume e s bins V seeds hseeds).trans ((Nat.mul_le_mul (hfixed.trans hnu) hsu).trans_eq (sq U).symm)
  have cube : U^2 ≤ 2^(3*logWidth r n) := by
    rw [public_logWidth, mul_comm 3 _,pow_mul]
    exact (Nat.pow_le_pow_right hU (by decide : 2 ≤ 3)).trans
      (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) 3)
  have ht := cap.trans cube
  change StaticRows.siteCapacity e s.sites seeds + StaticRows.edgeCapacity e s.edges seeds + V + 1 ≤ _ at ht
  omega

end Shortening.PublicCapacity

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSeedResourceRate
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open Cover GridPlacement CoverScale TeamScales Filter Diagonal.ExternalSew
open scoped Classical

/-- Both fine-site occupancy terms and the true grouped input width fit in
the actual common channel budget. -/
theorem seed_capacity_le (n r q depth : ℕ) :
    GridHosts.inputBlockWidth r n q depth ≤ seedChannelWidth n r q depth ∧
    seedSiteCapacity n r q depth ≤ 2*seedChannelWidth n r q depth := by
  let V := GridHosts.tileCount q depth
  let g := blockWidth (r*n) V
  let s := blockWidth (batchVolume n r) V
  let h := q*(1+3*depth^3)
  have hs : g+s ≤ 8*(3*(g+s))*(h+1) := by nlinarith
  change g ≤ 8*(3*(g+s))*(h+1)+Nat.clog 2 V ∧
    g+s+(8*(3*(g+s))*(h+1)+Nat.clog 2 V) ≤ 2*(8*(3*(g+s))*(h+1)+Nat.clog 2 V)
  omega

end Packing.DeckGrid

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedGridPaddingBudget
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridPadding

open Crossing CellSparse Finset
open scoped Classical
variable {D H : ℕ} {P Q : Type} {bits : P → ℕ} [Fintype Q] {N : Network D P bits}
variable {src dst : Q → N.Site} (packing : N.ChannelPacking src dst H) (v : N.Site)
variable (addr : LocalLane (H := H) (src := src) (dst := dst) v → ℕ)

/-- An actual Cayley cell sees no more than one outgoing and one incoming bit word
per generator. The private padding list costs at most that many full cable widths. -/
theorem cayley_ends {G J : Type} [Group G] [Fintype G] [Fintype J] (step : J → G) (g : G) :
    Fintype.card {q : G × J // q.1 = g ∨ q.1 * step q.2 = g} ≤ 2 * Fintype.card J := by
  simp only [Fintype.card_subtype,card_eq_sum_ones,sum_filter]
  apply le_trans (b := ∑ q : G × J, ((if q.1 = g then 1 else 0)+(if q.1*step q.2 = g then 1 else 0)))
  · apply sum_le_sum
    intro q _
    by_cases h : q.1 = g <;> by_cases h' : q.1*step q.2 = g <;> simp [h,h']
  rw [sum_add_distrib,Fintype.sum_prod_type_right,Fintype.sum_prod_type_right]
  have ht (j : J) : (∑ x : G, if x*step j = g then 1 else 0) = 1 := by
    calc
      _ = ∑ x : G, if x = g then 1 else 0 :=
        Equiv.sum_comp (Equiv.mulRight (step j)) (fun x => if x = g then 1 else 0)
      _ = _ := by simp
  simp [ht, two_mul]

end Packing.GridPadding

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenBottomRows
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Bottom

open CellSparse ParseBatchCounts ParseBatchSort VPVNP.VerifierNetwork

open scoped Classical

variable {V : Type} [Fintype V] (rows : V → List Record) (holes width : ℕ)

variable {d : ℕ} (id : V ↪ Fin (2^d))

/-- Number of frozen slots in the padded static representation. -/
theorem card_rows : Fintype.card (Row rows holes) = (∑ v, (rows v).length)+holes := by
  simp [Row]

/-- Each real scalar has the chosen bit width. Disabled reservations have no payload. -/
theorem card_payload :
    Fintype.card (Payload rows holes width) = (∑ r : Row rows holes, (fields rows holes r).length)*width := by
  simp only [Payload,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin,Finset.sum_mul]

end Packing.Inherited.FrozenTape.Bottom

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryVolume
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.LiveWords

open CellSparse CellSparse.Packet Packing.BankPacket SiteWords

variable {s C : ℕ} {E I Orig : Type} [Fintype E]

omit [Fintype E] in
/-- The chronological word count is the sum of the fixed body lengths after
removing each source site's own record count. -/
theorem Template.recordSlots_sum (T : Template E I Orig s C) :
    T.recordSlots.length = ∑ i, ((tape (T.format i)).length-1) := by
  simp [Template.recordSlots,List.length_flatMap,←List.ofFn_eq_map,List.sum_ofFn]

/-- Site-tape and raw scalar source columns occur once in the source frame. -/
theorem Template.fields_count (T : Template E I Orig s C) :
    Fintype.card T.Fields = Fintype.card E+s+T.recordSlots.length := by
  have each (i : Fin s) : (tape (T.format i)).length = 1+((tape (T.format i)).length-1) := by simp [tape,Nat.add_comm]
  have summed := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => each i)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,
    mul_one,←Template.recordSlots_sum] at summed
  simp only [Template.Fields,Template.RowPin,Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin,summed]
  omega

omit [Fintype E] in
/-- Raw source stream arity counts public boxes, fixed record fields and actual
report address vectors. Opaque factor payloads contribute no words. -/
theorem Template.atoms_count (T : Template E I Orig s C) (baseOwner : Fin s → Fin C) :
    T.atoms.length = 3*C+(∑ i, (boxWords (T.boxes i)).length)+T.recordSlots.length+
      ∑ c, T.reportWordCount c := by
  let args : E → ℕ := fun _ => 0
  let fields : Fin s → I → ℕ := fun _ _ => 0
  let D := T.directory baseOwner args fields
  have raw := D.recordPieces_words id
  have records : D.recordRows.length = T.recordSlots.length := by
    rw [← raw,List.length_map]
    exact T.recordSlots_length id args fields
  have boxes : D.boxRows.length = ∑ i, (boxWords (T.boxes i)).length := by
    simp only [Directory.boxRows,siteRows_length,D,Template.directory,←List.ofFn_eq_map,List.sum_ofFn]
  have reports : D.reportRows.length = ∑ c, T.reportWordCount c := by
    simp only [Directory.reportRows,cellRows,siteRows_length,←List.ofFn_eq_map,List.sum_ofFn]
    exact Finset.sum_congr rfl fun c _ => (T.reportWordCount_eq baseOwner args fields c).symm
  have eqn : D.words.length = T.atoms.length := T.wordCapacity baseOwner args fields
  simp only [Directory.words,List.length_append,OAI.Computability.BorderVNP.CellPacketGeometry.SiteWords.headers_length,OAI.Computability.BorderVNP.CellPacketGeometry.SiteWords.counts_length,boxes,records,reports] at eqn
  omega

/-- Expanded public volume in the exact true input shapes. The formula can be
applied before site assignments are known, including inactive sparse row slots. -/
theorem Template.publicVolume_fields (T : Template E I Orig s C) (baseOwner : Fin s → Fin C) :
    T.publicVolume = 1+2*s+9*C+3*T.recordSlots.length+Fintype.card E+
      (∑ i, (T.boxes i).length)+(∑ i, (boxWords (T.boxes i)).length)+(∑ c, T.reportWordCount c)+
      ∑ z : T.RowPin, (tape (T.format z.1))[z.2].nodes := by
  rw [Template.publicVolume,T.atoms_count baseOwner,T.chunkLabels_length,T.fields_count]
  simp only [List.length_flatMap,←List.ofFn_eq_map,List.sum_ofFn]
  omega

/-- A bounded number of expression nodes per scalar gives a pure sparse
shape estimate suitable for the physical time envelope. -/
theorem Template.publicVolume_le (T : Template E I Orig s C) (baseOwner : Fin s → Fin C) (nodes : ℕ)
    (fields : ∀ z : T.RowPin, (tape (T.format z.1))[z.2].nodes ≤ nodes) :
    T.publicVolume ≤ 1+2*s+9*C+3*T.recordSlots.length+Fintype.card E+
      (∑ i, (T.boxes i).length)+(∑ i, (boxWords (T.boxes i)).length)+(∑ c, T.reportWordCount c)+
      (s+T.recordSlots.length)*nodes := by
  rw [T.publicVolume_fields baseOwner]
  apply Nat.add_le_add_left
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => fields i)
  have card : Fintype.card T.RowPin = s+T.recordSlots.length := by
    have eqn := T.fields_count
    simp only [Template.Fields,Fintype.card_sum] at eqn
    omega
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,card] using h

end CellPacketGeometry.LiveWords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicSelectorWord
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicCapacity

open TeamScales Cover.AddressCircuit

/-- Numerical range of the actual candidate comparator, including its sorting
pad and the stable-row names passed through its public front end. -/
theorem selector_word_ranges (n r vol P fan H rows sites : ℕ)
    (hn : 1 ≤ n) (hr : 1 ≤ r) (hvol : vol ≤ 2*n*r) (hp : P ≤ 2*n*r)
    (hk : fan ≤ 2*n*r) (hc : H ≤ (2*n*r)^2) (he : rows ≤ 2*n*r) (hv : sites ≤ 2*n*r) :
    let W := 60*logWidth r n
    let T := 2^W
    P < T ∧ H < T ∧ packRunWidth vol P fan H ≤ W ∧ rows ≤ T ∧ sites ≤ T ∧
      W ≤ Nat.clog 2 (T+1) ∧ Nat.clog 2 (T+vol+2)+1 ≤ W+3 := by
  intro W T
  let U := 2*n*r
  let L := logWidth r n
  have hU : 2 ≤ U := by dsimp [U]; nlinarith [Nat.mul_le_mul hn hr]
  have hu1 : 1 ≤ U := by omega
  have usq : U ≤ U^2 := by simpa [sq] using Nat.le_mul_of_pos_right U (by omega : 0 < U)
  have sCap : vol+P+fan+H+2 ≤ U^5 := by
    have five : 5 ≤ U^3 := (by decide : 5 ≤ (2:ℕ)^3).trans (Nat.pow_le_pow_left hU _)
    calc
      _ ≤ 5*U^2 := by change H ≤ U^2 at hc; omega
      _ ≤ U^3*U^2 := Nat.mul_le_mul_right _ five
      _ = _ := (pow_add U 3 2).symm
  have base : U ≤ 2^L := by
    rw [show L = Nat.clog 2 U from public_logWidth n r]
    exact Nat.le_pow_clog (by decide) _
  have logarithm : Nat.clog 2 (vol+P+fan+H+2) ≤ 5*L := by
    apply Nat.clog_le_of_le_pow
    rw [Nat.mul_comm,pow_mul]
    exact sCap.trans (Nat.pow_le_pow_left base _)
  have pack : packWidth vol P fan H ≤ W :=
    (packWidth_le _ _ _ _).trans (by change 12*_ ≤ 60*L; omega)
  obtain ⟨pf,hf,run⟩ := packWidth_fits vol P fan H
  have lift : 2^packWidth vol P fan H ≤ T := Nat.pow_le_pow_right (by decide) pack
  have ulim : U ≤ T := base.trans (Nat.pow_le_pow_right (by decide) (by change L ≤ 60*L; omega))
  have pad : W ≤ Nat.clog 2 (T+1) :=
    (Nat.lt_clog_iff_pow_lt (by decide : 1<2)).mpr (Nat.lt_succ_self T) |>.le
  have depth : Nat.clog 2 (T+vol+2) ≤ W+2 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add]
    change T+vol+2 ≤ T*4
    omega
  exact ⟨pf.trans_le lift,hf.trans_le lift,run.trans pack,he.trans ulim,hv.trans ulim,pad,by omega⟩

end Shortening.PublicCapacity

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenRowCapacity
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open Shortening Shortening.StaticRows Shortening.PublicCapacity Crossing BankJoint
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- The old site and cable rectangles survive every physical replacement. -/
theorem retained_le_sewn (s : Shape) (seeds : ℕ) : physicalRows s ≤ physicalRows (s.sew e seeds) := by
  change s.sites+s.edges ≤ siteCapacity e s.sites seeds+edgeCapacity e s.edges seeds
  rw [edgeCapacity_eq]
  unfold siteCapacity
  have cap : s.edges ≤ 3*(2*D+1)*s.edges := Nat.le_mul_of_pos_left _ (by positivity)
  omega

/-- Physical site/cable rows never disappear at the initial geodesic subdivision. -/
theorem retained_le_subdivided (s : Shape) (extra : ℕ) : physicalRows s ≤ physicalRows (s.subdivide extra) := by
  simp only [physicalRows,Shape.subdivide]
  nlinarith

/-- The parallel presentation has exactly one complete physical rectangle per child. -/
theorem parallel_physicalRows (s : Shape) (k : ℕ) : physicalRows (s.parallel k) = k*physicalRows s := by
  simp [physicalRows,Shape.parallel,Nat.mul_add]

/-- Exact number of frozen paid/main rows in a whole geometric seed directory. -/
theorem main_card (first : Fin D × Bool) (A : Type*) [Fintype A] :
    Fintype.card (Birth.Row e first A) = Fintype.card A*mainRows e first := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin,Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mainRows,Nat.cast_id]

private theorem stage_capacity (old : Shape) (seeds : ℕ) :
    old.sites ≤ physicalRows (old.sew e seeds) ∧ old.edges ≤ physicalRows (old.sew e seeds) ∧
      seeds ≤ physicalRows (old.sew e seeds) := by
  have retains := retained_le_sewn e old seeds
  have templates : 1 ≤ Fintype.card (TemplateSite e) := Fintype.card_pos
  have bound := Nat.le_mul_of_pos_right seeds templates
  change _ ≤ siteCapacity e old.sites seeds+edgeCapacity e old.edges seeds ∧
    _ ≤ siteCapacity e old.sites seeds+edgeCapacity e old.edges seeds ∧
    _ ≤ siteCapacity e old.sites seeds+edgeCapacity e old.edges seeds
  change old.sites+old.edges ≤ siteCapacity e old.sites seeds+edgeCapacity e old.edges seeds at retains
  unfold siteCapacity at *
  omega

/-- Bound both reserved row slots and payload-bit pins for the actual retained
commands, main template packets and hook commands on this physical step. -/
theorem round_cards (first : Fin D × Bool) (old : Shape) (np w seeds : ℕ) (A : Type*) [Fintype A]
    (ports : np ≤ old.sites) (arity : Fintype.card A = seeds) :
    Fintype.card (RoundRows e first A old.edges np) ≤ roundSlots e first*physicalRows (old.sew e seeds) ∧
    Fintype.card (RoundData e first A old.edges np w) ≤ roundSlots e first*physicalRows (old.sew e seeds)*w := by
  let R := physicalRows (old.sew e seeds)
  obtain ⟨site,edge,seed⟩ := stage_capacity e old seeds
  have ports' : np ≤ R := ports.trans site
  have inherit : Fintype.card (Layer.Row old.edges D np) ≤ (4*D+3)*R := by
    simp only [Layer.Row,Shortening.SeedIntervals.Band,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
      Fintype.card_option,Fintype.card_bool]
    nlinarith only [ports',Nat.mul_le_mul_right (D*2+1) edge]
  have hook : Fintype.card (InheritedHook.Row old.edges D) ≤ 2*D*R := by
    simp only [InheritedHook.Row,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    nlinarith only [Nat.mul_le_mul_right D edge]
  have main := Nat.mul_le_mul_right (mainRows e first) seed
  have data := Nat.mul_le_mul_right (Fintype.card (Output e first)) seed
  change seeds * mainRows e first ≤ R * mainRows e first at main
  change seeds * Fintype.card (Output e first) ≤ R * Fintype.card (Output e first) at data
  constructor
  · simp only [Layer.Row,InheritedHook.Row,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at inherit hook
    simp only [RoundRows,main_card,arity,Layer.Row,InheritedHook.Row,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    unfold roundSlots
    change _ ≤ _*R
    nlinarith only [inherit,hook,main]
  · simp only [RoundData,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,arity]
    have count : Fintype.card (Layer.Row old.edges D np)*9 + seeds*Fintype.card (Output e first) +
        Fintype.card (InheritedHook.Row old.edges D)*9 ≤ roundSlots e first*R := by
      unfold roundSlots
      nlinarith only [inherit,hook,data]
    apply (le_of_eq (by simp only [Layer.Row,InheritedHook.Row,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]; ring) : _ ≤ (Fintype.card (Layer.Row old.edges D np)*9 + seeds*Fintype.card (Output e first) +
      Fintype.card (InheritedHook.Row old.edges D)*9)*w).trans (Nat.mul_le_mul_right _ count)

/-- Number of endpoint, port and relay rows inserted by the actual subdivision. -/
theorem subdivision_card (s : Shape) (np extra : ℕ) (ports : np ≤ s.sites) :
    Fintype.card (Subdivision.Gates.Row s.edges np extra) ≤ 2*physicalRows (s.subdivide extra) := by
  simp only [Subdivision.Gates.Row,Subdivision.Gates.Old,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_bool,physicalRows,Shape.subdivide]
  nlinarith only [ports]

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryRectangleRange
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Crossing Shortening.PublicCapacity Shortening.PublicPopulation Cover Packing TeamScales Filter
open scoped Classical

/-- The original repeated-width grid uses one physical site per cover tile.
The number of children appears in the tree; widening the repeated bottom
channels does not allocate extra grid sites or extra grid cables. -/
theorem eventually_grid_volume (I : Type*) [Fintype I] [Nonempty I] (dirs : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r →
      let V := Fintype.card (I → Deck (CoverScale.initialDepth I r n+1))
      ((gridShape V dirs).volume V : ℝ) ≤ ((dirs:ℝ)+3)*(r*(n:ℝ)^(9/10:ℝ)) := by
  have large := ((tendsto_rpow_atTop (show 0<(9/10:ℝ) by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (CoverScale.sites I 1 : ℝ)
  filter_upwards [large] with n hbase
  intro r hr V
  change (CoverScale.sites I 1 : ℝ) ≤ (n:ℝ)^(9/10:ℝ) at hbase
  have hr' : 1≤(r:ℝ) := by exact_mod_cast hr
  have scale := (CoverScale.initial_sites I (r := r) (n := n)
    (hbase.trans (le_mul_of_one_le_left (by positivity) hr'))).2
  have hV : (V:ℝ) ≤ r*(n:ℝ)^(9/10:ℝ) := by simpa [CoverScale.sites,V,Fintype.card_fun] using scale
  have hn : 1 ≤ V := Fintype.card_pos
  have hshape : ((gridShape V dirs).volume V : ℝ) ≤ ((dirs:ℝ)+3)*V := by exact_mod_cast grid_volume hn dirs
  exact hshape.trans (mul_le_mul_of_nonneg_left hV (by positivity))

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryStoredCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankPacket.Stored

open Inherited CellSparse Word

variable {I : Type*}

private theorem shape_words_length (s : Shape) (f : ℕ → WidthExpr I) :
    (s.code f).words.length = s.tags.length := by
  cases s with
  | zero | equal | box => rfl
  | profile h r =>
    simp [Shape.code,RecordCode.words,Shape.tags,OAI.Computability.BorderVNP.Packing.BankPacket.Stored.routeTags,OAI.Computability.BorderVNP.Packing.BankPacket.portWords,OAI.Computability.BorderVNP.Packing.BankPacket.routeWords,portAt,routeAt,
      List.length_flatMap,Function.comp_def]

/-- Even an inactive or malformed slot has a linear decoded word reservation.
The inferred route count is bounded by the number of supplied address tags. -/
theorem fromTags_length_le (ts : List Kind) (pin : Fin ts.length → I) :
    (fromTags ts pin).words.length ≤ 9*(ts.length+1) := by
  rw [fromTags,shape_words_length]
  unfold decodeShape
  split
  · change 5 ≤ _; omega
  · split
    · have hc := List.count_le_length (a := Kind.bitAddress) (l := ts)
      simp [Shape.tags,OAI.Computability.BorderVNP.Packing.BankPacket.Stored.routeTags,Nat.mul_comm]
      omega
    · split <;> first | change 6 ≤ _; omega | change 9 ≤ _; omega

private theorem field_nodes (ts : List Kind) (pin : Fin ts.length → I) (j : ℕ) :
    (fieldOf ts pin j).nodes = 1 := by
  unfold fieldOf
  split <;> rfl

private theorem shape_nodes (s : Shape) (f : ℕ → WidthExpr I) (nodes : ∀ i, (f i).nodes=1) :
    ∀ e ∈ (s.code f).words, e.nodes=1 := by
  cases s <;>
    simp [Shape.code,RecordCode.words,OAI.Computability.BorderVNP.Packing.BankPacket.portWords,OAI.Computability.BorderVNP.Packing.BankPacket.routeWords,portAt,routeAt,WidthExpr.nodes,nodes]
  intro e he
  rcases he with ⟨i,rfl⟩ | rfl | ⟨i,hi⟩
  · exact nodes _
  · rfl
  · rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact nodes _

/-- Every original immutable scalar compiles to a single field or constant leaf. -/
theorem fromTags_nodes (ts : List Kind) (pin : Fin ts.length → I) :
    ∀ e ∈ (fromTags ts pin).words, e.nodes=1 :=
  shape_nodes _ _ (field_nodes ts pin)

/-- Placing the final bit and box offsets preserves the serialized row length. -/
theorem placed_words_length (r : RecordCode I) (off box : WidthExpr I) :
    (r.placed off box).words.length = r.words.length := by
  rw [RecordCode.placed_words,←markedCode_words r]
  simp only [List.length_map]

/-- Final placement uses at most one binary addition with a shared offset leaf
for each frozen scalar. This includes private-box identifiers and route ends. -/
theorem placed_fromTags_nodes (ts : List Kind) (pin : Fin ts.length → I) (off box : I) :
    ∀ e ∈ ((fromTags ts pin).placed (.field off) (.field box)).words, e.nodes≤3 := by
  rw [RecordCode.placed_words]
  rintro e he
  obtain ⟨⟨k,v⟩,hm,rfl⟩ := List.mem_map.mp he
  have mem : v ∈ (fromTags ts pin).words := by
    rw [←markedCode_words]
    exact List.mem_map_of_mem hm
  simpa only [fromTags_nodes ts pin v mem] using moved_nodes off box k v

end Packing.BankPacket.Stored

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryHistoryGateCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History

open CellSparse Packet Packing.Inherited FrozenTape Packing.BankPacket Packing.Word LiveWords SiteWords

variable {a C cap : ℕ} {R B U V E Orig : Type}

private theorem roster_sum (S : Schema R B) (L : Schema U V) (f : Slot a R U → ℕ) :
    (∑ i : Fin (roster a S L).length, f ((roster a S L).get i)) =
      (∑ j : Fin a, f (.inl j)) + f (.inr none) +
      (S.rows.map fun r => f (.inr (some (.inl r)))).sum +
      (L.rows.map fun u => f (.inr (some (.inr u)))).sum := by
  rw [←List.sum_ofFn]
  change (List.ofFn (fun i : Fin (roster a S L).length => f (roster a S L)[i.val])).sum = _
  rw [List.ofFn_getElem_eq_map]
  simp [roster,List.map_map,Function.comp_def,←List.ofFn_eq_map,List.sum_ofFn,Nat.add_assoc]

private theorem format_nodes (S : Schema R B) (L : Schema U V) (sh : ∀ r, (S.tags r).length≤cap)
    (lh : ∀ u, (L.tags u).length≤cap) (v : Slot a R U) :
    ∀ e ∈ tape (format S L sh lh v), e.nodes ≤ 3 := by
  rcases v with j | _ | r | u
  · simp [format,tape,WidthExpr.nodes]
  · simp [format,tape,WidthExpr.nodes]
  · intro e he
    simp only [format,tape,List.mem_cons,List.flatMap_singleton] at he
    rcases he with rfl | he
    · exact (by decide : 1 ≤ 3)
    · exact Stored.placed_fromTags_nodes _ _ _ _ _ he
  · intro e he
    simp only [format,tape,List.mem_cons,List.flatMap_singleton] at he
    rcases he with rfl | he
    · exact (by decide : 1 ≤ 3)
    · exact (Stored.fromTags_nodes _ _ _ he).le.trans (by decide)

private theorem sum_bound {A : Type} (rows : List A) (f g : A → ℕ) (bound : ∀ r, f r ≤ 9*(g r+1)) :
    (rows.map f).sum ≤ 9*((rows.map g).sum+rows.length) := by
  induction rows with
  | nil => simp
  | cons r rows ih => simp only [List.map_cons,List.sum_cons,List.length_cons]; have := bound r; omega

variable (S : Schema R B) (L : Schema U V) (boxes : Fin a → List (Source.Box Orig))
variable (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ u, (L.tags u).length≤cap)
variable (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E))

local notation3 (prettyPrint := false) "T" => template S L boxes sh lh priv rep

/-- Number of body scalar columns in the complete history/final roster. A
malformed reserved slot uses at most nine words per input tag plus one tag. -/
theorem recordSlots_bound :
    (T).recordSlots.length ≤ 9*(tagWords S + S.rows.length + tagWords L + L.rows.length) := by
  let cost := fun v : Slot a R U => (tape (format S L sh lh v)).length-1
  have costS (r : R) : cost (.inr (some (.inl r))) ≤ 9*((S.tags r).length+1) := by
    simpa [cost,format,tape,Stored.placed_words_length] using Stored.fromTags_length_le (S.tags r) (pin _ (sh r))
  have costL (u : U) : cost (.inr (some (.inr u))) ≤ 9*((L.tags u).length+1) := by
    simpa [cost,format,tape] using Stored.fromTags_length_le (L.tags u) (pin _ (lh u))
  have hist := sum_bound S.rows (fun r => cost (.inr (some (.inl r)))) _ costS
  have final := sum_bound L.rows (fun u => cost (.inr (some (.inr u)))) _ costL
  have zero (j : Fin a) : cost (.inl j)=0 := rfl
  rw [Template.recordSlots_sum]
  change (∑ i, cost ((roster a S L).get i)) ≤ _
  rw [roster_sum S L cost]
  simp only [zero,Finset.sum_const_zero,show cost (.inr none)=0 from rfl,Nat.zero_add]
  unfold tagWords
  omega

private theorem box_sum (m : List (Source.Box Orig) → ℕ) (zero : m []=0) :
    (∑ i, m ((T).boxes i)) = ∑ j, m (boxes j) := by
  let f : Slot a R U → ℕ := fun v => m (v.elim boxes (fun _ => []))
  change (∑ i, f ((roster a S L).get i)) = _
  rw [roster_sum S L f]
  simp [f,zero]

/-- The actual sparse public volume of the template is linear in the source
records, independently of multiplicity values and original opaque factor tables. -/
theorem publicVolume_le_source [Fintype E] :
    (T).publicVolume ≤ 64 * sourceVolume S L boxes rep := by
  let base := fun _ : Fin (roster a S L).length => Fin.last C
  have nodes (z : (T).RowPin) : (tape ((T).format z.1))[z.2].nodes ≤ 3 :=
    format_nodes S L sh lh ((roster a S L).get z.1) _ (List.getElem_mem _)
  have bound := (T).publicVolume_le base 3 nodes
  have boxn := box_sum S L boxes sh lh priv rep List.length rfl
  have boxw := box_sum S L boxes sh lh priv rep (fun xs => (boxWords xs).length) rfl
  rw [boxn,boxw] at bound
  have r := recordSlots_bound S L boxes sh lh priv rep
  have slots : (roster a S L).length = a+1+S.rows.length+L.rows.length := by simp [roster]; omega
  have report (c : Fin (C+1)) : (T).reportWordCount c = 1+((rep c).map fun row => 1+row.length).sum := rfl
  simp only [report] at bound
  unfold sourceVolume
  omega

variable {σ : Type} [Fintype σ] [Fintype E] {k w q : ℕ}

end CellPacketGeometry.History

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenBottomSeed
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Seed

open Crossing Cover DeckGrid CellSparse BottomRepeat BottomReports InheritedBank Diagonal.ExternalSew
open scoped Classical
variable {D q depth : ℕ} (n r : ℕ)
local notation "V₀" => Fin q → Deck (depth+2)
local notation "T₀" => GridHosts.tileCount q depth

attribute [local instance] publicDeckEq
variable (order : Fin (GridHosts.tileCount q depth) ≃ (Fin q → Deck (depth+2)))
variable (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

variable {qe qa : ℕ} (channels : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe) (groups : Fin (GridHosts.tileCount q depth) ↪ Fin qa) (copies : ℕ)
local notation "G₀" => layout n r order position



private theorem attached_card (c : V₀) : Fintype.card (Attached G₀ c) = 1 :=
  Fintype.card_eq_one_iff.mpr ⟨⟨order.symm c,order.apply_symm_apply _⟩,fun j => Subtype.ext
    (order.injective (j.property.trans (order.apply_symm_apply c).symm))⟩

/-- Exactly one record for the box, one for the grouped port, and one per
distinct incident directed channel. -/
theorem rows_length (c : V₀) :
    (rows n r order position channels groups copies c).length = 2+Fintype.card (Incident G₀ c) := by
  have ha := attached_card n r order position c
  simp only [rows,List.length_cons,ties_length,Row,Fintype.card_sum,ha]
  omega

/-- At most two incident records per direction; coincident endpoints share
one row of the real grid. -/
theorem rows_length_le (c : V₀) :
    (rows n r order position channels groups copies c).length ≤ 2+2*Fintype.card (Direction q) := by
  rw [rows_length]
  exact Nat.add_le_add_left (GridPadding.cayley_ends (step q (depth+2)) c) 2

/-- Exact scalar field count of an arbitrary stored birth row, including its opcode. -/
theorem row_fields (c : V₀) (u : Record) (hu : u ∈ rows n r order position channels groups copies c) :
    (marked u).length = 5 ∨ (marked u).length = 9 := by
  rcases List.mem_cons.mp hu with rfl | h
  · exact Or.inl rfl
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
    exact Or.inr rfl

local notation "rs₀" => rows n r order position channels groups copies


/-- Total number of real frozen birth records across the grid, including any
explicit disabled reservations supplied by the caller. -/
theorem row_slots (holes : ℕ) : Fintype.card (Bottom.Row rs₀ holes) ≤
    T₀*(2+2*Fintype.card (Direction q))+holes := by
  rw [Bottom.card_rows]
  apply Nat.add_le_add_right
  apply (Finset.sum_le_sum (fun c _ => rows_length_le n r order position channels groups copies c)).trans_eq
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id]

/-- The frozen scalar-bit directory stores at most nine words per real row.
Disabled reservations contribute no payload bits, for any width. -/
theorem payload_slots (holes width : ℕ) : Fintype.card (Bottom.Payload rs₀ holes width) ≤
    T₀*(2+2*Fintype.card (Direction q))*9*width := by
  rw [Bottom.card_payload]
  apply Nat.mul_le_mul_right
  rw [Fintype.sum_sum_type]
  simp only [Bottom.fields, List.length_nil,Finset.sum_const_zero,Nat.add_zero]
  have hh := Finset.sum_le_sum (s := Finset.univ)
    (fun (a : Σ c, Fin (rs₀ c).length) _ => show (marked (rs₀ a.1)[a.2.val]).length ≤ 9 from by
      have h := row_fields n r order position channels groups copies a.1 _ (List.getElem_mem a.2.isLt)
      omega)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id] at hh
  apply hh.trans
  apply Nat.mul_le_mul_right
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  simpa only [Bottom.card_rows,Nat.add_zero] using row_slots n r order position channels groups copies 0

end Packing.Inherited.FrozenTape.Seed

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse Cover GridPlacement BottomReports BottomGridBank Inherited Inherited.FrozenTape
open Diagonal.ExternalSew ParseBatch ParseBatchVerifier Prewire TeamContraction VPVNP VPVNP.ParseGrammar
open scoped Classical
variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {s m p qe qa : ℕ} (sites : (W.routedFine position).Site ↪ Fin s) (edges : (W.routedFine position).Edge ↪ Fin m)
    (ports : (Fin r × Fin (publicWidth G)) ↪ Fin p) (channels : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groups : Fin (GridHosts.tileCount q depth) ↪ Fin qa) (copies : ℕ)





end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedTerminalEmitterCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.TerminalCells

open Cover Cover.AddressCircuit Crossing Packing Packing.CellAddressCircuit Packing.RoutingOutputs
open Diagonal.ExternalSew Diagonal.ExternalSew.FieldExport VPVNP.VerifierNetwork GeometryFrameEncoding

variable {I X Y Move : Type} [Fintype I] [Fintype X] [Fintype Y] [Fintype Move]
    {q d V E C b w L R n J o v reserve : ℕ} (enum : Fin q ≃ I) (number : (I → Deck (d+1)) ≃ Fin C)
    (cf : C ≤ 2^b)

/-- The actual interpreter output-word count includes the cable triples,
placement pairs, private-size views, immutable controls, and remaining
packet words. Its routing contribution is bounded by the same rectangle. -/
theorem output_count {s m n C J A v o R : ℕ}
    (rows : 1+CellAddressCircuit.count s m n C+J+A ≤ R) :
    3*m+(RoutingOutputs.count m C J A+((C+(J+C))+(v+o))) ≤ 3*R+v+o := by
  unfold CellAddressCircuit.count at rows
  unfold RoutingOutputs.count
  omega

/-- The actual quaternion-word key and both pointer widths are polylogarithmic
in the selected team parameters, even when most reserved site rows are vacant. -/
theorem sorting_width (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] {r n R d : ℕ} (hr : 1≤r) (hn : 1≤n)
    (tiles : Fintype.card (I → Deck (d+1)) ≤ R) (space : R ≤ r*n) :
    let H := TeamScales.logWidth r n
    let K := (360*Fintype.card I+60)*H
    keyWidth (Fintype.card I) (d+1) ≤ K ∧ 60*H ≤ K ∧ Nat.clog 2 R ≤ K := by
  classical
  intro H K
  have budget : Nat.clog 2 R ≤ H := by
    change Nat.clog 2 R ≤ TeamScales.logWidth r n
    rw [Shortening.PublicCapacity.public_logWidth]
    exact Nat.clog_mono_right 2 (space.trans (by nlinarith only [Nat.zero_le (r*n)]))
  have hH : 1≤H := by
    change 1 ≤ TeamScales.logWidth r n
    rw [Shortening.PublicCapacity.public_logWidth]
    exact (by decide : 1≤Nat.clog 2 2).trans (Nat.clog_mono_right 2 (by nlinarith [Nat.mul_le_mul hr hn]))
  have hdepth := Shortening.PublicPopulation.depth_le_clog_tiles I (d+1)
  have hsort := (Nat.clog_mono_right 2 tiles).trans budget
  have hd : d+2 ≤ 4*H := by omega
  have hkey := Nat.mul_le_mul_left (90*Fintype.card I) hd
  have eq : keyWidth (Fintype.card I) (d+1) = 90*Fintype.card I*(d+2) := by
    dsimp [keyWidth,Cover.AddressCircuit.width]; ring
  have base : 60*H ≤ K := Nat.mul_le_mul_right _ (Nat.le_add_left ..)
  have tail : H ≤ 60*H := Nat.le_mul_of_pos_left H (by decide)
  refine ⟨?_,base,budget.trans (tail.trans base)⟩
  rw [eq]
  exact hkey.trans (by dsimp only [K]; rw [Nat.add_mul]; nlinarith only [Nat.zero_le H])

end PackedHistoryCircuit.TerminalCells

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedRoutingWorkspace
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open Filter TeamScales Packing RoutingOutputs
open GeometryAdviceRate (packetWords)

/-- Uniform room for the real directory and geometry, including a verifier
whose occupied slots use just one live field. -/
theorem eventually_cover_workspace_fields (I : Type) [Fintype I] [Nonempty I]
    {α τ : ℝ} (ha : 0 < α) (ha' : α < 1/1000) (ht : 0 < τ) (hts : τ < α/100)
    {K : ℕ} (hK : 1 ≤ K) (fan : τ*Real.logb 2 K ≤ α) :
    ∀ᶠ n : ℕ in atTop, ∀ (r header copied w slots u k o b : ℕ) (D : Directory.Layout),
      0 < r → 0 < slots → r*literal α n ≤ slots → slots ≤ r*n →
      let N := teams α τ K n
      let V := CoverScale.sites I (CoverScale.initialDepth I r n)
      let arena : StartupArena := ⟨N,r,literal α n,link (τ/5) N n,header,copied⟩
      D.teams = N → D.processors = r → D.entries = K^epochs τ n*V → D.fields ≤ 2 →
      D.block = blockWidth slots V → D.literal = literal α n →
      header ≤ r*arena.link → copied ≤ r*block (τ/5) n → logWidth r n ≤ w → 1 ≤ b → 1 ≤ w →
      packetWords k u o b*w ≤ r*width n (95/100:ℝ) →
      let fresh := arena.next+7*D.candidates
      let stop := GeometryAdvice.Allocation.stop fresh u k o b w
      arena.frame+112 ≤ arena.next ∧ stop ≤ 2*r*n ∧ stop < 2^w := by
  have base := eventually_cover_workspace I ha ha' ht hts hK fan 1 (by decide)
  have arenas := StartupArena.eventually_fits (by linarith : 0<τ/5) (by linarith : τ/5≤α)
  filter_upwards [base,arenas,eventually_many_teams ha τ hK 3] with n cut asize three
  intro r header copied w slots u k o b D hr hs litSlots slotCap N V arena nt nr ne nf nb nl hH hC hw hb hw' cap fresh stop
  let two := { D with fields := 2 }
  have x := cut r header copied w slots u k o b two hr hs litSlots slotCap nt nr ne rfl nb nl hH hC hw hb hw' cap
  let top := GeometryAdvice.Allocation.stop (arena.next+7*two.candidates) u k o b w
  change arena.frame+112 ≤ arena.next ∧ _ ∧ 1*(top-arena.next) ≤ r*n ∧ top < 2^w at x
  have counts : D.candidates ≤ two.candidates := by
    change 2*D.entries+D.teams*D.processors*D.fields*(D.literal/D.block+2) ≤
      2*D.entries+D.teams*D.processors*2*(D.literal/D.block+2)
    gcongr
  have le : stop ≤ top := by
    dsimp only [stop,top,GeometryAdvice.Allocation.stop,GeometryAdvice.Allocation.packed,GeometryAdvice.Allocation.dense,
      GeometryAdvice.Allocation.dest,GeometryAdvice.Allocation.temp,fresh]
    omega
  have arenaRoom := (asize r N header copied w hr three hH hC hw).1
  change arena.next < r*n at arenaRoom
  have diff := x.2.2.1
  rw [one_mul] at diff
  exact ⟨x.1,by rw [Nat.mul_assoc]; omega,le.trans_lt x.2.2.2⟩

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSelectedScheduleRanges
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover Cover.AddressCircuit Epoch Packing Shortening PublicCapacity Diagonal TeamScales Filter
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- The actual relative bin cardinal at every tile fits the fixed source maximum. -/
theorem seeds_le (start : ℕ) (levels : ∀ (t : ℕ) (j : Fin S.rounds), stageLevel S start t (j.val+1)+1 ≤ start+1)
    (t j : ℕ) : seedCount S start t j ≤ CoverScale.sites (Cube D) start * bins S := by
  by_cases h : j<S.rounds
  · simp only [seedCount,dite_eq_left h]
    exact Nat.mul_le_mul (tiles_mono (Cube D) (levels t ⟨j,h⟩)) (Finset.le_sup (f := fun i => Fintype.card (S.source.pattern i).bins.Bin) (Finset.mem_univ (⟨j,h⟩ : Fin S.rounds)))
  · simp [seedCount,h]

/-- The complete selector range holds at every internal node of every epoch
for all sufficiently large lengths, uniformly over the processor count. -/
theorem eventually_ranges {a x : ℕ} (s : EpochScales S a x) (den cut : Fin S.rounds → ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r →
      let start := CoverScale.initialDepth (Cube D) r n
      (∀ t j, seedCount S start t j ≤ CoverScale.sites (Cube D) start * bins S) ∧
      ∀ t < epochs s.τ n, ∀ j : Fin S.rounds, Ranges S r n start t j (den j) (cut j) := by
  let word := fun i => (S.source.pattern i).word
  let lim := Finset.univ.sup fun i => cut i + (S.source.pattern i).floor + 2*word i + 2
  let dirs := Fintype.card (DeckGrid.Direction (Fintype.card (Cube D)))
  have ht : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have cover := s.rate (epochCoverLoss_pos S) (epochGrowth_bounds S x).2.2.1
  have cover' : (s.τ:ℝ)*Real.logb 2 ((CoverScale.factor (Cube D):ℝ)^S.drop) ≤ (s.α:ℝ)/10 := by
    simpa only [epochCoverLoss,Nat.cast_pow] using cover
  have small : (s.α:ℝ)/10 < 9/10 := by linarith [s.alpha_small]
  have stages := eventually_schedule_levels word S.last (Cube D) lim ht.le cover' small
  have rowRate := s.rate (epochFactor_pos e S.positiveFanIn S.rounds (interiors S) (bins S))
    (epochGrowth_bounds S x).2.2.2.2.1
  let A : ℝ := dirs+3
  have rowNames := eventually_row_names e S.positiveFanIn S.rounds (interiors S) (bins S)
    s.alpha_small ht.le rowRate A
  have large := ((tendsto_rpow_atTop (show 0 < (9/10 : ℝ) by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (CoverScale.sites (Cube D) 1 : ℝ)
  filter_upwards [stages,rowNames,large,eventually_ge_atTop 1,
    eventually_ge_atTop (Finset.univ.sup den),eventually_ge_atTop (bins S),
    eventually_ge_atTop (DirectoryCircuit.widthMultiplier e),eventually_ge_atTop S.fanIn,
    eventually_ge_atTop (sewFactor e (bins S))] with n stage rows base hn hden hbins hmul hk hsew
  intro r hr start
  let V := CoverScale.sites (Cube D) start
  obtain ⟨shallow,depth⟩ := stage r hr
  have tile (t : ℕ) (j : Fin S.rounds) : CoverScale.sites (Cube D) (stageLevel S start t (j.val+1)) ≤ V :=
    tiles_mono (Cube D) (shallow t j)
  have hs := seeds_le S start shallow
  refine ⟨hs,fun t ht' j => ?_⟩
  let lev := stageLevel S start t (j.val+1)
  let sub := (before S start t j).parallel S.fanIn
  let U := 2*n*r
  let L := logWidth r n
  have hu : 2 ≤ U := by dsimp [U]; nlinarith [Nat.mul_le_mul hn hr]
  have hnu : n ≤ U := by dsimp [U]; nlinarith [Nat.mul_le_mul_left n hr]
  have hl : 1 ≤ L := by
    rw [show L = Nat.clog 2 U from public_logWidth n r]
    exact (by decide : 1 ≤ Nat.clog 2 2).trans (Nat.clog_mono_right 2 hu)
  have hnR : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  change (CoverScale.sites (Cube D) 1 : ℝ) ≤ (n:ℝ)^(9/10:ℝ) at base
  have scale := (CoverScale.initial_sites (Cube D) (r := r) (n := n)
    (base.trans (le_mul_of_one_le_left (by positivity) hnR))).2
  have initCap : ((bottom (D := D) start).volume V:ℝ) ≤ A*(r*(n:ℝ)^(9/10:ℝ)) := by
    have ini : ((bottom (D := D) start).volume V:ℝ) ≤ (dirs+3:ℝ)*V := by
      exact_mod_cast grid_volume (Fintype.card_pos : 1 ≤ V) dirs
    exact ini.trans (mul_le_mul_of_nonneg_left scale (by positivity))
  have rc : sub.volume V ≤ r*n := rows r V (seedCount S start) (bottom (D := D) start) hs initCap t ht' j.val j.isLt
  have rU : r*n ≤ U := by dsimp [U]; nlinarith
  have oldCap : sub.sites+sub.edges+V+1 ≤ U := (show sub.volume V ≤ U from rc.trans rU)
  have dcap := (Finset.le_sup (f := den) (Finset.mem_univ j)).trans (hden.trans hnu)
  let vol := CoverScale.sites (Cube D) lev
  have vcap := tile t j
  change vol ≤ V at vcap
  obtain ⟨dfit,_,run,edge,site,pad,log⟩ := selector_word_ranges n r vol (den j) S.fanIn (U^2)
    sub.edges sub.sites hn hr (by omega) dcap (hk.trans hnu) le_rfl (by omega) (by omega)
  have uPow : U ≤ 2^L := by rw [show L = Nat.clog 2 U from public_logWidth n r]; exact Nat.le_pow_clog (by decide) _
  have big : U^5 ≤ 2^(60*L) := by
    calc
      _ ≤ (2^L)^5 := Nat.pow_le_pow_left uPow _
      _ ≤ _ := by rw [←pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have score : DirectoryCircuit.widthMultiplier e * (S.fanIn*U^2)+1 ≤ 2^(60*L) := by
    have u4 : DirectoryCircuit.widthMultiplier e*(S.fanIn*U^2) ≤ U*(U*U^2) :=
      Nat.mul_le_mul (hmul.trans hnu) (Nat.mul_le_mul_right _ (hk.trans hnu))
    have inc : U^4+1 ≤ U^5 := by
      rw [show U^5=U^4*U by ring]
      have z := Nat.mul_le_mul_left (U^4) hu
      have p := Nat.one_le_pow 4 U (by omega)
      omega
    exact (Nat.succ_le_succ (u4.trans_eq (by ring))).trans (inc.trans big)
  have μ : 1 ≤ DirectoryCircuit.widthMultiplier e := by unfold DirectoryCircuit.widthMultiplier; omega
  have packed : S.fanIn*U^2 < 2^(60*L) := lt_of_lt_of_le
    (Nat.lt_succ_of_le (Nat.le_mul_of_pos_left _ μ)) score
  have successor := successorPointers_fit e sub V (seedCount S start t j) (bins S) r n hn hr rc (hs t j) hsew
  have lift : 2^(3*L) ≤ 2^(60*L) := Nat.pow_le_pow_right (by decide) (by omega)
  have square : U*U ≤ U^5 := by rw [←sq]; exact Nat.pow_le_pow_right (by omega) (by decide : 2≤5)
  have seedFit : seedCount S start t j ≤ 2^(60*L) := (hs t j).trans
    ((Nat.mul_le_mul (by omega : V ≤ U) (hbins.trans hnu)).trans (square.trans big))
  change Nat.clog 2 (2^(60*L)+vol+2)+1 ≤ 60*L+3 at log
  have log63 := log.trans (by omega : 60*L+3 ≤ 63*L)
  have link := Adaptive.Levels.step word (terminalDepth word S.last start t) S.last j
  change stageLevel S start t j.val + 1 = lev+1+2*word j at link
  have step : stageLevel S start t j.val = lev+2*word j := by omega
  obtain ⟨d,hd,dl,hcut,_⟩ := depth t ht' j
  change d+2*word j = lev+1 at dl
  have floor := Finset.le_sup (f := fun i => cut i+(S.source.pattern i).floor+2*word i+2) (Finset.mem_univ j)
  change lim ≤ d+2*word j+2*word j at hcut
  change cut j+(S.source.pattern j).floor+2*word j+2 ≤ lim at floor
  exact ⟨⟨d,hd,dl.symm,by omega,by omega⟩,step,⟨dfit,packed,run,site,edge,seedFit,
    successor.1.trans lift,successor.2.trans lift,Nat.clog_le_of_le_pow score,pad,log63⟩,vcap⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSelectedEpochOffset
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover Epoch Shortening PublicCapacity Packing Diagonal Filter TeamScales
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- The actual rounded initial depth permits all outer enriched epochs and
bounds the bottom grid volume uniformly in r. -/
theorem eventually_offsets {a x : ℕ} (s : EpochScales S a x) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r →
      let start := CoverScale.initialDepth (Cube D) r n
      S.floor+1+S.drop*epochs s.τ n ≤ start ∧
        (CoverScale.sites (Cube D) start:ℝ) ≤ r*(n:ℝ)^(9/10:ℝ) := by
  have τ : 0 ≤ (s.τ:ℝ) := by exact_mod_cast s.tau_pos.le
  have cov := s.rate (epochCoverLoss_pos S) (epochGrowth_bounds S x).2.2.1
  have rate : (s.τ:ℝ)*Real.logb 2 ((CoverScale.factor (Cube D):ℝ)^S.drop) ≤ (s.α:ℝ)/10 := by
    simpa only [epochCoverLoss,Nat.cast_pow] using cov
  filter_upwards [CoverScale.eventually_depths (Cube D) S.drop S.floor τ rate (by linarith [s.alpha_small])]
    with n room
  intro r hr start
  obtain ⟨floor,eq,_,vol,_⟩ := room r hr
  exact ⟨(Nat.add_le_add_right floor _).trans_eq eq,vol⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenHistoryCapacity
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity Diagonal
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : PackedHistoryCircuit.Normalized.SiteSchedule e)

omit [NeZero D] in
private theorem combine_sites {fan extra : ℕ} (seeds : ℕ → ℕ) (s : Shape) (j : ℕ) :
    fan^j*s.sites ≤ (combineRows e fan seeds (s.subdivide extra) j).sites := by
  induction j with
  | zero => simp [combineRows,Shape.subdivide]
  | succ j ih =>
    change fan^(j+1)*s.sites ≤ fan*(combineRows e fan seeds (s.subdivide extra) j).sites+_
    rw [pow_succ',Nat.mul_assoc]
    exact (Nat.mul_le_mul_left fan ih).trans (Nat.le_add_right _ _)

/-- Distinct grouped ports fit the true old site rectangle, also at its outer boundary. -/
theorem ports_fit (start : ℕ) :
    (∀ t, (S.fanIn^S.rounds)^t*CoverScale.sites (Cube D) start ≤ (boundary S start t).sites) ∧
    ∀ t j, portSlots S start t j ≤ (before S start t j).sites := by
  have outer (t : ℕ) : (S.fanIn^S.rounds)^t*CoverScale.sites (Cube D) start ≤ (boundary S start t).sites := by
    induction t with
    | zero => simp [boundary,epochRows,bottom,gridShape]
    | succ t ih =>
      rw [pow_succ',Nat.mul_assoc]
      exact (Nat.mul_le_mul_left _ ih).trans (combine_sites (e := e) _ _ S.rounds)
  exact ⟨outer,fun t j => (Nat.mul_le_mul_left _ (outer t)).trans (combine_sites (e := e) _ _ j)⟩

private theorem combined_le {start t : ℕ} (initial C A : ℕ) (fresh : ℕ → ℕ)
    (hi : initial ≤ A*physicalRows (before S start t 0))
    (hf : ∀ j, fresh j ≤ C*physicalRows (before S start t (j+1))) (j : ℕ) :
    combineSlots S.fanIn fresh initial j ≤ (A+j*C)*physicalRows (before S start t j) := by
  induction j with
  | zero => simpa [combineSlots] using hi
  | succ j ih =>
    have step : S.fanIn*physicalRows (before S start t j) ≤ physicalRows (before S start t (j+1)) := by
      rw [before_next,←parallel_physicalRows]
      exact retained_le_sewn e _ _
    change S.fanIn*combineSlots S.fanIn fresh initial j+fresh j ≤ _
    apply (Nat.add_le_add (Nat.mul_le_mul_left _ ih) (hf j)).trans
    calc
      _ = (A+j*C)*(S.fanIn*physicalRows (before S start t j))+C*physicalRows (before S start t (j+1)) := by ring
      _ ≤ (A+j*C)*physicalRows (before S start t (j+1))+C*physicalRows (before S start t (j+1)) :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ step) _
      _ = _ := by ring

/-- Both real frozen row slots and their immutable public scalar pins obey this
recurrence. Its bound holds at every child rectangle before carrying the old
tape, and on the terminal state after the last epoch. -/
theorem historySlots_le (start base C : ℕ) (sub : ℕ → ℕ) (fresh : ℕ → ℕ → ℕ)
    (hb : base ≤ C*physicalRows (boundary S start 0))
    (hsub : ∀ t, sub t ≤ C*physicalRows (before S start t 0))
    (hf : ∀ t j, fresh t j ≤ C*physicalRows (before S start t (j+1))) :
    let old := epochSlots S.fanIn S.rounds sub fresh base
    (∀ t, old t ≤ ((t*(S.rounds+1)+1)*C)*physicalRows (boundary S start t)) ∧
    ∀ t j, combineSlots S.fanIn (fresh t) (old t+sub t) j ≤
      ((t*(S.rounds+1)+j+2)*C)*physicalRows (before S start t j) := by
  intro old
  have one (t : ℕ) (bound : old t ≤ ((t*(S.rounds+1)+1)*C)*physicalRows (boundary S start t)) (j : ℕ) :
      combineSlots S.fanIn (fresh t) (old t+sub t) j ≤ ((t*(S.rounds+1)+j+2)*C)*physicalRows (before S start t j) := by
    have startSize : physicalRows (boundary S start t) ≤ physicalRows (before S start t 0) :=
      retained_le_subdivided _ _
    have initial : old t+sub t ≤ ((t*(S.rounds+1)+2)*C)*physicalRows (before S start t 0) := by
      calc
        _ ≤ ((t*(S.rounds+1)+1)*C)*physicalRows (before S start t 0)+C*physicalRows (before S start t 0) :=
          Nat.add_le_add (bound.trans (Nat.mul_le_mul_left _ startSize)) (hsub t)
        _ = _ := by ring
    exact (combined_le S (old t+sub t) C _ (fresh t) initial (hf t) j).trans_eq (by ring)
  have all (t : ℕ) : old t ≤ ((t*(S.rounds+1)+1)*C)*physicalRows (boundary S start t) := by
    induction t with
    | zero => simpa only [old,epochSlots,Nat.zero_mul,Nat.zero_add,Nat.one_mul] using hb
    | succ t ih =>
      exact (one t ih S.rounds).trans_eq (by change _ = _*physicalRows (before S start t S.rounds); ring)
  exact ⟨all,fun t => one t (all t)⟩

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedTerminalRoutingCapacity
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover BorderVNP.Epoch Packing Shortening PublicCapacity Diagonal TeamScales Filter
open scoped Classical

/-- The three occurrences of an old edge come from the cable table and
its two ends. Four slots per team/tile bound the grouped exterior widths. -/
theorem routingRows_le (s : Shape) {C tiles original live : ℕ}
    (cells : C ≤ tiles) (bundles : original ≤ live) :
    routingRows s C original live ≤ 3*s.volume tiles+15*live := by
  unfold routingRows CellAddressCircuit.count Shape.volume; omega

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- Uniform bound on the actual final arrays of the selected geometric schedule.
It includes empty cells, old cable holes, exterior holes, and the one-copy
private description rows behind the final receiving blocks. -/
theorem eventually_routing_rows {a x : ℕ} (scale : EpochScales S a x) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r →
      let start := CoverScale.initialDepth (Cube D) r n
      let tiles := CoverScale.sites (Cube D) start
      let T := epochs scale.τ n
      let fan := S.fanIn^S.rounds
      let live := teams scale.α scale.τ fan n*tiles
      ∀ C ≤ tiles, (routingRows (boundary S start T) C (fan^T*tiles) live : ℝ) ≤ r*(n:ℝ)^(91/100:ℝ) := by
  let dirs := Fintype.card (DeckGrid.Direction (Fintype.card (Cube D)))
  let A : ℝ := dirs+3
  let g := PublicCapacity.epochFactor e S.fanIn S.rounds (interiors S) (bins S)
  have hg : 1 ≤ g := epochFactor_pos e S.positiveFanIn _ _ _
  have ht : 0 ≤ (scale.τ:ℝ) := by exact_mod_cast scale.tau_pos.le
  have hα : 0 ≤ (scale.α:ℝ) := by exact_mod_cast scale.alpha_pos.le
  have rate := scale.rate hg (epochGrowth_bounds S x).2.2.2.2.1
  have fan := epochCopies_pos S
  have copies := scale.rate fan (epochGrowth_bounds S x).2.1
  have gap := eventually_rpow_gap (show 2*(scale.α:ℝ)+(9/10:ℝ)<91/100 by linarith [scale.alpha_small]) (18*A)
  filter_upwards [eventually_grid_volume (Cube D) dirs,eventually_ranges S scale (fun _ => 0) (fun _ => 0),
    gap,eventually_ge_atTop 1] with n initial range absorb hn
  intro r hr start tiles T f live C hC
  let bot := bottom (D:=D) start
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have pos := zero_lt_one.trans_le hn'
  have low : (bot.volume tiles : ℝ) ≤ A*(r*(n:ℝ)^(9/10:ℝ)) := initial r hr
  have tileCap : (tiles:ℝ) ≤ A*(r*(n:ℝ)^(9/10:ℝ)) := by
    apply le_trans _ low; exact_mod_cast (show tiles ≤ bot.volume tiles by unfold Shape.volume; omega)
  have hrow := epochRows_le e S.positiveFanIn S.rounds (interiors S) tiles (bins S)
    (seedCount S start) (range r hr).1 bot T
  have grow : ((g^T:ℕ):ℝ) ≤ (n:ℝ)^(2*(scale.α:ℝ)) := by
    push_cast
    apply (epoch_growth_le (by exact_mod_cast hg : 1 ≤ (g:ℝ)) hn ht rate).trans
    exact Real.rpow_le_rpow_of_exponent_le hn' (by linarith)
  have ts : (teams scale.α scale.τ f n:ℝ) ≤ (n:ℝ)^(2*(scale.α:ℝ)) :=
    teams_le fan hn ht (copies.trans (by linarith))
  have atLeast : 1 ≤ width n scale.α := Nat.le_floor (by simpa using Real.one_le_rpow hn' hα)
  have count : f^T*tiles ≤ live := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ atLeast)
  have raw := routingRows_le (boundary S start T) hC count
  have bc : ((boundary S start T).volume tiles:ℝ) ≤ ((g^T:ℕ):ℝ)*bot.volume tiles := by exact_mod_cast hrow
  calc
    _ ≤ 3*((boundary S start T).volume tiles:ℝ)+15*(live:ℝ) := by exact_mod_cast raw
    _ ≤ 3*((n:ℝ)^(2*(scale.α:ℝ))*(A*(r*(n:ℝ)^(9/10:ℝ))))+
        15*((n:ℝ)^(2*(scale.α:ℝ))*(A*(r*(n:ℝ)^(9/10:ℝ)))) := by
      apply add_le_add (mul_le_mul_of_nonneg_left (bc.trans (mul_le_mul grow low (by positivity) (by positivity))) (by norm_num))
      dsimp only [live]; push_cast
      exact mul_le_mul_of_nonneg_left (mul_le_mul ts tileCap (by positivity) (by positivity)) (by norm_num)
    _ = r*(18*A*(n:ℝ)^(2*(scale.α:ℝ)+(9/10:ℝ))) := by rw [Real.rpow_add pos]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left absorb (by positivity)

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalJointSchedule
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing Packing PackedHistoryCircuit.Normalized Cover Epoch TeamScales

universe u v

variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}

variable {S : SiteSchedule e} {a extra : ℕ} {s : EpochScales S a extra} {E d Q A B j : ℕ}

/-- The source multiplicity and all machine widths agree on every positive input. -/
theorem JointSchedule.sizes (b : JointSchedule.{u} s E d Q A B j) {n : ℕ} (hn : 1 ≤ n) :
    let R := teams s.α s.τ (epochCopies S) n
    let w := logWidth (stretch b.ρ n) n^(E+1)
    b.physical.teamsPred n+1 = R ∧ b.physical.link n = link ((s.τ:ℝ)/5) R n ∧
    b.physical.word n = w ∧ b.physical.tally n = w ∧ b.physical.multBits n = w := by
  refine ⟨?_,rfl,rfl,rfl,rfl⟩
  apply physicalSchedule_teams
  · exact_mod_cast s.alpha_pos.le
  · exact hn

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFinalReportSpare
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.FinalReports.Spare

open Crossing CellAddresses CellAddressViews CellAddressPhysical CellAddressCircuit ParseBatchSort
  VPVNP.VerifierNetwork CellPacketGeometry CellPacketGeometry.LiveWords CellPacketGeometry.SiteWords
  Inherited Inherited.FrozenTape CellSparse.Packet DiagonalTallyCellReports
open Diagonal.ExternalSew.FieldExport (constants constants_eval constants_size)

open scoped Classical

variable {a s m n C g digits w : ℕ} {E I Orig : Type}

variable {σ : Type*} [Fintype σ] [Fintype E]

variable {cap d t : ℕ} {R B U V : Type} (S : Schema R B) (L : Schema U V) (boxes : Fin a → List (Source.Box Orig))
    (sh : ∀ r, (S.tags r).length ≤ cap) (lh : ∀ r, (L.tags r).length ≤ cap)
    (x : Pins R B d → Bool) (y : Pins U V t → Bool) (cells : Fin a → Fin C) (off box : Fin a → ℕ)

omit [Fintype E] in
/-- Total report words, with each actual row prefix, every real cell prefix,
and the one empty skipped-cell prefix. -/
theorem reportWords_sum :
    (∑ c : Fin (C+1), (1+((reports (g := g) (digits := digits) (E := E) c).map (fun r => 1+r.length)).sum)) =
      C*(1+g*(1+digits))+1 := by
  rw [Fin.sum_univ_castSucc]
  simp [reports,countPins,List.map_ofFn,Function.comp_def]

/-- Exact static source volume for the full native template, including the
extra operand and the skipped owner's one report word. -/
theorem sourceVolume_eq :
    History.sourceVolume S L boxes (reports (C := C) (g := g) (digits := digits) (E := E)) =
      1+a+C+S.rows.length+History.tagWords S+L.rows.length+History.tagWords L+
      (C+C*g*digits+1+Fintype.card E)+(∑ i, (boxes i).length)+
      (∑ i, (CellPacketGeometry.SiteWords.boxWords (boxes i)).length)+(C*(1+g*(1+digits))+1) := by
  rw [History.sourceVolume,reportWords_sum]
  simp only [Field,Pin,Fintype.card_sum,Fintype.card_option,Fintype.card_prod,Fintype.card_fin]
  ring

variable {D d₀ k : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
  (cell : N.Site → Fin C) (state : N.Site → Site)
  (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
  (F : Fields s m n C d₀ k w σ) (z : σ → Bool) (h : Represents N cell (fun v => (state v).size) siteID edgeID portID F z)
  (fit : ∀ c, guessedSize N cell c + siteSize N cell c (fun v => (state v).size) + suppliedSize N cell c < 2^w)
  (rest : Frame σ (E × Fin w))


end Packing.FinalReports.Spare

namespace CellPacketGeometry.History.Native

open Packing.FinalReports

end CellPacketGeometry.History.Native

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalRouteHeaderCapacity
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing PackedHistoryCircuit.Normalized Filter

variable {D m a extra : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m} {S : SiteSchedule e}

/-- The chosen epoch exponents simultaneously bound the emitted headers and
guarantee that the actual data and shared incidences fit all native links. -/
theorem EpochScales.eventually_routed_headers (s : EpochScales S (a+1) extra) :
    ∀ᶠ n : ℕ in atTop, Cube.RouteRecords.HeaderFitsAt s.α a n ∧ Cube.RouteRecords.FitsLinksAt s.α ((s.τ:ℝ)/5) n := by
  have ha : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have ht : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  exact (Cube.RouteRecords.eventually_emitted_headers a ha (by linarith [s.alpha_small])).and
    (Cube.RouteRecords.eventually_leg_capacity_of_incidence (by positivity) (by linarith [s.tau_small]) (by linarith [s.tau_small,s.alpha_small]))

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalJointLength
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing Cover Epoch Packing PackedHistoryCircuit.Normalized TeamScales
open VPVNP MvPolynomial Branch

universe u v

variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}
variable {S : SiteSchedule e} {a extra : ℕ} {s : EpochScales S a extra} {E d Q A B j : ℕ}

theorem JointSchedule.eventually_lengths (b : JointSchedule.{u} s E d Q A B j) (cut : ℕ) :
    ∀ᶠ n : ℕ in atTop, LengthBudget b cut n := by
  have α0 : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have τ0 : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have cov := s.rate (epochCoverLoss_pos S) (epochGrowth_bounds S extra).2.2.1
  have he : (s.τ:ℝ)*Real.logb 2 ((CoverScale.factor (Cube D):ℝ)^S.drop) ≤ (s.α:ℝ)/10 := by
    simpa only [epochCoverLoss,Nat.cast_pow] using cov
  have small : (s.α:ℝ)/10 < 9/10 := by linarith [s.alpha_small]
  have cover := CoverScale.eventually_depths (Cube D) S.drop S.floor τ0.le he small
  have seeds := Shortening.PublicCapacity.eventually_schedule_levels (fun i => (S.source.pattern i).word) S.last
    (Cube D) cut τ0.le he small
  filter_upwards [ParseBatchVerifier.eventually_replication b.sigma_pos b.sigma_rho,
    ParseBatchVerifier.eventually_parse_volume (b.sigma_pos.trans b.sigma_rho) b.parse_gap,
    eventually_many_teams α0 (s.τ:ℝ) (epochCopies_pos S) 3,cover,seeds,
    b.machine.packet.stretched b.rho_omega.le,b.machine.log.stretched b.rho_omega.le,
    eventually_ge_atTop 1] with n rep parse many sites ranges packet logs hn
  let r := stretch b.ρ n
  let start := CoverScale.initialDepth (Cube D) r n
  have hc := sites r (stretch_one ..)
  refine ⟨rep,parse,?_,hc,?_,ranges r (stretch_one ..),packet,logs⟩
  · rw [(b.sizes hn).1]
    exact ⟨many,teams_le (epochCopies_pos S) hn τ0.le s.copy_rate⟩
  · change ∀ t < epochs s.τ n, ∃ low ≥ S.floor,
      low+1 = start-S.drop*(t+1) ∧ S.high low = start-S.drop*t
    intro t ht
    let T := epochs s.τ n
    have cap : S.drop*T ≤ start := by
      have q : start-S.drop*T+S.drop*T=start := hc.2.1
      omega
    have ht' : t+1 ≤ T := ht
    have used := Nat.mul_le_mul_left S.drop ht'
    have floor : S.floor+1 ≤ start-S.drop*T := hc.1
    have hi : S.drop*(t+1) = S.drop*t+S.drop := Nat.mul_succ ..
    have hu : S.drop*t+S.drop ≤ start := hi ▸ used.trans cap
    have back : start-S.drop*(t+1)-1+1 = start-S.drop*(t+1) := by omega
    refine ⟨start-S.drop*(t+1)-1,by omega,by omega,?_⟩
    change (start-S.drop*(t+1)-1+1)+S.drop = start-S.drop*t
    rw [back,hi]
    omega

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalJointWords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales Crossing PackedHistoryCircuit.Normalized

universe u

/-- A squared logarithmic word transports all fixed polynomials in the
combined input and batch size, with one threshold for every positive batch. -/
theorem eventually_polynomial_words (C d E : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r →
      C*(r*n+1)^d < 2^((logWidth r n)^(E+2)) := by
  filter_upwards [eventually_ge_atTop (2^(C+d+2)),eventually_ge_atTop 1] with n threshold hn
  intro r hr
  let L := logWidth r n
  have logEq : L = Nat.clog 2 (2*n*r) := Shortening.PublicCapacity.public_logWidth n r
  have wide : 2^(C+d+2) ≤ 2*n*r :=
    threshold.trans ((show n ≤ 2*n by omega).trans (Nat.le_mul_of_pos_right _ hr))
  have lower : C+d+2 ≤ L := by
    rw [logEq,← Nat.clog_pow 2 (C+d+2) (by decide)]
    exact Nat.clog_mono_right 2 wide
  have rn : r*n+1 ≤ 2*n*r := by
    rw [Nat.mul_comm r n]
    nlinarith only [Nat.mul_pos hn hr]
  have field : r*n+1 ≤ 2^L := rn.trans (logEq ▸ Nat.le_pow_clog (by decide) _)
  have widen : d*L+2*L ≤ L^2 := by
    have h := Nat.mul_le_mul_right L (show d+2 ≤ L by omega)
    simpa only [Nat.add_mul,pow_two] using h
  have square : C+L*d < L^2 := by rw [Nat.mul_comm L d]; omega
  have width : L^2 ≤ L^(E+2) := Nat.pow_le_pow_right (by omega) (by omega)
  calc
    C*(r*n+1)^d ≤ 2^C*(2^L)^d :=
      Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left field _)
    _ = 2^(C+L*d) := by rw [pow_add,pow_mul]
    _ < 2^(L^(E+2)) := Nat.pow_lt_pow_right (by decide) (square.trans_le width)

variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}
variable {S : SiteSchedule e} {a extra : ℕ} {s : EpochScales S a extra} {E d Q A B j : ℕ}

/-- The machine, tally, and private-multiplicity words fit their fields and
the true processor ceiling simultaneously. -/
theorem JointSchedule.eventually_word_capacity (b : JointSchedule.{u} s (E+1) d Q A B j) (C k : ℕ) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      let value := C*(r*n+1)^k
      logWidth r n ≤ b.physical.word n ∧ b.physical.word n ≤ n ∧
        value < 2^b.physical.word n ∧ value < 2^b.physical.tally n ∧
        value < 2^b.physical.multBits n := by
  filter_upwards [eventually_polynomial_words C k E,(b.machine.ports 1).stretched b.rho_omega.le,
    eventually_ge_atTop 1] with n words ports hn
  let r := stretch b.ρ n
  let L := logWidth r n
  have hr := stretch_one b.ρ n
  have hl : 1 ≤ L := by
    rw [show L = Nat.clog 2 (2*n*r) from Shortening.PublicCapacity.public_logWidth n r]
    exact (show 1 ≤ Nat.clog 2 2 by decide).trans
      (Nat.clog_mono_right _ (by nlinarith only [Nat.mul_le_mul hn hr] : 2 ≤ 2*n*r))
  have cap : L^(E+2) ≤ n := by
    change 1*TeamContraction.Wires.innerWidth r 64 (L^(E+2)) _ (L^(E+2)+1) ≤ n at ports
    unfold TeamContraction.Wires.innerWidth at ports
    omega
  have fit := words r hr
  exact ⟨Nat.le_self_pow (by omega) _,cap,fit,fit,fit⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalJointPlacement
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing PackedHistoryCircuit.Normalized TeamScales Packing Epoch
open VPVNP BurstRAM TeamContraction

universe u

variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {G : PaidIdentity F D m}
variable {S : SiteSchedule G} {a extra : ℕ} {s : EpochScales S a extra} {E d Q A B j : ℕ}

/-- The same rational parameters meet the slack and traffic conditions used
for native label selection and cube-group enumeration. -/
theorem EpochScales.label_slack (s : EpochScales S a extra) :
    (s.τ:ℝ)/5 < (s.α:ℝ)/3 ∧
    24*(s.α:ℝ)*a+1/4 < 1-(s.τ:ℝ)/5 ∧ 8*(s.α:ℝ)*a < 1-(s.τ:ℝ)/5 := by
  have α0 : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have bounds := s.alpha_cube
  have hτ := s.tau_small
  have hs := s.alpha_small
  refine ⟨?_,?_,?_⟩ <;> nlinarith only [α0,bounds,hτ,hs]

/-- Word blocks at the exact input-cover volume fit the literal and exterior
links. Packet padding and loads fit for the actual cube block size. -/
theorem JointSchedule.eventually_placement {K : Type*} [Field K] (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{u} s E d Q A B j) (M : ℕ) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      let R := b.physical.teamsPred n+1
      let V := CoverScale.sites (Cube D) (CoverScale.initialDepth (Cube D) r n)
      let ξ := (s.τ:ℝ)/5
      let l := Cube.alphabet s.α n
      let X := exterior ξ r n*R
      (∀ slots : ℕ, 0 < slots → slots ≤ r*n → let g := Packing.blockWidth slots V
        0 < g ∧ slots ≤ V*g ∧ g ≤ literal s.α n ∧ g ≤ b.physical.link n) ∧
      ((cube.pred+1:ℕ):ℝ)/l ≤ 1/10^6 ∧ 1024*(10*(M+1)+4)*R ≤ l ∧
      Cube.Physical.blocksFor X (cube.h*cube.b) (l^(cube.pred+1)) *
        (cube.h*cube.b)*(l^(cube.pred+1))^2 ≤ 5*X ∧
      ∀ z : ℕ, z ≤ 3*R*r*literal s.α n → 4096*z ≤ X := by
  have α0 : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have τ0 : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have cap := ExternalSew.eventually_block_fields (Cube D) α0 s.alpha_small τ0.le s.tau_small
    (epochCopies_pos S) s.copy_rate
  have cub := Cube.Physical.eventually_group_charge_room α0 s.label_slack.1 (cube.pred+1)
    (cube.h*cube.b) M cube.block_pos s.label_slack.2.2
  filter_upwards [cap,cub,b.eventually_lengths 0,eventually_ge_atTop 1] with n hb hc fits hn
  let r := stretch b.ρ n
  have hr := stretch_one b.ρ n
  have gr := hc r _ hr (by have := fits.teams.1; omega) fits.teams.2
  exact ⟨hb r hr,gr⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalJointPacketOccurrences
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

/-- Rounding the true occupied volume to a uniform number of blocks is monotone
in the chosen total budget, including zero-sized allocations. -/
theorem blocksFor_mono {W X : ℝ} (le : W ≤ X) (width Z : ℕ) :
    blocksFor W width Z ≤ blocksFor X width Z :=
  Nat.ceil_mono (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left le (by norm_num)) (by positivity))

end Cube.Physical

namespace Diagonal

open Filter TeamScales Crossing PackedHistoryCircuit.Normalized _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical

universe u

variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {extra E d Q A B j : ℕ}

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenProgramSchemas
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.ProgramSchemas

open Crossing Shortening Shortening.PublicDenseReceipt PackedHistoryCircuit.Normalized

variable {D m b : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} {h H ν : ℝ}
    (path : SourcePath b e h H ν) (last high k : ℕ) (E : ℕ → ℕ) (np w : ℕ)

/-- The product-copy port rectangle agrees numerically with the true nested port shape. -/
theorem nested_ports (k np : ℕ) (j : ℕ) : Parallel.nestedCapacity k np j = k^j*np := by
  induction j with
  | zero => simp [Parallel.nestedCapacity]
  | succ j ih => rw [Parallel.nestedCapacity,ih,pow_succ',Nat.mul_assoc]

end Packing.Inherited.FrozenTape.ProgramSchemas

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenSelectedSchemas
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.ProgramSchemas

open Crossing Shortening Shortening.PublicCapacity Cover Epoch PackedHistoryCircuit
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m}
    (S : Normalized.SiteSchedule e) (start w : ℕ)

/-- Subdivision is the first chronological append in each of the outer fan's true children. -/
theorem stage_zero (base : Format) (t : ℕ) :
    stage S start w base t 0 = installed S start w t (epoch S start w base t) := rfl

/-- Flattening ports and final outer placement reuse the root format of the attained inner path. -/
theorem epoch_next (base : Format) (t : ℕ) :
    epoch S start w base (t+1) = stage S start w base t S.rounds := rfl

/-- The named nested-port capacity equals the row-major exterior port count of the same schedule. -/
theorem stage_ports (t j : ℕ) : Parallel.nestedCapacity S.fanIn (portSlots S start t 0) j = portSlots S start t j := by
  rw [nested_ports]; simp [portSlots]

/-- Real seed cardinality on an attained epoch, before any histogram is read. -/
theorem stage_seeds {T t : ℕ} (deep : S.floor+1+S.drop*T ≤ start) (ht : t<T) (i : Fin S.rounds) :
    Fintype.card (Seeds S.source S.last (S.high (EnrichedOuter.offset S start t)) i) = seedCount S start t i :=
  stageSeeds_offset S deep ht i

/-- Exact successor format in the physical schedule's child, cable, argument and seed order.
The inherited port count is the named replay's nested capacity, measured by `stage_ports`. -/
theorem stage_next (base : Format) (t : ℕ) (i : Fin S.rounds) :
    stage S start w base t (i.val+1) =
      innerRound S.source S.last (S.high (EnrichedOuter.offset S start t)) S.fanIn
        (fun j => (before S start t j).edges) (portSlots S start t 0) w i
        (stage S start w base t i.val) :=
  inner_next S.source S.last (S.high (EnrichedOuter.offset S start t)) S.fanIn
    (fun j => (before S start t j).edges) (portSlots S start t 0) w
    (installed S start w t (epoch S start w base t)) i

end Packing.Inherited.FrozenTape.ProgramSchemas

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenSchemaMeasures
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open Crossing Shortening CellPacketGeometry.History

variable {R B R' B' : Type}

/-- Parallel children repeat the complete ordered source list once per child. -/
theorem Schema.parallel_length (S : Schema R B) (k : ℕ) :
    (S.parallel k).rows.length = k*S.rows.length := by
  have h (xs : List (Fin k)) : (xs.flatMap (fun i => S.rows.map (i,·))).length = xs.length*S.rows.length := by
    induction xs with
    | nil => simp
    | cons a xs ih => simp only [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul]; omega
  simpa only [Schema.parallel,List.length_finRange] using h (List.finRange k)

/-- All tag lists are retained with every parallel copy, including disabled candidates. -/
theorem Schema.parallel_words (S : Schema R B) (k : ℕ) :
    tagWords (S.parallel k) = k*tagWords S := by
  let sum := fun xs : List (Fin k × R) => (xs.map (fun z => (S.tags z.2).length)).sum
  have h (xs : List (Fin k)) : sum (xs.flatMap (fun i => S.rows.map (i,·))) = xs.length*tagWords S := by
    induction xs with
    | nil => simp [sum]
    | cons a xs ih =>
      simp only [sum,tagWords,List.flatMap_cons,List.map_append,List.sum_append,List.map_map,Function.comp_def,
        List.length_cons,Nat.succ_mul] at ih ⊢
      omega
  simpa only [sum,tagWords,Schema.parallel,List.length_finRange] using h (List.finRange k)

/-- Chronological append preserves every slot, in order. -/
theorem Schema.append_length (S : Schema R B) (T : Schema R' B') :
    (S.append T).rows.length = S.rows.length+T.rows.length := by simp [Schema.append]

/-- The two stored blocks' scalar tag words occupy disjoint successive source intervals. -/
theorem Schema.append_words (S : Schema R B) (T : Schema R' B') :
    tagWords (S.append T) = tagWords S+tagWords T := by
  simp only [tagWords,Schema.append,List.map_append,List.sum_append,List.map_map,Function.comp_def,Sum.elim_inl,Sum.elim_inr]

/-- Complete finite cost of all child copies. -/
theorem Measure.parallel (M : Measure) (S : Format) (k : ℕ) : M.count (S.parallel k) = k*M.count S := by
  cases M
  · change Fintype.card (Fin k × S.Rows) = _
    simp [count]
  · exact S.schema.parallel_length k
  · exact S.schema.parallel_words k
  · change Fintype.card (Fin k × S.Payload) = _
    simp [count]

/-- Complete finite cost of a chronological splice. -/
theorem Measure.append (M : Measure) (S T : Format) : M.count (S.append T) = M.count S+M.count T := by
  cases M
  · change Fintype.card (S.Rows ⊕ T.Rows) = _
    simp [count]
  · exact S.schema.append_length T.schema
  · exact S.schema.append_words T.schema
  · change Fintype.card (S.Payload ⊕ T.Payload) = _
    simp [count]

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- The actual node writer preserves all prior child slots and appends exactly
the retained interval, birth, and hook formats. -/
theorem Measure.round (M : Measure) (A : Type) [Fintype A] (k old np w : ℕ) (S : Format) :
    M.count (Format.round e A k old np w S) = k*M.count S+M.count (freshFormat e A old np w) := by
  change M.count ((S.parallel k).append (freshFormat e A old np w)) = _
  rw [M.append,M.parallel]

end Packing.Inherited.FrozenTape

namespace Packing.Inherited.FrozenTape.ProgramSchemas

open Crossing Shortening Shortening.PublicDenseReceipt PackedHistoryCircuit.Normalized

variable {D m b : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} {h H ν : ℝ}
    (path : SourcePath b e h H ν) (last high k : ℕ) (E : ℕ → ℕ) (np w : ℕ)

end Packing.Inherited.FrozenTape.ProgramSchemas

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISACubeArenaRate
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open BorderVNP.Cube BorderVNP.Cube.Tally Filter

variable {ι : Type*} {scale : ι → ℕ}

/-- Domination preserves a uniform polynomial bound. -/
theorem Poly.mono {f g : ι → ℕ} (h : Poly scale g) (hg : ∀ i, f i ≤ g i) : Poly scale f := by
  obtain ⟨e,he⟩ := h
  exact ⟨e,fun i ↦ (hg i).trans (he i)⟩

/-- Fixed integers are uniformly representable. -/
theorem Poly.const (k : ℕ) : Poly scale (fun _ ↦ k) :=
  ⟨k,fun i ↦ (Nat.lt_two_pow_self (n:=k)).le.trans (Nat.pow_le_pow_left (by omega) _)⟩

/-- Adding two address spans gives another uniformly polynomial span. -/
theorem Poly.add {f g : ι → ℕ} (hf : Poly scale f) (hg : Poly scale g) : Poly scale (fun i ↦ f i+g i) := by
  obtain ⟨e,he⟩ := hf
  obtain ⟨d,hd⟩ := hg
  refine ⟨max e d+1,fun i ↦ ?_⟩
  let B := scale i+2
  have bp : 0 < B := by dsimp [B]; omega
  have a : f i ≤ B^(max e d) := (he i).trans (Nat.pow_le_pow_right bp (le_max_left _ _))
  have b : g i ≤ B^(max e d) := (hd i).trans (Nat.pow_le_pow_right bp (le_max_right _ _))
  change _ ≤ B^(max e d+1)
  rw [pow_succ]
  calc _ ≤ B^(max e d)+B^(max e d) := Nat.add_le_add a b
       _ = B^(max e d)*2 := by omega
       _ ≤ _ := Nat.mul_le_mul_left _ (by dsimp [B]; omega)

/-- Array grids and fixed-width strides preserve uniform polynomial growth. -/
theorem Poly.mul {f g : ι → ℕ} (hf : Poly scale f) (hg : Poly scale g) : Poly scale (fun i ↦ f i*g i) := by
  obtain ⟨e,he⟩ := hf
  obtain ⟨d,hd⟩ := hg
  exact ⟨e+d,fun i ↦ (Nat.mul_le_mul (he i) (hd i)).trans_eq (pow_add ..).symm⟩

/-- The cube dimension is fixed before the length threshold. -/
theorem Poly.pow {f : ι → ℕ} (hf : Poly scale f) (k : ℕ) : Poly scale (fun i ↦ (f i)^k) := by
  obtain ⟨e,he⟩ := hf
  exact ⟨e*k,fun i ↦ (Nat.pow_le_pow_left (he i) k).trans_eq (pow_mul ..).symm⟩

/-- Every one of the native arrays fits a single polynomial in the original
input and batch sizes, with exponent independent of the individual lengths. -/
theorem LengthBounds.arena (H : ι → CubeHeaderInstall.Inputs) (cells cables maxRows teams stride : ι → ℕ)
    (hbound : LengthBounds scale H cells cables maxRows teams stride) (n b h K s : ℕ) :
    Poly scale (fun i ↦ (⟨H i,n,b,h,K,s,cells i,cables i,maxRows i,teams i,stride i⟩ : Layout).stop) := by
  have choose : Poly scale (fun i ↦ (H i).d.choose 2) := (hbound.symbols.pow 2).mono (fun i ↦ Nat.choose_le_pow _ _)
  dsimp only [Layout.stop,Layout.cellBank,Layout.pairBase,TableLayout.reserveEnd,Layout.records,
    Layout.hostDirectory,Layout.pairDirectory,Layout.ownerBase,Layout.teamTotals,Layout.groupWeights,
    Layout.powerBase,Layout.ordinalBase,Layout.widthBase,Layout.dataMean,Layout.cableMean,Layout.demands,
    Layout.nodes,Layout.heads,Layout.publicBase,Layout.vertexBase,Layout.singleBank,Layout.packetEnd,
    CubeHeaderInstall.bankStop,CubeHeaderInstall.Inputs.packetBase,CubeHeaderInstall.Inputs.entries,
    Layout.vertexCap,Layout.alphabet,Physical.Owned.packetTrials,Layout.pairStride,CubeHeaderInstall.Inputs.volume]
  repeat' first
    | exact hbound.address | exact hbound.symbols | exact hbound.axes | exact hbound.blocks
    | exact hbound.cap | exact hbound.cellCount | exact hbound.cableCount | exact hbound.rowCount
    | exact hbound.teamCount | exact hbound.cellWidth | exact choose | exact Poly.const _
    | apply Poly.add | apply Poly.mul | apply Poly.pow

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISACubeArenaGeometryRate
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open BorderVNP.Cube BorderVNP.Cube.Physical CubeHeaderInstall

variable {ι : Type*} {scale : ι → ℕ}

/-- Both summands of the declaration cap are bounded by the ordered product
label pairs and their public padding widths. -/
theorem declarationCap_le (n d blocks b h s : ℕ) :
    declarationCap n d blocks b h s ≤
      (blocks*(d^(n+1))^2)*(h*s)+(d^(n+1))^2*(blocks*(h*b)) := by
  have packets := packet_count n d blocks 1
  simp only [padded,Nat.mul_one] at packets
  have packetBound := (Nat.le_mul_of_pos_right _ (pow_pos (by decide : 0 < 2) n)).trans packets
  have slots := Fintype.card_congr (splitSlot n d blocks (h*b))
  rw [Fintype.card_sum] at slots
  have singles : Fintype.card (SingleSlot n d blocks (h*b)) ≤ (d^(n+1))^2*(blocks*(h*b)) := calc
    _ ≤ Fintype.card (Slot n d blocks (h*b)) := (Nat.le_add_left _ _).trans_eq slots.symm
    _ = _ := by simp [Slot,Label,pow_two]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ packetBound) singles

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISACubeSelectedSize
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open BorderVNP.Cube BorderVNP.Cube.Physical

/-- A singleton comes from one ordered pair of labels and one padded bit.
Restricting to pairs which share a symbol can only reduce this cardinality. -/
theorem singleSlots_le (n d blocks bc : ℕ) : Fintype.card (SingleSlot n d blocks bc) ≤ padded n d blocks bc := by
  classical
  have sub := Fintype.card_subtype_le
    (fun p : Label (n+1) d × Label (n+1) d ↦ ¬∀ i, p.1 i ≠ p.2 i)
  have q := Nat.mul_le_mul_right (blocks*bc) sub
  simpa only [SingleSlot,Fintype.card_prod,Fintype.card_fin,Label,Fintype.card_fun,padded,pow_two,
    Nat.mul_comm (blocks*bc)] using q

/-- The declaration cap written in the physical header is bounded in terms
of the actual block count and label alphabet. -/
theorem declaration_le (n d blocks b h s : ℕ) :
    declarationCap n d blocks b h s ≤
      blocks*(d^(n+1))^2*(h*s) + blocks*(h*b)*(d^(n+1))^2 := by
  have count := packet_count n d blocks 1
  have p : Fintype.card (Packet n d blocks) ≤ blocks*(d^(n+1))^2 := by
    simpa only [padded,Nat.mul_one] using (Nat.le_mul_of_pos_right _ (by positivity : 0 < 2^n*1)).trans count
  exact Nat.add_le_add (Nat.mul_le_mul_right (h*s) p) (singleSlots_le n d blocks (h*b))

/-- The selected uniform block count is at most four times the integral
exterior-volume budget. This applies before the summand and profile are chosen. -/
theorem blocksFor_le_four (traffic bc Z : ℕ) :
    blocksFor (traffic:ℝ) bc Z ≤ 4*traffic := by
  unfold blocksFor
  apply Nat.ceil_le.mpr
  push_cast
  by_cases h : bc*Z^2=0
  · have zero : (bc:ℝ)*(Z:ℝ)^2=0 := by exact_mod_cast h
    rw [zero,div_zero]
    positivity
  · have pos : 0 < ((bc*Z^2:ℕ):ℝ) := by exact_mod_cast Nat.zero_lt_of_ne_zero h
    have one : 1 ≤ ((bc*Z^2:ℕ):ℝ) := by exact_mod_cast Nat.zero_lt_of_ne_zero h
    push_cast at pos one
    apply (div_le_iff₀ pos).2
    simpa only [mul_one] using mul_le_mul_of_nonneg_left one (show 0 ≤ 4*(traffic:ℝ) by positivity)

variable {ι : Type*} {scale : ι → ℕ}

/-- The geometry allocator supplies the base; the selected square arrays,
declared cap and packet/singleton dimensions need no independent room oracle. -/
theorem selected_arena (base symbols traffic cells cables maxRows teams stride profile : ι → ℕ)
    (n b h K s : ℕ) (addr : Poly scale base) (d : Poly scale symbols) (V : Poly scale traffic)
    (cc : Poly scale cells) (ce : Poly scale cables) (cap : Poly scale maxRows)
    (R : Poly scale teams) (str : Poly scale stride) :
    let B := fun i ↦ blocksFor (traffic i : ℝ) (h*b) ((symbols i)^(n+1))
    let stat := fun i ↦ (⟨base i,symbols i,n+1,B i,profile i,declarationCap n (symbols i) (B i) b h s⟩ :
      CubeHeaderInstall.Inputs)
    Poly scale (fun i ↦ (⟨stat i,n,b,h,K,s,cells i,cables i,maxRows i,teams i,stride i⟩ : Layout).stop) := by
  intro B stat
  have hB : Poly scale B := ((Poly.const 4).mul V).mono (fun i ↦ blocksFor_le_four ..)
  have z := (d.pow (n+1)).pow 2
  have caps : Poly scale (fun i ↦ declarationCap n (symbols i) (B i) b h s) :=
    (((hB.mul z).mul (Poly.const (h*s))).add ((hB.mul (Poly.const (h*b))).mul z)).mono
      (fun i ↦ declaration_le ..)
  exact LengthBounds.arena stat cells cables maxRows teams stride
    ⟨addr,d,Poly.const _,hB,caps,cc,ce,cap,R,str⟩ n b h K s

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallyReportAllocation
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyAllocation

/-- The exact pre-task footprint includes only address reservations; the program
writes the actual headers and rows counted in its sparse tick bounds. -/
theorem BeforeTasks.footprint (a : BeforeTasks) : a.limit =
    a.start+16*a.bound.cells+a.bound.cells*a.bound.supplementStride+6*a.bound.bundles := by
  simp [limit,bundleTable,ranges,six,four,merged,counters,supplement,tailWidths]; ring

/-- Exact tail allocation size before dynamic tally evaluation. Gaps separate source
words and output cursors even at degenerate dimensions. -/
theorem AfterTasks.footprint (a : AfterTasks) : a.fresh=a.start+4+3*a.bound.vertices+
    a.bound.vertices*a.bound.cubeWidth+a.bound.bundles*(1+3*a.bound.marked)+
    a.bound.cells*a.bound.gadgets*a.bound.countWidth+a.bound.uses+5*a.bound.operands := by
  simp [fresh,descriptors,refs,packed,ids,lookupRefs,lookupRows]; ring

/-- Pre-task geometry/control allocation fits a fixed polynomial in the common length ceiling. -/
theorem BeforeTasks.polynomial_room (a : BeforeTasks) {K : ℕ} (h : a.bound.Le K) :
    a.limit ≤ a.start+23*(K+1)^2 := by
  rw [a.footprint]
  have prod := Nat.mul_le_mul h.cells h.supplementStride
  nlinarith [h.cells,h.bundles]

/-- The complete lookup/metadata/operand partition has a fixed cubic bound independent
of the profile and private assignment. -/
theorem AfterTasks.polynomial_room (a : AfterTasks) {K : ℕ} (h : a.bound.Le K) :
    a.fresh ≤ a.start+32*(K+1)^3 := by
  rw [a.footprint]
  unfold Bounds.operands
  have lu := Nat.mul_le_mul h.vertices h.cubeWidth
  have pm := Nat.mul_le_mul h.bundles (show 1+3*a.bound.marked ≤ 1+3*K by have := h.marked; omega)
  have cg := Nat.mul_le_mul h.cells h.gadgets
  have cw := Nat.mul_le_mul cg h.countWidth
  nlinarith [h.vertices,h.uses]

end DiagonalTallyAllocation

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedTerminalShape
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover Cover.AddressCircuit BorderVNP.Epoch Packing Shortening Shortening.PublicCapacity Diagonal TeamScales Filter
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
    {a x : ℕ} (scale : EpochScales S a x)

/-- All circuit sizes and numeric widths passed to the full routed-cell
word emitter on the actual final cover. Padding and empty cells are charged
for every branch before any count profile is read. -/
theorem eventually_compiled_dimensions :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r →
      let start := CoverScale.initialDepth (Cube D) r n
      let V := CoverScale.sites (Cube D) start
      let T := epochs scale.τ n
      let d := EnrichedOuter.depth S start T
      let C := CoverScale.sites (Cube D) d
      let A := teams scale.α scale.τ (S.fanIn^S.rounds) n*V
      let J := (S.fanIn^S.rounds)^T*V
      let old := boundary S start T
      let M := old.edges+4*A
      let R := routingRows old C J A
      let W := (360*Fintype.card (Cube D)+60)*logWidth r n
      C≤V ∧ (R:ℝ) ≤ r*(n:ℝ)^(91/100:ℝ) ∧ R≤r*n ∧
        keyWidth (Fintype.card (Cube D)) (d+1)≤W ∧ 60*logWidth r n≤W ∧ Nat.clog 2 R≤W ∧
        ∀ controls extra, 3*M+(RoutingOutputs.count M C J A+((C+(J+C))+(controls+extra))) ≤ 3*R+controls+extra := by
  filter_upwards [eventually_routing_rows S scale,eventually_ge_atTop 1] with n bound hn
  intro r hr start V T d C A J old M R W
  have smaller : d+1 ≤ start+1 := by dsimp only [d,EnrichedOuter.depth]; omega
  have cells : C≤V := tiles_mono (Cube D) smaller
  have rows : (R:ℝ) ≤ r*(n:ℝ)^(91/100:ℝ) := bound r hr C cells
  have small : R≤r*n := by
    apply (Nat.cast_le (α:=ℝ)).mp
    rw [Nat.cast_mul,← Real.rpow_one (n:ℝ)]
    exact rows.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : 1≤(n:ℝ)) (by norm_num)) (Nat.cast_nonneg r))
  have allocated : 1+CellAddressCircuit.count old.sites M A C+J+A ≤ R := le_rfl
  have inRows : C≤R := by unfold CellAddressCircuit.count at allocated; omega
  have words := TerminalCells.sorting_width (Cube D) hr hn (d:=d) inRows small
  exact ⟨cells,rows,small,words.1,words.2.1,words.2.2,fun _ _ => TerminalCells.output_count allocated⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedTerminalPacketRate
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover Cover.AddressCircuit BorderVNP.Epoch Packing Shortening Shortening.PublicCapacity Diagonal TeamScales Filter
open VPVNP.VerifierNetwork GeometryAdviceRate CellPacketGeometry CellPacketGeometry.LiveWords
open TerminalCells Diagonal.ExternalSew Diagonal.ExternalSew.FieldExport
open scoped Classical BorderVNP.Epoch.Cube

/-- The three sort depths and the input-owner histogram fit the same physical
word once the actual public scalar volume fits. -/
theorem packet_depths {EPin IPin Orig : Type} [Fintype EPin] {s C L : ℕ}
    (T : Template EPin IPin Orig s C) (room : 4*T.publicVolume ≤ 2^L) :
    T.publicDepth≤L ∧ T.chunkDepth≤L ∧ T.recordDepth≤L ∧ Nat.clog 2 (s+C)≤L := by
  dsimp only [Template.publicDepth,Template.chunkDepth,Template.recordDepth]
  dsimp only [Template.publicVolume] at room
  exact ⟨Nat.clog_le_of_le_pow (by omega),Nat.clog_le_of_le_pow (by omega),
    Nat.clog_le_of_le_pow (by omega),Nat.clog_le_of_le_pow (by omega)⟩

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m}
  (S : SiteSchedule e) {alpha xx : ℕ} (scale : EpochScales S alpha xx)

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalPositiveHeaderSyntax
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.JointHeader

open VPVNP.BurstRAM Cube.Physical Cube.DeclarationBits

namespace PositiveFields

variable {reserve axes groups cap teams dim tally : ℕ}
local notation "Fields" => PositiveFields reserve axes groups cap teams dim tally

private theorem ofFn_listWord {width : ℕ} (xs : List Bool) (h : xs.length = width) : List.ofFn (listWord xs h) = xs := by
  subst width
  exact List.ofFn_get xs

private theorem ofFn_wordEquiv (c : Broadcast axes groups cap) :
    List.ofFn (Cube.DeclarationBits.wordEquiv axes groups cap c) = Cube.DeclarationBits.spelling c :=
  ofFn_listWord _ (Cube.DeclarationBits.spelling_length c)

/-- Equal complete physical headers have equal raw profile, cube fields and subtotal bits. -/
theorem bits_injective : Function.Injective (bits (reserve:=reserve) (axes:=axes) (groups:=groups) (cap:=cap)
    (teams:=teams) (dim:=dim) (tally:=tally)) := by
  intro p q h
  have eq := (List.cons.inj h).2
  have cut := List.append_inj eq (by simp)
  have rest := List.append_inj cut.2 (by simp [Cube.DeclarationBits.spelling_length])
  exact PositiveFields.ext (List.ofFn_inj.mp cut.1) (Cube.DeclarationBits.spelling_injective rest.1)
    (List.ofFn_inj.mp rest.2)

/-- Every positive physical header of exactly the specified length has precisely
one raw parse, even when its cube codes or tally numbers are invalid. -/
theorem unique_parse (raw : List Bool) (size : raw.length = width reserve axes groups cap teams dim tally)
    (tag : raw.head? = some true) : ∃! p : Fields, p.bits = raw := by
  cases raw with
  | nil => simp at tag
  | cons first rest =>
    obtain rfl : first = true := by simpa using tag
    let D := Cube.DeclarationBits.length axes groups cap
    let x := rest.take reserve
    let y := (rest.drop reserve).take D
    let z := (rest.drop reserve).drop D
    have len : rest.length = reserve + D + teams*dim*tally := by simp only [List.length_cons,width] at size; dsimp [D]; omega
    have hx : x.length = reserve := by simp [x,len]; omega
    have hy : y.length = D := by simp [y,len]; omega
    have hz : z.length = teams*dim*tally := by simp [z,len]
    let cube := (Cube.DeclarationBits.wordEquiv axes groups cap).symm (listWord y hy)
    let p : Fields := ⟨listWord x hx,cube,listWord z hz⟩
    have hc : Cube.DeclarationBits.spelling cube = y := by
      rw [← ofFn_wordEquiv cube]
      exact (congrArg List.ofFn ((Cube.DeclarationBits.wordEquiv axes groups cap).apply_symm_apply _)).trans
        (ofFn_listWord y hy)
    have whole : p.bits = true :: rest := by
      change true :: (List.ofFn (listWord x hx) ++ (Cube.DeclarationBits.spelling cube ++ List.ofFn (listWord z hz))) = _
      rw [ofFn_listWord,hc,ofFn_listWord]
      simp [x,y,z]
    exact ⟨p,whole,fun q h => bits_injective (h.trans whole.symm)⟩

end PositiveFields
end TeamContraction.JointHeader

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenSchemaLeaves
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open Crossing CellSparse Shortening.StaticRows BankJoint

open scoped Classical

/-- The count of stored rows in a complete site-major rectangle agrees with its dependent
sum of actual row counts, independently of the enumeration of sites. -/
private theorem flatLength {V R : Type*} [Fintype V] (f : V → List R) :
    ((List.ofFn (Fintype.equivFin V).symm).flatMap f).length = ∑ v, (f v).length := by
  simp only [List.length_flatMap,List.map_ofFn,List.sum_ofFn,Function.comp_def]
  exact (Fintype.equivFin V).symm.sum_comp (fun v => (f v).length)

variable {V : Type} [Fintype V] (rs : V → List Record) (holes w : ℕ)

/-- The bottom tape enumerates all true birth rows and all reserved holes exactly once. -/
theorem bottom_length : (Bottom.schema rs holes w).rows.length = Fintype.card (Bottom.Row rs holes) := by
  rw [Bottom.card_rows]
  simp only [Bottom.schema,List.length_append,List.length_map,List.length_finRange,OAI.Computability.BorderVNP.Packing.Inherited.FrozenTape.Bottom.siteList]
  rw [flatLength]
  change (∑ v, ((List.finRange (rs v).length).map fun i => (Sum.inl ⟨v,i⟩ : Bottom.Row rs holes)).length)+holes = _
  simp only [List.length_map,List.length_finRange]

/-- A hole has no fields. On true bottom rows the tag arity equals the marked record arity. -/
theorem bottom_tags (cap : ℕ) (bound : ∀ v, ∀ r ∈ rs v, (marked r).length ≤ cap) :
    ∀ r, ((Bottom.schema rs holes w).tags r).length ≤ cap := by
  rintro (⟨v,i⟩|i)
  · simpa only [Bottom.schema,Bottom.fields,List.length_map] using bound v _ (List.getElem_mem i.isLt)
  · simp [Bottom.schema,Bottom.fields]

private theorem flatSum {V R : Type*} (L : List V) (rows : V → List R) (weight : R → ℕ) :
    ((L.flatMap rows).map weight).sum = (L.map fun v => ((rows v).map weight).sum).sum := by
  induction L with
  | nil => rfl
  | cons v L ih => simp only [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_cons,List.sum_cons]

/-- The counted bottom tags are exactly the scalar fields of the true and reserved rows.
Consequently multiplying this count by the stored word width gives the payload bit count. -/
theorem bottom_tagWords :
    CellPacketGeometry.History.tagWords (Bottom.schema rs holes w) =
      ∑ r : Bottom.Row rs holes, (Bottom.fields rs holes r).length := by
  let weight (r : Bottom.Row rs holes) := (Bottom.fields rs holes r).length
  have one (v : V) : ((OAI.Computability.BorderVNP.Packing.Inherited.FrozenTape.Bottom.siteRows rs holes v).map weight).sum =
      ∑ i : Fin (rs v).length, weight (.inl ⟨v,i⟩) := by
    change (((List.finRange (rs v).length).map fun i => (Sum.inl ⟨v,i⟩ : Bottom.Row rs holes)).map weight).sum = _
    rw [←List.ofFn_eq_map,List.map_ofFn,List.sum_ofFn]
    rfl
  change ((((OAI.Computability.BorderVNP.Packing.Inherited.FrozenTape.Bottom.siteList (V := V)).flatMap (OAI.Computability.BorderVNP.Packing.Inherited.FrozenTape.Bottom.siteRows rs holes) ++ (List.finRange holes).map Sum.inr).map
    (fun r => ((Bottom.fields rs holes r).map Prod.fst).length)).sum) = _
  simp only [List.length_map,List.map_append,List.sum_append,Fintype.sum_sum_type,Fintype.sum_sigma]
  change (((OAI.Computability.BorderVNP.Packing.Inherited.FrozenTape.Bottom.siteList (V := V)).flatMap (OAI.Computability.BorderVNP.Packing.Inherited.FrozenTape.Bottom.siteRows rs holes)).map weight).sum +
    (((List.finRange holes).map Sum.inr).map weight).sum = _
  rw [flatSum,OAI.Computability.BorderVNP.Packing.Inherited.FrozenTape.Bottom.siteList,List.map_ofFn,List.sum_ofFn,List.map_map,←List.ofFn_eq_map,List.sum_ofFn]
  apply congrArg₂ Nat.add
  · simp only [Function.comp_def,one]
    exact (Fintype.equivFin V).symm.sum_comp (fun v => ∑ i : Fin (rs v).length, weight (.inl ⟨v,i⟩))
  · rfl

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m) (first : Fin D × Bool)

/-- Birth row count is linear in the number of seeds, including zero multiplicities. -/
theorem birth_length (S : Type*) [Fintype S] :
    (Birth.schema e first S w).rows.length = Fintype.card (Birth.Row e first S) := by
  simp only [Birth.schema,Birth.rowList,flatLength,List.length_ofFn,Birth.Row,Fintype.card_sigma,Fintype.card_fin]

/-- Every immutable birth row has at most the fixed seed-template tag bound. -/
theorem birth_tags (S : Type*) [Fintype S] (r : Birth.Row e first S) :
    ((Birth.schema e first S w).tags r).length ≤ birthTagBound e first := by
  let cost (v : TemplateSite e) (i : Fin (rows e first v).length) := (markedCode (rows e first v)[i]).length
  change ((markedCode (Birth.code e first S r)).map Prod.fst).length ≤ _
  rw [List.length_map]
  exact (Finset.single_le_sum (f := cost r.1.2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r.2)).trans
    (Finset.single_le_sum (f := fun v => ∑ i, cost v i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r.1.2))

/-- The whole immutable seed schema stores at most one tag per emitted main-packet word.
The packet also reserves one count word at each seed site. -/
theorem birth_tagWords_le (S : Type) [Fintype S] :
    CellPacketGeometry.History.tagWords (Birth.schema e first S w) ≤ Fintype.card S*Fintype.card (Output e first) := by
  let words (z : S × TemplateSite e) := (BankPacket.tape (rows e first z.2)).length
  let weight (r : Birth.Row e first S) := (Birth.fieldTags e first S r).length
  let part (z : S × TemplateSite e) := List.ofFn (fun i : Fin (rows e first z.2).length => (⟨z,i⟩ : Birth.Row e first S))
  have localBound (z) : ((part z).map weight).sum ≤ words z := by
    simp only [part,List.map_ofFn,List.sum_ofFn,Function.comp_def,weight,OAI.Computability.BorderVNP.Packing.Inherited.FrozenTape.Birth.columns,Birth.code]
    simp only [words,BankPacket.tape,List.length_cons,List.length_flatMap]
    rw [←List.ofFn_getElem_eq_map, List.sum_ofFn]
    exact Nat.le_succ _
  change (((List.ofFn (Fintype.equivFin (S × TemplateSite e)).symm).flatMap part).map weight).sum ≤ _
  rw [flatSum,List.map_ofFn,List.sum_ofFn]
  apply (Finset.sum_le_sum (fun i _ => localBound ((Fintype.equivFin (S × TemplateSite e)).symm i))).trans_eq
  rw [(Fintype.equivFin (S × TemplateSite e)).symm.sum_comp words]
  simp only [words,Output,Fintype.card_sigma,Fintype.card_fin,Fintype.sum_prod_type,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,Nat.cast_id]

/-- All fixed endpoint, port and relay slots of the subdivision contribute one nine-field row. -/
theorem subdivision_length (m np extra : ℕ) :
    (Subdivision.Gates.tapeSchema m np extra w).rows.length = Fintype.card (Subdivision.Gates.Row m np extra) := by
  simp [Subdivision.Gates.tapeSchema,NineWords.schema,Subdivision.Gates.Row,Subdivision.Gates.Old]

/-- All old cable-band and port candidates occur in the retained-row writer. -/
theorem layer_length (m D np : ℕ) :
    (LayerRows.schema m D np w).rows.length = Fintype.card (Layer.Row m D np) := by
  simp [LayerRows.schema,NineWords.schema,LayerRows.rectangle]

/-- The terminal writer's source list enumerates all cable-direction-orientation slots. -/
theorem hook_length (m D : ℕ) :
    (HookTape.schema m D w).rows.length = Fintype.card (InheritedHook.Row m D) := by
  simp [HookTape.schema,HookTape.rows,InheritedHook.Row]

/-- The final binding tape reserves both cable ends and one row per exterior port. -/
theorem final_length (m np : ℕ) :
    (FinalTies.tieSchema m np w).rows.length = 2*m+np := by
  simp [FinalTies.tieSchema,NineWords.schema,FinalTies.staticRows,Nat.mul_comm]

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenSelectedMeasures
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.ProgramSchemas

open Crossing Cover Epoch Shortening Shortening.PublicCapacity PackedHistoryCircuit
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m}
    (S : Normalized.SiteSchedule e) (start w : ℕ)

/-- Inside an epoch, every fresh node measure is added to all carried children. -/
theorem stage_from_epoch_count (M : Measure) (base : Format) (t j : ℕ) (hj : j ≤ S.rounds) :
    M.count (stage S start w base t j) = combineSlots S.fanIn (roundIncrement S start w M t)
      (M.count (epoch S start w base t)+subIncrement S start w M t) j := by
  induction j with
  | zero => rw [stage_zero,installed,M.append]; rfl
  | succ j ih =>
    have lt : j < S.rounds := hj
    rw [stage_next S start w base t ⟨j,lt⟩,innerRound,Measure.round,combineSlots,ih lt.le,stage_ports]
    simp only [roundIncrement,dite_eq_left lt,Shape.parallel]
    apply congrArg (fun z => _ + M.count z)
    exact congrArg (fun fin => @freshFormat D m _ K _ e _ fin _ _ w) (Subsingleton.elim _ _)

private theorem combine_congr (k base : ℕ) (f g : ℕ → ℕ) (j : ℕ) (he : ∀ i<j, f i = g i) :
    combineSlots k f base j = combineSlots k g base j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [combineSlots,combineSlots,ih (fun i h => he i (Nat.lt_succ_of_lt h)),he j (Nat.lt_succ_self j)]

end Packing.Inherited.FrozenTape.ProgramSchemas

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenSchemaLocalCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open Crossing CellSparse CellPacketGeometry.History Shortening.PublicCapacity Shortening.StaticRows
open PackedHistoryCircuit.Normalized
open scoped Classical

private theorem constant_sum {A : Type*} (L : List A) (c : ℕ) :
    (L.map fun _ => c).sum = L.length*c := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons,List.sum_cons,List.length_cons,ih,Nat.add_mul,Nat.one_mul]; omega

private theorem nine_words {R : Type} (rs : List R) (w : ℕ) :
    tagWords (NineWords.schema rs w) = rs.length*9 := by
  simp only [tagWords,NineWords.schema,List.length_ofFn,constant_sum]

private theorem hook_words (old D w : ℕ) :
    tagWords (HookTape.schema old D w) = Fintype.card (InheritedHook.Row old D)*9 := by
  change ((HookTape.rows old D).map fun _ => 9).sum = _
  rw [constant_sum]
  exact congrArg (· * 9) (hook_length w old D)

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- For each measurement, the actual retained, seed-main and hook block has linear
sparse volume. Only its bit-level payload introduces a factor equal to the word width. -/
theorem fresh_measure_le (M : Measure) (old : Shape) (np n w : ℕ) (A : Type) [Fintype A]
    (ports : np ≤ old.sites) (arity : Fintype.card A = n) :
    M.count (freshFormat e A old.edges np w) ≤
      roundSlots e (0,false)*physicalRows (old.sew e n)*(w+1) := by
  let cap := roundSlots e (0,false)*physicalRows (old.sew e n)
  have hr := (round_cards e (0,false) old np w n A ports arity).1
  have ht := (round_cards e (0,false) old np 1 n A ports arity).2
  have hb := (round_cards e (0,false) old np w n A ports arity).2
  have upper : cap ≤ cap*(w+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  change _ ≤ cap*(w+1)
  cases M with
  | slots =>
    exact hr.trans upper
  | payload =>
    exact hb.trans (Nat.mul_le_mul_left cap (Nat.le_succ w))
  | rows =>
    change (((LayerRows.schema old.edges D np w).append
      ((Birth.schema e (0,false) A w).append (HookTape.schema old.edges D w))).rows.length) ≤ _
    rw [Schema.append_length,Schema.append_length,layer_length,birth_length,hook_length]
    apply le_trans _ upper
    simpa only [RoundRows,Fintype.card_sum] using hr
  | words =>
    change tagWords ((LayerRows.schema old.edges D np w).append
      ((Birth.schema e (0,false) A w).append (HookTape.schema old.edges D w))) ≤ _
    rw [Schema.append_words,Schema.append_words,hook_words]
    have oldWords : tagWords (LayerRows.schema old.edges D np w) = Fintype.card (Layer.Row old.edges D np)*9 :=
      (nine_words _ w).trans (congrArg (· * 9) (layer_length w old.edges D np))
    rw [oldWords]
    apply (Nat.add_le_add_left (Nat.add_le_add_right (birth_tagWords_le w e (0,false) A) _) _).trans
    apply le_trans _ upper
    simpa only [RoundData,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,Nat.mul_one,cap] using ht

/-- The actual subdivision emits nine tagged words per reserved endpoint, port or relay.
All four measurements are bounded by the resulting physical site and edge count. -/
theorem subdivision_measure_le (M : Measure) (s : Shape) (np extra w : ℕ) (ports : np ≤ s.sites) :
    M.count (Format.subdivision s.edges np extra w) ≤ 18*physicalRows (s.subdivide extra)*(w+1) := by
  let r := Fintype.card (Subdivision.Gates.Row s.edges np extra)
  let cap := physicalRows (s.subdivide extra)
  have h : r ≤ 2*cap := subdivision_card s np extra ports
  have words : r*9 ≤ 18*cap := (Nat.mul_le_mul_right 9 h).trans_eq (by ring)
  have upper : 18*cap ≤ 18*cap*(w+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  change _ ≤ 18*cap*(w+1)
  cases M with
  | slots => exact h.trans ((by omega : 2*cap ≤ 18*cap).trans upper)
  | rows => exact (subdivision_length w s.edges np extra).le.trans (h.trans ((by omega : 2*cap ≤ 18*cap).trans upper))
  | words =>
    have H : tagWords (Subdivision.Gates.tapeSchema s.edges np extra w) = r*9 :=
      (nine_words _ w).trans (congrArg (· * 9) (subdivision_length w s.edges np extra))
    exact H.le.trans (words.trans upper)
  | payload =>
    change Fintype.card (Subdivision.Gates.Row s.edges np extra × Fin 9 × Fin w) ≤ _
    simp only [Fintype.card_prod,Fintype.card_fin,←Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ words).trans (Nat.mul_le_mul_left _ (Nat.le_succ w))

namespace Seed

open Cover DeckGrid Diagonal.ExternalSew

variable {q depth qe qa : ℕ} (n r : ℕ)
variable (order : Fin (GridHosts.tileCount q depth) ≃ (Fin q → Deck (depth+2)))
variable (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
variable (channels : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe) (groups : Fin (GridHosts.tileCount q depth) ↪ Fin qa)
variable (copies holes w H : ℕ)
local notation3 (prettyPrint := false) "rs" => Seed.rows n r order position channels groups copies
local notation3 (prettyPrint := false) "V" => GridHosts.tileCount q depth
local notation3 (prettyPrint := false) "rate" => 2+2*Fintype.card (Direction q)

omit [NeZero D] in
/-- Each of the four base measurements comes from the actual routed seed tape. Only the
explicitly reserved holes add to the row count; they contain no scalar payload. -/
theorem bottom_measure_le (M : Measure) (vacant : holes ≤ H*V) :
    M.count (Format.bottom rs holes w) ≤ (9*(rate)+H)*(w+1)*V := by
  have row := row_slots n r order position channels groups copies holes
  have bits := payload_slots n r order position channels groups copies holes w
  have scalars := payload_slots n r order position channels groups copies holes 1
  have capacity : V*(rate)+holes ≤ (9*(rate)+H)*V := by
    nlinarith only [vacant,Nat.zero_le (V*(rate))]
  have full : (9*(rate)+H)*V ≤ (9*(rate)+H)*(w+1)*V :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  cases M with
  | slots => exact row.trans (capacity.trans full)
  | rows => exact (bottom_length rs holes w).le.trans (row.trans (capacity.trans full))
  | words =>
    change tagWords (Bottom.schema rs holes w) ≤ _
    rw [bottom_tagWords]
    rw [Bottom.card_payload,Nat.mul_one] at scalars
    apply scalars.trans
    nlinarith only [full,Nat.zero_le (H*V)]
  | payload =>
    apply bits.trans
    nlinarith only [Nat.zero_le (H*V),Nat.zero_le (H*w*V),Nat.zero_le ((rate)*V)]

end Seed

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenAttainedMeasures
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.ProgramSchemas

open Crossing Cover Epoch Shortening Shortening.PublicCapacity PackedHistoryCircuit
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m}
    (S : Normalized.SiteSchedule e) (start w : ℕ)

/-- Bounds on real increments are needed only up to the selected terminal epoch. The
estimate counts every earlier parallel child, with exact physical capacities at both
outer boundaries and inner source stages. -/
theorem measure_bounds (M : Measure) (base : Format) (T C : ℕ)
    (initial : M.count base ≤ C*physicalRows (boundaryShape S start 0))
    (subdiv : ∀ t < T, subIncrement S start w M t ≤ C*physicalRows (before S start t 0))
    (fresh : ∀ t < T, ∀ j < S.rounds, roundIncrement S start w M t j ≤ C*physicalRows (before S start t (j+1))) :
    (∀ t ≤ T, M.count (epoch S start w base t) ≤
      ((t*(S.rounds+1)+1)*C)*physicalRows (boundaryShape S start t)) ∧
    ∀ t < T, ∀ j ≤ S.rounds, M.count (stage S start w base t j) ≤
      ((t*(S.rounds+1)+j+2)*C)*physicalRows (before S start t j) := by
  let sub := fun t => if t<T then subIncrement S start w M t else 0
  let new := fun t j => if t<T ∧ j<S.rounds then roundIncrement S start w M t j else 0
  have su (t) : sub t ≤ C*physicalRows (before S start t 0) := by
    dsimp only [sub]; split
    · exact subdiv t (by assumption)
    · exact Nat.zero_le _
  have fr (t j) : new t j ≤ C*physicalRows (before S start t (j+1)) := by
    dsimp only [new]; split
    · rename_i h
      exact fresh t h.1 j h.2
    · exact Nat.zero_le _
  have bounds := historySlots_le S start (M.count base) C sub new initial su fr
  have compare (t baseSize j : ℕ) (ht : t<T) (hj : j≤S.rounds) :
      combineSlots S.fanIn (roundIncrement S start w M t) baseSize j =
        combineSlots S.fanIn (new t) baseSize j :=
    OAI.Computability.BorderVNP.Packing.Inherited.FrozenTape.ProgramSchemas.combine_congr _ _ _ _ _ (fun i h => (ite_eq_left (And.intro ht (h.trans_le hj))).symm)
  have prev (t : ℕ) (ht : t≤T) : M.count (epoch S start w base t) =
      epochSlots S.fanIn S.rounds sub new (M.count base) t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      have lt : t<T := ht
      rw [epoch_next,stage_from_epoch_count S start w M base t S.rounds le_rfl,ih lt.le,epochSlots]
      simp only [sub,ite_eq_left lt]
      exact compare t _ _ lt le_rfl
  refine ⟨fun t ht => (prev t ht).trans_le (bounds.1 t),?_⟩
  intro t ht j hj
  have atNode := stage_from_epoch_count S start w M base t j hj
  rw [prev t ht.le,compare t _ j ht hj] at atNode
  have source : sub t = subIncrement S start w M t := ite_eq_left ht
  rw [←source] at atNode
  exact atNode.trans_le (bounds.2 t j)

end Packing.Inherited.FrozenTape.ProgramSchemas

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenTerminalMeasure
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.ProgramSchemas

open Crossing Cover Epoch Shortening Shortening.PublicCapacity PackedHistoryCircuit
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open Diagonal TeamScales Filter CellPacketGeometry.History

open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : Normalized.SiteSchedule e)

/-- An attained epoch contains exactly the previous chronological writer's rows plus
the subdivision and all fresh nodes of its parallel tree, as measured by the actual format. -/
theorem attained_measure_le (start w T H : ℕ) (base : Format) (M : Measure)
    (deep : S.floor+1+S.drop*T ≤ start)
    (initial : M.count base ≤ H*(w+1)*physicalRows (boundaryShape S start 0)) :
    M.count (epoch S start w base T) ≤ ((T*(S.rounds+1)+1)*(stageCoefficient (e := e) H*(w+1)))*
      physicalRows (boundaryShape S start T) := by
  let C := stageCoefficient (e := e) H
  have hb : H ≤ C := le_max_left ..
  have hs : 18 ≤ C := (le_max_left ..).trans (le_max_right ..)
  have hf : roundSlots e (0,false) ≤ C := (le_max_right ..).trans (le_max_right ..)
  apply (measure_bounds S start w M base T (C*(w+1))
    (initial.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hb))) ?_ ?_).1 T le_rfl
  · intro t _
    let old := boundaryShape S start t
    have portRoom : portSlots S start t 0 ≤ old.sites := by
      simpa only [portSlots,pow_zero,one_mul] using (ports_fit S start).1 t
    have h := subdivision_measure_le M old _ (interiors S) w portRoom
    exact h.trans ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hs)).trans_eq (by
      change C*physicalRows (old.subdivide (interiors S))*(w+1) = C*(w+1)*physicalRows (old.subdivide (interiors S))
      ring))
  · intro t ht j hj
    let old := (before S start t j).parallel S.fanIn
    let A := Seeds S.source S.last (S.high (EnrichedOuter.offset S start t)) ⟨j,hj⟩
    have slots : portSlots S start t (j+1) ≤ old.sites := by
      change S.fanIn^(j+1)*_ ≤ S.fanIn*_
      rw [pow_succ',Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ ((ports_fit S start).2 t j)
    have bound := fresh_measure_le e M old _ (seedCount S start t j) w A slots (stage_seeds S start deep ht ⟨j,hj⟩)
    rw [roundIncrement,dite_eq_left hj]
    exact bound.trans ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hf)).trans_eq (by
      rw [before_next]; dsimp only [old]; ring))

/-- The true boundary's site and cable count is dominated by the terminal routing rectangle,
including unused exterior and original-source reservations. -/
theorem physicalRows_le_routing (s : Shape) (cells original live : ℕ) :
    physicalRows s ≤ routingRows s cells original live := by
  unfold physicalRows routingRows CellAddressCircuit.count
  omega

/-- Uniform terminal bounds on reserved slot type, traversed rows, immutable scalar tags
and physical payload bits. The constant precedes the length, team count and bottom geometry. -/
theorem eventually_measures {a x : ℕ} (scale : EpochScales S a x) (H : ℕ) :
    ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r →
      let start := CoverScale.initialDepth (Cube D) r n
      let T := epochs scale.τ n
      let w := 60*logWidth r n
      ∀ (base : Format) (M : Measure), M.count base ≤ H*(w+1)*physicalRows (boundaryShape S start 0) →
      ∀ cells original live : ℕ, M.count (epoch S start w base T) ≤
        C*routingRows (boundaryShape S start T) cells original live*(logWidth r n)^2 := by
  let C := (S.rounds+2)*stageCoefficient (e := e) H*61
  refine ⟨C,?_⟩
  have τ : 0 ≤ (scale.τ:ℝ) := by exact_mod_cast scale.tau_pos.le
  have τ1 : (scale.τ:ℝ) ≤ 1 := by linarith [scale.tau_small,scale.alpha_small]
  filter_upwards [eventually_offsets S scale,eventually_ge_atTop 1] with n off hn
  intro r hr start T w base M initial cells orig live
  let L := logWidth r n
  have hL : 1 ≤ L := by
    rw [show L = Nat.clog 2 (2*n*r) from public_logWidth n r]
    exact (by decide : 1 ≤ Nat.clog 2 2).trans (Nat.clog_mono_right 2 (by nlinarith [Nat.mul_le_mul hn hr]))
  have time : T ≤ L := by exact_mod_cast OAI.Computability.BorderVNP.Packing.epoch_le_logWidth τ τ1 hn hr
  have count := attained_measure_le S start w T H base M (off r hr).1 initial
  let R := routingRows (boundaryShape S start T) cells orig live
  have reg := physicalRows_le_routing (boundaryShape S start T) cells orig live
  have levels : T*(S.rounds+1)+1 ≤ (S.rounds+2)*L := by
    nlinarith only [Nat.mul_le_mul_right (S.rounds+1) time,hL]
  have word : w+1 ≤ 61*L := by change 60*L+1 ≤ _; omega
  exact count.trans ((Nat.mul_le_mul (Nat.mul_le_mul levels (Nat.mul_le_mul_left _ word)) reg).trans_eq
    (by dsimp only [C,L]; ring))

/-- The actual final binding rows use nine scalar tags each, with two cable-end slots and a
port slot for each of the terminal public row reservations. -/
theorem final_roster_le (s : Shape) (cells original live w : ℕ) :
    let L := FinalTies.tieSchema (s.edges+4*live) live w
    L.rows.length+tagWords L ≤ 10*routingRows s cells original live := by
  intro L
  have tags : tagWords L = L.rows.length*9 := by
    change ((L.rows.map fun _ => 9).sum) = L.rows.length*9
    simp [Nat.mul_comm]
  rw [tags,show L.rows.length = _ from final_length w (s.edges+4*live) live]
  unfold routingRows CellAddressCircuit.count
  omega

end Packing.Inherited.FrozenTape.ProgramSchemas

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenSchemaBounds
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open Crossing Shortening

variable {cap W : ℕ}

/-- Concatenating two real sources preserves completeness, field sizes, and widths. -/
theorem Format.Bounded.append {S T : Format} (hS : S.Bounded cap W) (hT : T.Bounded cap W) :
    (S.append T).Bounded cap W := by
  constructor
  · exact (S.schema.append_length T.schema).trans ((congrArg₂ (·+·) hS.roster hT.roster).trans
      (Measure.slots.append S T).symm)
  · rintro (r|t)
    · exact hS.fields r
    · exact hT.fields t
  · rintro (r|t)
    · exact hS.width r
    · exact hT.width t

/-- Parallel copies duplicate the whole roster while keeping each row's own word widths. -/
theorem Format.Bounded.parallel {S : Format} (hS : S.Bounded cap W) (k : ℕ) :
    (S.parallel k).Bounded cap W := by
  exact ⟨(S.schema.parallel_length k).trans ((congrArg (k*·) hS.roster).trans (Measure.slots.parallel S k).symm),
    fun r => hS.fields r.2,fun r => hS.width r.2⟩

/-- Every occupied bottom record or reserved hole has exactly its original scalar layout. -/
theorem Format.bounded_bottom {V : Type} [Fintype V] (rs : V → List CellSparse.Record) (holes w : ℕ)
    (tags : ∀ v, ∀ r ∈ rs v, (marked r).length ≤ cap) (width : w ≤ W) :
    (Format.bottom rs holes w).Bounded cap W :=
  ⟨bottom_length rs holes w,bottom_tags rs holes w cap tags,fun _ => width⟩

/-- Every new original endpoint or interior relay of the physical subdivision has nine scalar fields. -/
theorem Format.bounded_subdivision (m np extra w : ℕ) (nine : 9 ≤ cap) (hw : w ≤ W) :
    (Format.subdivision m np extra w).Bounded cap W := by
  refine ⟨subdivision_length w m np extra,fun r => ?_,fun _ => hw⟩
  change (List.ofFn Layer.kind).length ≤ _
  simpa only [List.length_ofFn] using nine

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- The entire three-block update fits the stated cap even on malformed or rejected branch pins. -/
theorem bounded_fresh (A : Type) [Fintype A] (old np w : ℕ) (nine : 9 ≤ cap)
    (main : birthTagBound e (0,false) ≤ cap) (hw : w ≤ W) : (freshFormat e A old np w).Bounded cap W := by
  let l := Format.ofSchema (LayerRows.schema old D np w)
  let b := Format.ofSchema (Birth.schema e (0,false) A w)
  let h := Format.ofSchema (HookTape.schema old D w)
  have hl : l.Bounded cap W := by
    refine ⟨layer_length w old D np,fun _ => ?_,fun _ => hw⟩
    change (List.ofFn Layer.kind).length ≤ _
    simpa only [List.length_ofFn] using nine
  have hb : b.Bounded cap W := ⟨birth_length w e (0,false) A,
    fun r => (birth_tags w e (0,false) A r).trans main,fun _ => hw⟩
  have hh : h.Bounded cap W := ⟨hook_length w old D,fun _ => nine,fun _ => hw⟩
  exact hl.append (hb.append hh)

/-- Completeness of the original child tape and the fixed template caps suffice at the next round. -/
theorem Format.Bounded.round {S : Format} (h : S.Bounded cap W) (A : Type) [Fintype A] (k old np w : ℕ)
    (nine : 9 ≤ cap) (main : birthTagBound e (0,false) ≤ cap) (hw : w ≤ W) :
    (Format.round e A k old np w S).Bounded cap W :=
  (h.parallel k).append (bounded_fresh e A old np w nine main hw)

end Packing.Inherited.FrozenTape

namespace Packing.Inherited.FrozenTape.ProgramSchemas

open Crossing Cover Epoch Shortening Shortening.PublicCapacity PackedHistoryCircuit
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m}
    (S : Normalized.SiteSchedule e) (start w : ℕ)
variable {cap W : ℕ} (nine : 9 ≤ cap) (main : birthTagBound e (0,false) ≤ cap) (hw : w ≤ W)

include nine main hw

/-- Preservation of exact rosters, tag cap and source width throughout one attained inner path. -/
theorem stage_from_epoch_bounded (base : Format) (t : ℕ) (prior : (epoch S start w base t).Bounded cap W)
    (j : ℕ) (hj : j ≤ S.rounds) : (stage S start w base t j).Bounded cap W := by
  induction j with
  | zero =>
    rw [stage_zero]
    exact prior.append (Format.bounded_subdivision _ _ _ w nine hw)
  | succ j ih =>
    rw [stage_next S start w base t ⟨j,hj⟩,innerRound]
    let A := Seeds S.source S.last (S.high (EnrichedOuter.offset S start t)) ⟨j,hj⟩
    let m := S.fanIn*(before S start t j).edges
    let n := Parallel.nestedCapacity S.fanIn (portSlots S start t 0) (j+1)
    have h := (ih (Nat.le_of_succ_le hj)).round e A S.fanIn m n w nine main hw
    apply Eq.mp _ h
    apply congrArg (fun T : Format => T.Bounded cap W)
    exact congrArg (fun fin => @Format.round _ _ _ _ _ e A fin S.fanIn m n w (stage S start w base t j))
      (Subsingleton.elim _ _)

/-- Roster length and per-row physical field bounds on every boundary and every inner stage. -/
theorem all_bounded (base : Format) (initial : base.Bounded cap W) :
    (∀ t, (epoch S start w base t).Bounded cap W) ∧
      ∀ t j, j ≤ S.rounds → (stage S start w base t j).Bounded cap W := by
  have outer (t : ℕ) : (epoch S start w base t).Bounded cap W := by
    induction t with
    | zero => exact initial
    | succ t ih =>
      rw [epoch_next]
      exact stage_from_epoch_bounded S start w nine main hw base t ih S.rounds le_rfl
  exact ⟨outer,fun t j hj => stage_from_epoch_bounded S start w nine main hw base t (outer t) j hj⟩

end Packing.Inherited.FrozenTape.ProgramSchemas

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSewnRecordMeasures
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Sewn

open CellPacketGeometry.History Shortening.PublicCapacity PackedHistoryCircuit.Normalized.SelectedSchedule

/-- The chronological roster has two opcode slots at every possible fragment. -/
theorem schema_length (n w : ℕ) : (schema n w).rows.length = 2*n := by
  simp [schema,List.length_flatMap,Nat.mul_comm]

/-- The reserved row pin type has exactly the roster length. -/
theorem row_card (n : ℕ) : Fintype.card (Row n) = 2*n := by simp [Row,Nat.mul_comm]

/-- The appended exterior section fits the same nine-field and word-width limits as final bindings. -/
theorem schema_bounded (n w : ℕ) {cap W : ℕ} (nine : 9≤cap) (width : w≤W) :
    (Format.ofSchema (schema n w)).Bounded cap W := by
  refine ⟨(schema_length n w).trans (row_card n).symm,fun r => ?_,fun _ => width⟩
  change (OAI.Computability.BorderVNP.Packing.Inherited.FrozenTape.Sewn.tags r.2).length ≤ cap
  simpa only [OAI.Computability.BorderVNP.Packing.Inherited.FrozenTape.Sewn.tags,List.length_ofFn] using (OAI.Computability.BorderVNP.Packing.Inherited.FrozenTape.Sewn.count_le r.2).trans nine

end Packing.Inherited.FrozenTape.Sewn

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalCubeDeclarationRoom
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

/-- The public declaration bound, including its reserved singleton slots, is
at most a fixed multiple of the actual padded volume. -/
theorem declarationCap_le_padded (n d blocks b h s : ℕ) (pos : 0 < h*b) :
    declarationCap n d blocks b h s ≤ (h*s+1)*padded n d blocks (h*b) := by
  have room := RoutingISA.CubeArena.declarationCap_le n d blocks b h s
  have unweighted : blocks*(d^(n+1))^2 ≤ padded n d blocks (h*b) :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ pos)
  calc
    _ ≤ _ := room
    _ ≤ padded n d blocks (h*b)*(h*s) + (d^(n+1))^2*(blocks*(h*b)) :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ unweighted) _
    _ = _ := by unfold padded; ring

end Cube.Physical

namespace Diagonal

open Filter TeamScales Crossing PackedHistoryCircuit.Normalized _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical

universe u

variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {extra E d Q A B j : ℕ}

/-- The uniform block rounding used by the physical packet embedding gives
a polynomial bound on all padded slots and room for every declaration code,
including the exclusive endpoint used by the native word decoder. -/
theorem JointSchedule.eventually_declaration_room {K : Type*} [Field K] (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{u} s (E+1) d Q A B j) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      let R := b.physical.teamsPred n+1
      let ξ := (s.τ:ℝ)/5
      let symbols := Cube.alphabet s.α n
      ∀ W : ℝ, W ≤ (R*exterior ξ r n : ℕ) →
        let blocks := blocksFor W (cube.h*cube.b) (symbols^(cube.pred+1))
        padded cube.pred symbols blocks (cube.h*cube.b) ≤ 5*(r*n+1)^2 ∧
          declarationCap cube.pred symbols blocks cube.b cube.h cube.width+1 < 2^b.physical.word n := by
  let C := (cube.h*cube.width+1)*5
  filter_upwards [b.eventually_placement cube 0,b.eventually_lengths 0,b.eventually_word_capacity (C+1) 2,
    eventually_ge_atTop 1] with n placement lengths words hn
  intro r R ξ symbols W budget blocks
  let Z := symbols^(cube.pred+1)
  let X := exterior ξ r n*R
  have room := placement.2.2.2.1
  change blocksFor (X:ℝ) (cube.h*cube.b) Z * (cube.h*cube.b) * Z^2 ≤ 5*X at room
  have mono : blocks ≤ blocksFor (X:ℝ) (cube.h*cube.b) Z := by
    apply blocksFor_mono
    simpa only [X,Nat.mul_comm R] using budget
  have pad : padded cube.pred symbols blocks (cube.h*cube.b) ≤ 5*X :=
    (Nat.mul_le_mul_right (Z^2) (Nat.mul_le_mul_right (cube.h*cube.b) mono)).trans room
  have one : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have teams : R ≤ n := by
    have upper := lengths.teams.2.trans (Real.rpow_le_rpow_of_exponent_le one
      (by linarith only [s.alpha_small] : 2*(s.α:ℝ) ≤ 1))
    rw [Real.rpow_one] at upper
    exact_mod_cast upper
  have τpos : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have lane : TeamScales.width n (1-ξ) ≤ n := by
    have exp : 1-ξ ≤ 1 := by dsimp only [ξ]; linarith only [τpos]
    have upper := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le one exp)
    simpa [TeamScales.width] using upper
  have nn : n ≤ r*n+1 := (Nat.le_mul_of_pos_left n (stretch_one b.ρ n)).trans (Nat.le_succ _)
  have total : X ≤ (r*n+1)^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul ((Nat.mul_le_mul_left r lane).trans (Nat.le_succ _)) (teams.trans nn)
  have bits := pad.trans (Nat.mul_le_mul_left 5 total)
  have cap := (declarationCap_le_padded cube.pred symbols blocks cube.b cube.h cube.width cube.block_pos).trans
    (Nat.mul_le_mul_left _ bits)
  have cap' : declarationCap cube.pred symbols blocks cube.b cube.h cube.width ≤ C*(r*n+1)^2 := by
    simpa only [C,Nat.mul_assoc] using cap
  have positive : 1 ≤ (r*n+1)^2 := Nat.pow_pos (Nat.succ_pos _)
  refine ⟨bits,lt_of_le_of_lt ?_ words.2.2.1⟩
  simpa only [Nat.add_mul,Nat.one_mul] using Nat.add_le_add cap' positive

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalCubePrimitiveScales
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales Crossing PackedHistoryCircuit.Normalized _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical

universe u
variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {extra E dlog Q A B j : ℕ}

/-- The rounded alphabet, exterior volume and block count used by the native
header installation have positive size. Its million-scaled team budget fits
the actual arithmetic word. -/
theorem JointSchedule.eventually_cube_primitives {K : Type*} [Field K] (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{u} s (E+1) dlog Q A B j) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      let R := b.physical.teamsPred n+1
      let ξ := (s.τ:ℝ)/5
      let symbols := Cube.alphabet s.α n
      let X := R*exterior ξ r n
      let blocks := blocksFor X (cube.h*cube.b) (symbols^(cube.pred+1))
      1 ≤ symbols ∧ symbols ≤ n ∧ R ≤ n ∧ 1 ≤ X ∧ X ≤ (r*n+1)^2 ∧
        0 < blocks ∧ 1000000 < 2^b.physical.word n ∧ 1000000*X < 2^b.physical.word n := by
  filter_upwards [b.eventually_lengths 0,b.eventually_word_capacity 1000000 2,eventually_ge_atTop 1]
    with n lengths room hn
  intro r R ξ symbols X blocks
  have one : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have τpos : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have xpos : 0 < 1-ξ := by dsimp only [ξ]; linarith only [s.alpha_small,s.tau_small]
  have sy : 0 < symbols := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by positivity : 0 < (n:ℝ)) _)
  have sb : symbols ≤ n := Nat.ceil_le.mpr ((Real.rpow_le_rpow_of_exponent_le one
    (by linarith only [s.alpha_small] : 3*(s.α:ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
  have teams : R ≤ n := by
    have bounded := lengths.teams.2.trans ((Real.rpow_le_rpow_of_exponent_le one
      (by linarith only [s.alpha_small] : 2*(s.α:ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
    exact_mod_cast bounded
  have lane : TeamScales.width n (1-ξ) ≤ n := by
    have upper := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le one
      (by dsimp only [ξ]; linarith only [τpos] : 1-ξ ≤ 1))
    simpa [TeamScales.width] using upper
  have lanePos : 1 ≤ TeamScales.width n (1-ξ) := Nat.le_floor (by simpa using Real.one_le_rpow one xpos.le)
  have hr := stretch_one b.ρ n
  have xp : 0 < X := Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos hr lanePos)
  have nn : n ≤ r*n+1 := (Nat.le_mul_of_pos_left n hr).trans (Nat.le_succ _)
  have size : X ≤ (r*n+1)^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul (teams.trans nn) ((Nat.mul_le_mul_left r lane).trans (Nat.le_succ _))
  have blockPos : 0 < blocks := Nat.ceil_pos.mpr (div_pos (by positivity)
    (Nat.cast_pos.mpr (Nat.mul_pos cube.block_pos (pow_pos (pow_pos sy _) _))))
  have million := (Nat.mul_le_mul_left 1000000 size).trans_lt room.2.2.1
  exact ⟨sy,sb,teams,xp,size,blockPos,(Nat.le_mul_of_pos_right _ xp).trans_lt million,million⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISACubeSelectedRoom
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open BorderVNP.Cube BorderVNP.Cube.Physical Filter

/-- One exponent covers every eligible input, independently of the public
allocation, literal contents, team count and realized history. -/
theorem uniform_exponent (n b h K s : ℕ) : ∃ e : ℕ, ∀ (z : ℕ) (p : Sizes), p.Le z →
    (p.selected n b h K s).stop ≤ (z+2)^e := by
  let I := (z : ℕ) × {p : Sizes // p.Le z}
  let z : I → ℕ := Sigma.fst
  let p : I → Sizes := fun i ↦ i.2.val
  have bounded (f : Sizes → ℕ) (H : ∀ i : I, f (p i) ≤ z i) : Poly z (fun i ↦ f (p i)) :=
    ⟨1,fun i ↦ (H i).trans (by simp)⟩
  have real := selected_arena (fun i ↦ (p i).base) (fun i ↦ (p i).symbols) (fun i ↦ (p i).traffic)
    (fun i ↦ (p i).cells) (fun i ↦ (p i).cables) (fun i ↦ (p i).maxRows) (fun i ↦ (p i).teams)
    (fun i ↦ (p i).cellStride) (fun i ↦ (p i).profile) n b h K s
    (bounded _ fun i ↦ i.2.property.1) (bounded _ fun i ↦ i.2.property.2.1)
    (bounded _ fun i ↦ i.2.property.2.2.1) (bounded _ fun i ↦ i.2.property.2.2.2.1)
    (bounded _ fun i ↦ i.2.property.2.2.2.2.1) (bounded _ fun i ↦ i.2.property.2.2.2.2.2.1)
    (bounded _ fun i ↦ i.2.property.2.2.2.2.2.2.1) (bounded _ fun i ↦ i.2.property.2.2.2.2.2.2.2)
  obtain ⟨e,he⟩ := real
  exact ⟨e,fun U P hp ↦ he ⟨U,P,hp⟩⟩

/-- On the diagonal's positive batch sizes, any fixed polynomial envelope on
the true primitive quantities gives room for the whole concrete memory layout.
The cutoff precedes the batch length, public arrays and profile. -/
theorem eventually_selected_word (n b h K s B D E : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ (r : ℕ) (p : Sizes), 1≤r → p.Le (B*(r*t+1)^D) →
      (p.selected n b h K s).stop < 2^((TeamScales.logWidth r t)^(E+2)) := by
  obtain ⟨e,he⟩ := uniform_exponent n b h K s
  filter_upwards [Diagonal.eventually_polynomial_words ((B+2)^e) (D*e) E] with t word
  intro r p hr hp
  let X := (r*t+1)^D
  have pos : 1≤X := Nat.one_le_pow _ _ (by omega)
  have extra : B*X+2≤(B+2)*X := by rw [Nat.add_mul]; omega
  have up := (he _ p hp).trans (Nat.pow_le_pow_left extra e)
  rw [mul_pow] at up
  exact up.trans_lt (by simpa only [X,← pow_mul] using word r hr)

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalCubeSelectedWorkspace
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open GeometryAdvice

/-- The demand stream is reserved before the geometry packet. Its candidate
count therefore fits the already checked geometry end, including empty rows. -/
theorem candidates_le_geometry_stop (dir : Packing.Directory.Layout) (next profile gates outputs width w : ℕ) :
    dir.candidates ≤ Allocation.stop (next+7*dir.candidates) profile gates outputs width w := by
  dsimp only [Allocation.stop,Allocation.packed,Allocation.dense,Allocation.dest,Allocation.temp]
  omega

theorem selectedSizes_bound {base symbols traffic cells cables candidates teams r n profile : ℕ}
    (hr : 1 ≤ r) (baseFit : base ≤ 2*r*n) (sy : symbols ≤ n) (volume : traffic ≤ (r*n+1)^2)
    (cs : cells ≤ r*n) (es : cables ≤ r*n) (cand : candidates ≤ base) (team : teams ≤ n) :
    (selectedSizes base symbols traffic cells cables candidates teams r n profile).Le (4*(r*n+1)^2) := by
  have rn : n ≤ r*n := Nat.le_mul_of_pos_left _ hr
  have sq : r*n ≤ (r*n+1)^2 := (Nat.le_succ _).trans (Nat.le_self_pow (by decide) _)
  have pair : symbols.choose 2 ≤ (r*n+1)^2 := by
    rw [Nat.choose_two_right,pow_two]
    apply (Nat.div_le_self _ _).trans
    exact Nat.mul_le_mul ((sy.trans rn).trans (Nat.le_succ _)) ((Nat.sub_le symbols 1).trans ((sy.trans rn).trans (Nat.le_succ _)))
  have stride : (r*n)^2 ≤ (r*n+1)^2 := Nat.pow_le_pow_left (Nat.le_succ (r*n)) 2
  have pos : 1 ≤ (r*n+1)^2 := Nat.pow_pos (Nat.succ_pos _)
  dsimp only [selectedSizes,Sizes.Le]
  rw [Nat.mul_assoc] at baseFit
  omega

end RoutingISA.CubeArena

namespace Diagonal

open Filter TeamScales Crossing Cover Packing PackedHistoryCircuit.Normalized
open PackedHistoryCircuit.Normalized.SelectedSchedule RoutingISA.CubeArena _root_.OAI.Computability.BorderVNP.Cube.Physical
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {extra E dlog Q A B j : ℕ}

set_option maxRecDepth 4000 in
/-- On the actual terminal cell and cable counts, one address word accommodates
the entire selected arena. The only placement input is the end of the concrete
geometry workspace, bounded by the selected cover workspace theorem. The row
extent covers the true compact directory for every placement. -/
theorem JointSchedule.eventually_selected_cube_workspace {K : Type*} [Field K] (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{u} s (E+1) dlog Q A B j) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let R := b.physical.teamsPred n+1
      let w := b.physical.word n
      let X := R*exterior ((s.τ:ℝ)/5) r n
      let symbols := Cube.alphabet s.α n
      let start := CoverScale.initialDepth (Epoch.Cube D) r n
      let V := CoverScale.sites (Epoch.Cube D) start
      let T := epochs s.τ n
      let cells := CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S start T)
      let cables := (boundary S start T).edges+4*(R*V)
      ∀ (dir : Directory.Layout) (next profile gates outputs width : ℕ),
        let base := GeometryAdvice.Allocation.stop (next+7*dir.candidates) profile gates outputs width w
        base ≤ 2*r*n →
        let sizes := selectedSizes base symbols X cells cables dir.candidates R r n profile
        let arena := sizes.selected cube.pred cube.b cube.h cube.copies cube.width
        0 < arena.header.d ∧ 0 < arena.header.blocks ∧ 1000000 < 2^w ∧ 1000000*X < 2^w ∧
          arena.stop < 2^w ∧ ∀ pp lp, (dir.directory pp lp).length+symbols.choose 2 ≤ arena.maxRows := by
  filter_upwards [b.eventually_cube_primitives cube,eventually_compiled_dimensions S s,
    eventually_selected_word cube.pred cube.b cube.h cube.copies cube.width 4 2 E,eventually_ge_atTop 1]
    with n scalars geometry selected hn
  intro r R w X symbols start V T cells cables dir next profile gates outputs width base baseFit sizes arena
  have hr := stretch_one b.ρ n
  have bounds := geometry r hr
  have small := bounds.2.2.1
  have teams := (b.sizes hn).1
  change R = TeamScales.teams s.α s.τ (S.fanIn^S.rounds) n at teams
  rw [← teams] at small
  change routingRows (boundary S start T) cells ((S.fanIn^S.rounds)^T*V) (R*V) ≤ r*n at small
  unfold routingRows CellAddressCircuit.count at small
  have cellFit : cells ≤ r*n := by omega
  have cableFit : cables ≤ r*n := by dsimp only [cables]; omega
  have tuple : sizes.Le (4*(r*n+1)^2) :=
    selectedSizes_bound hr baseFit scalars.2.1 scalars.2.2.2.2.1 cellFit cableFit
      (candidates_le_geometry_stop dir next profile gates outputs width w) scalars.2.2.1
  refine ⟨scalars.1,scalars.2.2.2.2.2.1,scalars.2.2.2.2.2.2.1,scalars.2.2.2.2.2.2.2,
    ?_,fun pp lp => Nat.add_le_add_right (dir.directory_length_le pp lp) _⟩
  exact selected r sizes hr tuple

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISASignedTaskArena
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally DiagonalTallyAllocation

/-- The sparse fragment and report ranges lie above all fixed cube operands. -/
theorem Layout.constants_le_before (l : Layout) : CubeConstants.arenaEnd l.cube.stop l.id ≤ l.before.start := by
  change l.fragments.start ≤ l.fragments.limit
  rw [l.fragments.footprint]
  omega

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISASignedArenaRate
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open DiagonalTallyAllocation Filter

/-- All addresses after the fixed finite cube tables fit a fixed cubic
polynomial in the actual source-format and sparse window maxima. -/
theorem Layout.end_le (l : Layout) (W u v k q : ℕ) (report : l.p.report.Le q)
    (cells : l.cube.cells ≤ q) (teams : l.cube.teams ≤ q) (cables : l.cube.cables ≤ q)
    (rows : l.cube.maxRows ≤ q) (params : l.p.parameters ≤ q)
    (scratch : l.p.scratchStride ≤ q) (burst : l.p.burstStride ≤ q)
    (word : W ≤ q) (query : u ≤ q) (guess : v ≤ q) (gates : k ≤ q) :
    l.endAddress W u v k ≤ CubeConstants.arenaEnd l.cube.stop l.id + 192*(q+1)^3 := by
  let x := CubeConstants.arenaEnd l.cube.stop l.id
  have fr : l.before.start ≤ x+32*(q+1)^2 :=
    l.fragments.polynomial_room cables rows cells scratch
  have pr : l.before.limit ≤ l.before.start+23*(q+1)^2 := l.before.polynomial_room report
  have stages : l.after.start = l.before.limit + 3*l.cube.cells+7*l.cube.cells+
      l.p.scratchStride*l.cube.cells+l.p.burstStride*l.cube.cells := rfl
  have hr := l.after.polynomial_room (K:=q) report
  have pair := Nat.mul_le_mul scratch cells
  have bpair := Nat.mul_le_mul burst cells
  have op : l.p.report.operands ≤ q*q+q+q := by
    unfold Bounds.operands
    have cg := Nat.mul_le_mul report.cells report.gadgets
    have hu := report.uses
    have hv := report.vertices
    omega
  have dim : l.dim ≤ 2*q := by unfold Layout.dim; have := report.gadgets; omega
  have td := Nat.mul_le_mul teams dim
  have dw := Nat.mul_le_mul dim word
  change l.after.fresh+2*l.p.report.operands+l.dim+l.cube.teams*l.dim+l.dim+l.dim+1+
    l.dim*W+1+2+u+v+k+(6+3*k+u) ≤ x + 192*(q+1)^3
  nlinarith only [fr,pr,hr,stages,pair,bpair,op,dim,td,dw,cells,query,guess,gates,
    Nat.zero_le (q*q*q),Nat.zero_le (q*q),Nat.zero_le q]

variable {ι : Type*} {scale : ι → ℕ}

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISASignedPhysicalRoomReader
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial ResidueEntryInput ResidueRates ResiduePins DiagonalResidueRAM
open VPVNP VPVNP.BurstRAM TeamScales TeamContraction.ProcessorSlots Filter
open scoped Classical

variable {F : Type*} [Field F] {D m : ℕ} {G : PaidIdentity F D m}
    {ι : Type} [Fintype ι] {aux : ι → F} {q l size : ℕ}
    {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField G aux q l size ord} {chart : AdvisedBranch common}
    [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]

variable {R r W pin : ℕ}

local notation "par" => pairedTableParameters (l+1) size
local notation "labels" => Fintype.card (G.Entry ⊕ ι)
local notation "query" => Board.Physical par pin W (G.Entry ⊕ ι)
local notation "guesses" reader => Guess (Fin par) (ChosenReader.gridRank reader)
  (Nat.clog 2 common.p+1) (Nat.clog 2 common.p)

/-- The combined physical input, private guess, gate and machine word counts
are bounded by the charge of this particular chosen board circuit. -/
theorem ChosenReader.dimensions_le_charge (reader : ChosenReader chart R r W W W pin) :
    Fintype.card query + Fintype.card (guesses reader) + reader.gates + W ≤ reader.charge := by
  let x : ReaderSizes := ⟨par,adviceGateBudget (2*(l+1)) l size,labels,W,pin,W,
    Module.finrank (ZMod common.p) chart.E,reader.gridRank,W,common.p,common.p^reader.power,
    chart.pinRadius R r,(common.p^reader.power-1)*chart.degreeSum,reader.gridCard⟩
  have u : Fintype.card query = x.publicBits := by simp [Board.Physical,ReaderSizes.publicBits,x]
  have v : Fintype.card (guesses reader) = x.guessBits := by
    simp [ReaderSizes.guessBits,ResidueEntryBudget.guessWidth,x]
  rw [u,v]
  change x.publicBits+x.guessBits+reader.gates+x.word ≤ x.stagedCharge reader.gates
  have square := Nat.le_self_pow (by decide : 2 ≠ 0) (x.publicBits+x.guessBits+reader.gates+x.word+1)
  dsimp only [ReaderSizes.stagedCharge]
  omega

variable [NeZero D] {S : PackedHistoryCircuit.Normalized.SiteSchedule G}
    {a extra E d Q A B j : ℕ} {s : EpochScales S a extra}

/-- A single length threshold gives the final signed allocator its linear
ceiling, uniformly before the field chart, scalar circuit, word operands,
and assigned term are chosen. The startup packet and the whole unary roster
in fact each fit within the batch itself. -/
theorem JointSchedule.eventually_reader_physical_room (b : JointSchedule s (E+1) d Q A B j)
    (f : ℕ → ℕ) (hf : PolynomiallyBounded f) (c k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ l, n = l+1 →
      let r := stretch b.ρ n
      let R := b.physical.teamsPred n+1
      let W := b.physical.word n
      let T := f (adviceScale b.σ b.ρ n)
      ∀ {size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
        {common : CommonField G aux q l size ord} (chart : AdvisedBranch common)
        [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
        (reader : ChosenReader chart R r W W W (T+6)),
        reader.charge ≤ c*(T+1)^k →
          reader.PhysicalRoom (r*n+1) ∧ reader.packetBitCount < r ∧
          R*(pairedTableParameters (l+1) size*Nat.clog 2 (r*(2*l+1)+1)) < r := by
  filter_upwards [b.physical.eventually_nativePackets (G:=G) (aux:=aux) (q:=q) f hf c k 1,
    b.eventually_word_capacity 1 1] with n packets words
  intro l eqn
  subst n
  intro r R W T size ord common chart prime alg reader bound
  let h := pairedTableParameters (l+1) size
  let u := Fintype.card (Board.Physical h (T+6) W (G.Entry ⊕ ι))
  let width := Nat.clog 2 (r*(2*l+1)+1)
  let loc : ReaderPlacement W := ⟨0,0,0,0,0,0,0,0,fun _ => 0⟩
  have paid := packets chart reader bound 0 0 0 0 0 loc.extension
  change 1*((reader.packetAt loc).bits.length+_+reader.charge+1+R*((h+labels)*W)) < r at paid
  rw [one_mul,reader.packetAt_length] at paid
  have costs := reader.dimensions_le_charge
  have hr := stretch_one b.ρ (l+1)
  have rn : r ≤ r*(l+1)+1 := (Nat.le_mul_of_pos_right r (Nat.succ_pos l)).trans (Nat.le_succ _)
  have wpos : 0 < W := by
    have cap : 1*(r*(l+1)+1)^1 < 2^W := words.2.2.1
    by_contra! bad
    rw [show W=0 by omega] at cap
    simp at cap
  have hw : width ≤ W := by
    apply LE.le.trans _ words.1
    rw [Shortening.PublicCapacity.public_logWidth]
    apply Nat.clog_mono_right
    change r*(2*l+1)+1 ≤ 2*(l+1)*r
    have pos : 1 ≤ r := hr
    nlinarith only [pos]
  have rect : R*(h*width) ≤ R*((h+labels)*W) :=
    Nat.mul_le_mul_left R (Nat.mul_le_mul (Nat.le_add_right ..) hw)
  have slots : R*(h*width) < r := by omega
  have us : u = 2*((h+2)*(T+6))+(h+labels)*W := by simp [u]
  have dims : h+labels ≤ u := (Nat.le_mul_of_pos_right _ wpos).trans (us ▸ Nat.le_add_left ..)
  change u + _ + reader.gates + W ≤ reader.charge at costs
  refine ⟨⟨?_,?_,?_,show u ≤ _ by omega,?_,?_,show (h+2)*(T+6) ≤ _ by omega,?_,hw,slots.le.trans rn⟩,?_,slots⟩
  all_goals omega

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryPaidBoxShape
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.BoxRoster

open Crossing CellSparse Shortening Shortening.StaticRows Shortening.CombiningStep
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m) (number : e.Entry → ℕ)

private theorem template_known (t : TemplateSite e) : Known e number (template e number t) := by
  rcases t with _ | u | ⟨a,v⟩
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr ⟨a,v,rfl⟩

private theorem sewn_known {s n : ℕ} (base : Fin s → List (List Factor)) (h : ∀ i, Known e number (base i))
    (i : Fin (siteCapacity e s n)) : Known e number (sewn e number base i) := by
  unfold sewn
  split
  · exact h _
  · exact template_known e number _

/-- A fixed inner sequence preserves the zero-or-one-paid-table classification. -/
theorem steps_known {b k : ℕ} {V : ℕ → ℕ} (seeds : Fin b → ℕ)
    (rect : ∀ i : Fin b, V (i.val+1)=siteCapacity e (k*V i.val) (seeds i))
    (base : Fin (V 0) → List (List Factor)) (h : ∀ i, Known e number (base i)) (j : ℕ) (r : Fin (V j)) :
    Known e number (steps e number seeds rect base j r) := by
  induction j with
  | zero => exact h r
  | succ j ih =>
    rw [steps]
    split
    · exact sewn_known e number _ (fun _ => ih _) _
    · exact Or.inl rfl

end Packing.Inherited.BoxRoster

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited CellSparse EnrichedOuter Diagonal.ExternalSew
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
    (start : ℕ) (number : e.Entry → ℕ)

/-- Every slot of the canonical erased outer history is either empty or the
genuine one-copy body of a specific paid template of the fixed identity. -/
theorem historyRoster_known (t : ℕ) (i : Fin (boundaryShape S start t).sites) :
    BoxRoster.Known e number (historyRoster S start number (fun _ => []) t i) := by
  induction t with
  | zero => exact Or.inl rfl
  | succ t ih =>
    rw [historyRoster]
    apply BoxRoster.steps_known
    intro j
    unfold BoxRoster.subdivided
    split
    · exact ih _
    · exact Or.inl rfl

end PackedHistoryCircuit.Normalized.SelectedSchedule

namespace Diagonal.ExternalSew

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited CellSparse PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : PackedHistoryCircuit.Normalized.SiteSchedule e}
    {start T : ℕ} (dir : Directory.Layout) (count : dir.entries=(fan S)^T*dir.sites) (number : e.Entry → ℕ)
    (pos : 0<(SelectedSchedule.boundaryShape S start T).sites)

/-- The actual immutable box list is empty, one paid table, or one opaque
original delivery key. It never contains a copy-expanded payload. -/
theorem scheduledBoxes_cases (i : Fin (SelectedSchedule.boundaryShape S start T).sites) :
    let bs := scheduledBoxes dir count number pos i
    bs=[] ∨ (∃ a v, bs=[.inl [PaidBox.tableFactor e number a v]]) ∨ ∃ j, bs=[.inr j] := by
  intro bs
  dsimp only [bs,scheduledBoxes]
  cases Function.partialInv _ i with
  | some j => exact Or.inr (Or.inr ⟨j,rfl⟩)
  | none =>
    rcases SelectedSchedule.historyRoster_known S start number T i with hx | ⟨a,v,hx⟩
    · exact Or.inl (by rw [hx]; rfl)
    · exact Or.inr (Or.inl ⟨a,v,by rw [hx]; rfl⟩)

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryBoxVolume
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited FrozenTape CellSparse PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter
open CellPacketGeometry CellPacketGeometry.SiteWords CellPacketGeometry.History
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : PackedHistoryCircuit.Normalized.SiteSchedule e}
    {start T : ℕ} (dir : Directory.Layout) (count : dir.entries=(fan S)^T*dir.sites) (number : e.Entry → ℕ)
    (pos : 0<(SelectedSchedule.boundaryShape S start T).sites)

local notation "sites" => (SelectedSchedule.boundaryShape S start T)
local notation "boxes" => scheduledBoxes dir count number pos

/-- A padded original/public site carries at most one box descriptor. -/
theorem scheduledBoxes_count : (∑ i, (boxes i).length) ≤ (sites).sites := by
  have bound (i : Fin (sites).sites) : (boxes i).length ≤ 1 := by
    rcases scheduledBoxes_cases dir count number pos i with h | ⟨_,_,h⟩ | ⟨_,h⟩ <;> simp [h]
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,mul_one] using
    Finset.sum_le_sum (s:=Finset.univ) (fun i _ => bound i)

/-- The emitted public table words are bounded without charging any byte of
the separately received original factor descriptions. -/
theorem scheduledBoxes_words : (∑ i, (boxWords (boxes i)).length) ≤ BoxRoster.paidWordLimit e*(sites).sites := by
  have bound (i : Fin (sites).sites) : (boxWords (boxes i)).length ≤ BoxRoster.paidWordLimit e := by
    rcases scheduledBoxes_cases dir count number pos i with h | ⟨a,v,h⟩ | ⟨j,h⟩
    · rw [h]; exact Nat.zero_le _
    · rw [h]; exact BoxRoster.paidBoxWords_le e number a v
    · rw [h]; exact Nat.zero_le _
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm] using
    Finset.sum_le_sum (s:=Finset.univ) (fun i _ => bound i)

variable {C g digits : ℕ} {R B U V : Type} (old : Schema R B) (last : Schema U V)

/-- Complete sparse source charge for the true frozen and final record tapes,
the opaque-pointer column and the signed report layout, including the spare. -/
theorem scheduledBoxes_sourceVolume :
    sourceVolume old last boxes (FinalReports.Spare.reports (C:=C) (g:=g) (digits:=digits) (E:=Fin dir.entries)) ≤
      (3+BoxRoster.paidWordLimit e)*(1+(sites).sites+C*(1+g*(1+digits))+
        old.rows.length+tagWords old+last.rows.length+tagWords last+dir.entries) := by
  rw [FinalReports.Spare.sourceVolume_eq,Fintype.card_fin]
  let mass := 1+(sites).sites+C*(1+g*(1+digits))+old.rows.length+tagWords old+last.rows.length+tagWords last+dir.entries
  have descriptors := scheduledBoxes_count dir count number pos
  have words := scheduledBoxes_words dir count number pos
  have layout : C*(1+g*(1+digits)) = C+C*g+C*g*digits := by ring
  have smaller : (sites).sites ≤ mass := by dsimp [mass]; omega
  have large := Nat.mul_le_mul_left (BoxRoster.paidWordLimit e) smaller
  change _ ≤ (3+BoxRoster.paidWordLimit e)*mass
  rw [Nat.add_mul]
  dsimp only [mass] at large ⊢
  omega

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalSignedProfileClock
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Branch Crossing VPVNP BurstRAM TeamScales TeamContraction TeamContraction.ProcessorSlots RoutingISA
open PackedHistoryCircuit.Normalized
open scoped Classical

universe u
variable {D m : ℕ} [NeZero D] {F : Type} [Field F] {e : PaidIdentity F D m} {S : SiteSchedule e}
    {a extra E dlog Q A B j : ℕ} {s : EpochScales S a extra}
    {ι : Type} [Fintype ι] {aux : ι → F} {q : ℕ}

private theorem eventually_exterior_ticks {ξ : ℝ} (positive : 0 < ξ) (factor : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, factor*exterior ξ r n ≤ ticks ξ r n := by
  filter_upwards [eventually_rpow_gap (show 1-ξ < 1-ξ/2 by linarith) factor] with n bound
  intro r
  apply Nat.le_floor
  have low := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) (1-ξ))
  change ((width n (1-ξ)):ℝ) ≤ _ at low
  simp only [exterior,Nat.cast_mul]
  calc
    _ = (r:ℝ)*((factor:ℝ)*(width n (1-ξ):ℝ)) := by ring
    _ ≤ (r:ℝ)*((factor:ℝ)*(n:ℝ)^(1-ξ)) := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg r)

/-- Any fixed share of the team clock pays for the real signed reader boot,
all broadcast comparisons, the full team pin scan and the geometry interpreter.
The measured geometry time includes the reserved, physically lowered gates. -/
theorem JointSchedule.eventually_signed_profile_clock (b : JointSchedule.{u} s (E+1) dlog Q A B j)
    (adv : ℕ → ℕ) (poly : PolynomiallyBounded adv) (c k factor : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let W := b.physical.word n
      let R := b.physical.teamsPred n+1
      let T := adv (adviceScale b.σ b.ρ n)
      let ξ := (s.τ:ℝ)/5
      ∀ {l size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
        {common : CommonField e aux q l size ord} (chart : AdvisedBranch common)
        [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
        (reader : ChosenReader chart R r (b.physical.multBits n) (b.physical.tally n) W (T+6)),
        reader.charge ≤ c*(T+1)^k →
        ∀ (loc : ReaderPlacement W) (f : BroadcastFrame) (frame geometry : ℕ), f.Fits W frame →
          f.processors = r → f.teams = R → f.link = link ξ R n →
          geometry ≤ r*width n (95/100:ℝ) →
          let p := reader.packetAt loc
          factor*(jointBudget p.bits.length W+f.readTicks+2+((pinSetup.slots+17*(r*literal s.α n)+1)+geometry)) ≤
            ticks ξ r n := by
  have hα : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have hτ : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have gap : (s.τ:ℝ)/5 < (s.α:ℝ)/3 := by linarith [s.tau_small]
  filter_upwards [b.physical.eventually_nativePackets (G := e) (aux := aux) (q := q) adv poly c k 1,
    eventually_literals_le gap 17,eventually_exterior_ticks (show 0 < (s.τ:ℝ)/5 by positivity) (500*factor),
    eventually_ge_atTop 1] with n packets lits time hn
  intro r W R T ξ l size ord common chart _ _ reader charge loc f frame geometry fit procs teams peer geo p
  have jp := packets chart reader charge loc.valuation loc.entry loc.row loc.column loc.totals loc.extension
  change 1*(p.bits.length+jointBudget p.bits.length W+_+1+_) < r at jp
  have read := f.readTicks_le_exterior fit ξ n (teams ▸ peer)
  rw [procs,teams] at read
  have positive : 0 < link ξ R n := peer ▸ fit.width
  have count : R ≤ width n (1-ξ) := (Nat.div_pos_iff.mp positive).2
  have hr : 1 ≤ r := stretch_one ..
  have xr : r ≤ exterior ξ r n := Nat.le_mul_of_pos_right _ (by have : 1 ≤ R := Nat.succ_pos _; omega)
  have xt : R ≤ exterior ξ r n := count.trans (Nat.le_mul_of_pos_left _ hr)
  have once : 17*(r*literal s.α n) ≤ exterior ξ r n := by rw [← Nat.mul_assoc]; exact lits r
  have wg : width n (95/100:ℝ) ≤ width n (1-ξ) := Nat.floor_mono
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : 1 ≤ (n:ℝ))
      (by dsimp only [ξ]; linarith [s.tau_small,s.alpha_small]))
  have gc : geometry ≤ exterior ξ r n := geo.trans (Nat.mul_le_mul_left r wg)
  have fixed : pinSetup.slots ≤ 100 := by decide
  have bound : jointBudget p.bits.length W+f.readTicks+2+((pinSetup.slots+17*(r*literal s.α n)+1)+geometry)
      ≤ 500*exterior ξ r n := by omega
  calc
    _ ≤ factor*(500*exterior ξ r n) := Nat.mul_le_mul_left factor bound
    _ = (500*factor)*exterior ξ r n := by ring
    _ ≤ _ := time r

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalCommonRouteHeader
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.JointHeader.PositiveFields

open _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical _root_.OAI.Computability.BorderVNP.Cube.RouteRecords TeamContraction.ProcessorSlots

/-- The encoded branch and the raw native parse use exactly the same full
header width. The three parsed fields exhaust the transmitted positions after the branch bit. -/
theorem emitted_length {a d cap teams dim reserve : ℕ} (profile : Fin reserve → Bool)
    (raw : Broadcast a d cap) (tally : ℕ) (claims : Fin teams → Fin dim → ℕ) :
    (emittedHeader profile raw tally claims 0).length = width reserve a d cap teams dim tally := by
  rw [emittedHeader_length,width]
  omega

/-- At an admitted length, the public width of the raw input header is bounded
before any encoded word, branch selector or subtotal has been chosen. -/
theorem width_le_of_packet {α : ℝ} {a n r teams dim tally w pin cap reserve rest : ℕ}
    (fit : HeaderFitsAt α a n) (hr : 1 ≤ r) (profile : (reserve:ℝ) ≤ r*(n:ℝ)^(19/20:ℝ))
    (p : ReferencePacket w pin) (room : p.bits.length+rest+1+teams*(dim*tally) ≤ r) (capFit : cap < 2^w) :
    (width reserve a (alphabet α n) cap teams dim tally : ℝ) ≤ r*(n:ℝ)^(24/25:ℝ) := by
  have bound := header_room_of_packet p room
  let raw : Broadcast a (alphabet α n) cap := ⟨fun _ => false,fun _ _ _ => false⟩
  let bits : Fin reserve → Bool := fun _ => false
  let claim : Fin teams → Fin dim → ℕ := fun _ _ => 0
  rw [← emitted_length bits raw tally claim]
  exact fit (extra := 0) hr (by simpa using profile) capFit bound.1 bound.2 bits raw claim

end TeamContraction.JointHeader.PositiveFields

namespace Diagonal

open Filter TeamScales Crossing Branch VPVNP VPVNP.BurstRAM
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open TeamContraction.JointHeader TeamContraction.ProcessorSlots _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical

open scoped Classical

universe u
variable {D m : ℕ} [NeZero D] {F : Type u} [Field F] {e : PaidIdentity F D m} {S : SiteSchedule e}
variable {extra E dlog Q A B j : ℕ} {ι : Type} [Fintype ι] {aux : ι → F} {q : ℕ}

set_option maxRecDepth 4000 in
/-- Choose the same calibrated packet reservation for all physical terminal
histories and then bound the full positive header of every actual field
reader. The threshold is chosen before the ground field, curve and payload. -/
theorem JointSchedule.eventually_common_route_header {K : Type*} [Field K] (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{u} s (E+1) dlog Q A B j)
    (f : ℕ → ℕ) (hf : PolynomiallyBounded f) (c k : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let T := f (adviceScale b.σ b.ρ n)
      let R := b.physical.teamsPred n+1
      let symbols := Cube.alphabet s.α n
      let X := R*exterior ((s.τ:ℝ)/5) r n
      let blocks := blocksFor X (cube.h*cube.b) (symbols^(cube.pred+1))
      let cap := declarationCap cube.pred symbols blocks cube.b cube.h cube.width
      let reserve := SeedPlan.profileReserve r n
      let tally := b.physical.tally n
      cap+1 < 2^b.physical.word n ∧
      ∀ {l size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))} {common : CommonField e aux q l size ord}
        (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
        (reader : ChosenReader chart R r (b.physical.multBits n) tally (b.physical.word n) (T+6)),
        reader.charge ≤ c*(T+1)^k →
        let dim := pairedTableParameters (l+1) size+Fintype.card (e.Entry ⊕ ι)
        let len := PositiveFields.width reserve cube.pred symbols cap R dim tally
        0 < len ∧ (len:ℝ) ≤ r*(n:ℝ)^(24/25:ℝ) ∧
          ∀ bits : List Bool, bits.length = len → bits.head? = some true →
            ∃! p : PositiveFields reserve cube.pred symbols cap R dim tally, p.bits = bits := by
  filter_upwards [s.eventually_routed_headers,b.eventually_declaration_room cube,eventually_ge_atTop 1,
    b.physical.eventually_nativePackets (G := e) (aux := aux) (q := q) f hf c k 1] with n header decl hn native
  intro r T R symbols X blocks cap reserve tally
  have word : cap+1 < 2^b.physical.word n := (decl X le_rfl).2
  refine ⟨word,?_⟩
  intro l size ord common chart prime alg reader charge dim len
  let packet := reader.nativePacket 0 0 0 0 0 (fun _ => 0)
  have budget := native chart reader charge 0 0 0 0 0 (fun _ => 0)
  change 1*(packet.bits.length+jointBudget packet.bits.length (b.physical.word n)+reader.charge+1+R*(dim*tally)) < r at budget
  have enough : packet.bits.length+(jointBudget packet.bits.length (b.physical.word n)+reader.charge)+1+R*(dim*tally) ≤ r := by omega
  have profile : (reserve:ℝ) ≤ r*(n:ℝ)^(19/20:ℝ) := by
    exact (Nat.floor_le (by positivity : 0 ≤ (r:ℝ)*(n:ℝ)^(92/100:ℝ))).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
        (by exact_mod_cast hn : (1:ℝ) ≤ n) (by norm_num)) (by positivity))
  exact ⟨by dsimp only [len,PositiveFields.width]; omega,
    PositiveFields.width_le_of_packet header.1 (stretch_one ..) profile packet enough (Nat.lt_of_succ_lt word),
    fun bits size tag => PositiveFields.unique_parse bits size tag⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalCubeStartupWorkspace
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales Crossing Cover Packing PackedHistoryCircuit.Normalized
open PackedHistoryCircuit.Normalized.SelectedSchedule RoutingISA.CubeArena
open TeamContraction.ProcessorSlots _root_.OAI.Computability.BorderVNP.Cube.Physical
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {a extra E dlog Q A B j : ℕ}

/-- The complete common prefix alone fits a rounded physical link before any
route table or private payload is formed. -/
theorem JointSchedule.eventually_startup_header {s : EpochScales S a extra}
    (b : JointSchedule.{u} s E dlog Q A B j) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      ∀ len : ℕ, (len:ℝ) ≤ r*(n:ℝ)^(24/25:ℝ) → len ≤ r*b.physical.link n := by
  have pos : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have fit := Routing.eventually_fit_block (α := s.α) (ξ := (s.τ:ℝ)/5) (by positivity)
    (by linarith only [s.tau_small,s.alpha_small])
  filter_upwards [b.eventually_lengths 0,fit,eventually_ge_atTop 1] with n lengths small hn
  intro r len header
  let R := b.physical.teamsPred n+1
  have hR : 2 < R := lengths.teams.1
  let zero : Fin R → Fin R → ℕ := fun _ _ => 0
  let team : Fin R := ⟨0,by omega⟩
  have bound := small r R len hR (stretch_one ..) lengths.teams.2 header zero
    (fun u => by simp [Routing.demand,zero]) team team
  have eq : b.physical.link n = TeamScales.link ((s.τ:ℝ)/5) R n := by
    dsimp only [R]
    rw [(b.sizes hn).1]
    rfl
  rw [eq]
  omega

set_option maxRecDepth 4000 in
/-- The startup arena, true seven-word demand reservation, compiled geometry
scratch, and selected cube arena fit at one threshold. Only the physical slot
and geometry-packet inputs enter the estimate. The budget precedes every
actual geometry output or data placement. -/
theorem JointSchedule.eventually_cube_startup_workspace {K : Type*} [Field K] (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{u} s (E+1) dlog Q A B j) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let R := b.physical.teamsPred n+1
      let w := b.physical.word n
      let ξ := (s.τ:ℝ)/5
      let X := R*exterior ξ r n
      let symbols := Cube.alphabet s.α n
      let start := CoverScale.initialDepth (Epoch.Cube D) r n
      let V := CoverScale.sites (Epoch.Cube D) start
      let T := epochs s.τ n
      let cells := CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S start T)
      let cables := (boundary S start T).edges+4*(R*V)
      ∀ (dir : Directory.Layout) (len copied slots profile gates outputs width : ℕ),
        (len:ℝ) ≤ r*(n:ℝ)^(24/25:ℝ) → copied ≤ r → 0 < slots → r*literal s.α n ≤ slots →
        slots ≤ r*n → dir.teams = R → dir.processors = r → dir.entries = (epochCopies S)^T*V →
        dir.fields ≤ 2 → dir.block = blockWidth slots V → dir.literal = literal s.α n → 1 ≤ width →
        GeometryAdviceRate.packetWords gates profile outputs width*w ≤ r*TeamScales.width n (95/100:ℝ) →
        let initial : StartupArena := ⟨R,r,literal s.α n,b.physical.link n,len,copied⟩
        let base := GeometryAdvice.Allocation.stop (initial.next+7*dir.candidates) profile gates outputs width w
        let sizes := selectedSizes base symbols X cells cables dir.candidates R r n profile
        let arena := sizes.selected cube.pred cube.b cube.h cube.copies cube.width
        initial.frame+112 ≤ initial.next ∧ base ≤ 2*r*n ∧ 0 < arena.header.d ∧ 0 < arena.header.blocks ∧
          1000000 < 2^w ∧ 1000000*X < 2^w ∧ arena.stop < 2^w ∧
          ∀ pp lp, (dir.directory pp lp).length+symbols.choose 2 ≤ arena.maxRows := by
  have ha : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have ht : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have space := eventually_cover_workspace_fields (Epoch.Cube D) ha s.alpha_small ht s.tau_small
    (epochCopies_pos S) s.copy_rate
  filter_upwards [b.eventually_startup_header,b.eventually_selected_cube_workspace cube,space,
    b.eventually_word_capacity 1 1,eventually_ge_atTop 1] with n headerRoom cubeRoom cover word hn
  intro r R w ξ X symbols start V T cells cables dir len copied slots profile gates outputs width lenFit
    copiedFit slotsPos slotsLo slotsHi nt nr ne nf nb nl widthPos charged initial base sizes arena
  have hr := stretch_one b.ρ n
  have count := (b.sizes hn).1
  change R = TeamScales.teams s.α s.τ (epochCopies S) n at count
  have hl : b.physical.link n = TeamScales.link ξ R n := by rw [count]; rfl
  have one : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have blockExp : 0 ≤ 1-ξ/3 := by dsimp only [ξ]; linarith only [s.tau_small,s.alpha_small]
  have blockPos : 1 ≤ block ξ n := Nat.le_floor (by simpa using Real.one_le_rpow one blockExp)
  have positiveW : 1 ≤ w := by
    have wide := word.2.2.1
    change 1*(r*n+1)^1 < 2^w at wide
    by_contra! bad
    rw [show w = 0 by omega,pow_zero,pow_one,one_mul] at wide
    omega
  let actual : StartupArena := ⟨TeamScales.teams s.α s.τ (epochCopies S) n,r,literal s.α n,
    TeamScales.link ξ (TeamScales.teams s.α s.τ (epochCopies S) n) n,len,copied⟩
  have identical : initial = actual := by dsimp only [initial,actual]; rw [hl,count]
  have enough : len ≤ r*actual.link := by simpa only [actual,← count,← hl] using headerRoom len lenFit
  have support := cover r len copied w slots profile gates outputs width dir hr slotsPos slotsLo slotsHi
    (nt.trans count) nr ne nf nb nl enough (copiedFit.trans (Nat.le_mul_of_pos_right _ blockPos)) word.1
    widthPos positiveW charged
  change actual.frame+112 ≤ actual.next ∧ GeometryAdvice.Allocation.stop (actual.next+7*dir.candidates)
    profile gates outputs width w ≤ 2*r*n ∧ _ at support
  rw [← identical] at support
  exact ⟨support.1,support.2.1,cubeRoom dir initial.next profile gates outputs width support.2.1⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalCubePublicationRoom
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales Crossing Cover Packing PackedHistoryCircuit.Normalized
open PackedHistoryCircuit.Normalized.SelectedSchedule TeamContraction.ProcessorSlots
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {a extra E dlog Q A B j : ℕ} {s : EpochScales S a extra}

/-- The true initial cover supplies at least one tile per processor, while
the number of inherited bundles never exceeds the physical team count. -/
theorem JointSchedule.eventually_directory_cover (b : JointSchedule.{u} s E dlog Q A B j) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      let V := CoverScale.sites (Epoch.Cube D) (CoverScale.initialDepth (Epoch.Cube D) r n)
      r ≤ V ∧ V ≤ r*n ∧ (epochCopies S)^(epochs s.τ n) ≤ b.physical.teamsPred n+1 := by
  filter_upwards [b.eventually_lengths 0,eventually_rpow_gap (by norm_num : (0:ℝ) < 9/10)
    (CoverScale.factor (Epoch.Cube D)),eventually_ge_atTop 1] with n length cut hn
  intro r V
  rw [Real.rpow_zero,mul_one] at cut
  have fpos : (0:ℝ) < CoverScale.factor (Epoch.Cube D) := by
    exact_mod_cast zero_lt_one.trans (CoverScale.one_lt_factor (Epoch.Cube D))
  have low : (r:ℝ) ≤ V := ((le_div_iff₀ fpos).mpr (mul_le_mul_of_nonneg_left cut (by positivity))).trans
    length.cover.2.2.1.le
  have one : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have high := length.cover.2.2.2.1.trans (mul_le_mul_of_nonneg_left
    ((Real.rpow_le_rpow_of_exponent_le one (by norm_num : (9/10:ℝ) ≤ 1)).trans_eq (Real.rpow_one _)) (Nat.cast_nonneg r))
  have copies : 1 ≤ TeamScales.width n s.α := by
    have αpos : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
    apply Nat.le_floor
    simpa using Real.one_le_rpow one αpos.le
  refine ⟨by exact_mod_cast low,by exact_mod_cast high,?_⟩
  rw [(b.sizes hn).1]
  exact Nat.le_mul_of_pos_left _ copies

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalSignedBlankLayout
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Branch Crossing VPVNP TeamScales TeamContraction JointHeader Routing
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical
open scoped Classical

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {e : PaidIdentity F D m} {S : SiteSchedule e}
    {extra E dlog Q A B j : ℕ} (cube : FixedCube K) {s : EpochScales S (cube.pred+1) extra}
    {ι : Type} [Fintype ι] {aux : ι → F} {q : ℕ}

/-- The same fixed header fits every chart reader at all sufficiently large
lengths. A preliminary layout has zero traffic and this positive header
extent, fixed before either input pin or a routed private assignment. Every
later true routing layout of this extent yields exactly the same header-only
exterior on the original physical wires. -/
theorem JointSchedule.eventually_blank_signed_layout (b : JointSchedule.{0} s (E+1) dlog Q A B j)
    (adv : ℕ → ℕ) (poly : PolynomiallyBounded adv) (c k : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let R := b.physical.teamsPred n
      let T := adv (adviceScale b.σ b.ρ n)
      let symbols := alphabet s.α n
      let X := (R+1)*exterior ((s.τ:ℝ)/5) r n
      let blocks := blocksFor X (cube.h*cube.b) (symbols^(cube.pred+1))
      let cap := declarationCap cube.pred symbols blocks cube.b cube.h cube.width
      let reserve := SeedPlan.profileReserve r n
      let tally := b.physical.tally n
      ∀ {l size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
        {C : CommonField e aux q l size ord} (chart : AdvisedBranch C)
        [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
        (reader : ChosenReader chart (R+1) r (b.physical.multBits n) tally (b.physical.word n) (T+6)),
        reader.charge ≤ c*(T+1)^k →
        let dim := pairedTableParameters (l+1) size+Fintype.card (e.Entry ⊕ ι)
        let len := PositiveFields.width reserve cube.pred symbols cap (R+1) dim tally
        ∃ blank : WireLayout (R+1) r (b.physical.link n),
          blank.header = len ∧ 0<blank.header ∧ blank.width=(fun _ _ => 0) ∧
          ∀ (later : WireLayout (R+1) r (b.physical.link n)) (same : later.header=blank.header)
            (bits : List Bool) (old : bits.length=blank.header),
            exterior blank bits old (fun _ _ _ => false) =
              exterior later bits (old.trans same.symm) (fun _ _ _ => false) := by
  filter_upwards [b.eventually_lengths 0,b.eventually_startup_header,
    b.eventually_common_route_header (aux := aux) (q := q) cube adv poly c k] with n bounds fits header
  intro r R T symbols X blocks cap reserve tally l size ord C chart _ _ reader paid dim len
  have actual := header.2 chart reader paid
  have room : len ≤ r*b.physical.link n := fits _ actual.2.1
  let blank := headerOnly (List.replicate len false) bounds.teams.1 (by simpa using room)
  have length : blank.header=len := List.length_replicate
  refine ⟨blank,length,length.symm ▸ actual.1,rfl,?_⟩
  intro later same bits old
  exact (exterior_zero blank bits old).trans (exterior_zero later bits (old.trans same.symm)).symm

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISASignedSelectedRoom
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open BorderVNP.Cube BorderVNP.Cube.Tally Filter

/-- Every native stage through the final actual residue reader has its entire
address space below the physical word bound. The same cutoff works for all
batch sizes and length-only public layouts at the selected geometric and
curve-size ceilings. -/
theorem eventually_signed_word (n b h K s C D E : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ r : ℕ, 1 ≤ r →
      let S := C*(r*t+1)^D
      ∀ (p : CubeArena.Sizes) (l : Layout) (W u v gates : ℕ), p.Le S →
        l.cube = p.selected n b h K s → l.ScalarRoom W u v gates S →
        l.endAddress W u v gates < 2^((TeamScales.logWidth r t)^(E+2)) := by
  obtain ⟨e,he⟩ := CubeArena.uniform_exponent n b h K s
  let table := 2+(CubeConstants.recipes n b h K s).length+2^(argumentWidth n b h K s)
  let A := (C+2)^e+table+192*(C+1)^3
  let F := max (D*e) (D*3)
  filter_upwards [Diagonal.eventually_polynomial_words A F E] with t room
  intro r hr S p l W u v gates sizes geometry fit
  let z := r*t+1
  let P := z^D
  have zp : 0 < z := by dsimp [z]; omega
  have hp : 1 ≤ P := Nat.one_le_pow _ _ zp
  have xs : S+2 ≤ (C+2)*P := by change C*P+2 ≤ _; rw [Nat.add_mul]; omega
  have ys : S+1 ≤ (C+1)*P := by change C*P+1 ≤ _; rw [Nat.add_mul]; omega
  have cubed : l.cube.stop ≤ (C+2)^e*z^F := by
    rw [geometry]
    have q := (he S p sizes).trans (Nat.pow_le_pow_left xs e)
    rw [mul_pow] at q
    exact q.trans (Nat.mul_le_mul_left _ (show P^e≤z^F by
      dsimp only [P,F]; rw [← pow_mul]; exact Nat.pow_le_pow_right zp (le_max_left _ _)))
  have cost : 192*(S+1)^3 ≤ (192*(C+1)^3)*z^F := by
    have q := Nat.pow_le_pow_left ys 3
    rw [mul_pow] at q
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (q.trans (Nat.mul_le_mul_left _ (show P^3≤z^F by
      dsimp only [P,F]; rw [← pow_mul]; exact Nat.pow_le_pow_right zp (le_max_right _ _))))
  have shapes : l.cube.n=n ∧ l.cube.b=b ∧ l.cube.h=h ∧ l.cube.K=K ∧ l.cube.s=s := by
    rw [geometry]; exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  have size : CubeConstants.arenaEnd l.cube.stop l.id = l.cube.stop+table := by
    simp only [CubeConstants.arenaEnd,CubeConstants.idBase,CubeConstants.ids,List.length_ofFn,
      shapes.1,shapes.2.1,shapes.2.2.1,shapes.2.2.2.1,shapes.2.2.2.2,table,Nat.add_assoc]
  have counts : l.cube.cells ≤ S ∧ l.cube.teams ≤ S ∧ l.cube.cables ≤ S ∧ l.cube.maxRows ≤ S := by
    rw [geometry]; exact ⟨sizes.2.2.2.1,sizes.2.2.2.2.2.2.1,sizes.2.2.2.2.1,sizes.2.2.2.2.2.1⟩
  have actual := l.end_le W u v gates S fit.reports counts.1 counts.2.1 counts.2.2.1 counts.2.2.2
    fit.parameters fit.scratch fit.burst fit.word fit.query fit.choices fit.gates
  rw [size] at actual
  have constant : table ≤ table*z^F := Nat.le_mul_of_pos_right _ (Nat.pow_pos zp)
  apply (actual.trans _).trans_lt (room r hr)
  change _ ≤ A*z^F
  dsimp only [A]
  rw [Nat.add_mul,Nat.add_mul]
  omega

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISASignedPhysicalRoomRate
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open BorderVNP.Cube BorderVNP.Cube.Tally

private theorem vertex_before_stop (c : CubeArena.Layout) : c.vertexCap ≤ c.stop := by
  obtain ⟨_,_,v,p,b,s⟩ := c.separated
  omega

/-- A single polynomial envelope covers the chosen geometry, all report
slots and the private scratch and burst windows. The coefficients depend
only on the fixed cube format. -/
theorem parameters_polynomial (dim b h K sym : ℕ) :
    ∃ C D : ℕ, ∀ (n z : ℕ) (p : CubeArena.Sizes), 1 ≤ z → n+1 ≤ z → p.Le (4*z^2) →
      let arena := p.selected dim b h K sym
      ∀ (id : TableEntry arena.n arena.b arena.h arena.K arena.s → ℕ) (g : GeometryDirectories)
        (bundles marked params expBits gadgets w header body u v gates : ℕ),
        bundles ≤ z → marked ≤ 2*(4*z)^60 → p.teams*(params*expBits) ≤ z →
        params ≤ z → gadgets ≤ z → w ≤ z → u ≤ z → v ≤ z → gates ≤ z →
        let l : Layout := ⟨arena,id,physicalParameters arena g n bundles marked params expBits gadgets w header body⟩
        p.Le (C*z^D) ∧ l.ScalarRoom w u v gates (C*z^D) := by
  obtain ⟨e,stop⟩ := CubeArena.uniform_exponent dim b h K sym
  let D := max 61 (2*e)
  let C := max (max 8 (6^e)) (max (18*4^60+6) (argumentWidth dim b h K sym))
  refine ⟨C,D,?_⟩
  intro n z p hz hn source arena id g bundles marked params expBits gadgets w header body u v gates
    bundle mark uses par labels hw hu hv hg l
  let scale := z^D
  have c8 : 8 ≤ C := (le_max_left ..).trans (le_max_left ..)
  have c6 : 6^e ≤ C := (le_max_right ..).trans (le_max_left ..)
  have cs : 18*4^60+6 ≤ C := (le_max_left ..).trans (le_max_right ..)
  have cw : argumentWidth dim b h K sym ≤ C := (le_max_right ..).trans (le_max_right ..)
  have e61 : 61 ≤ D := le_max_left ..
  have e2 : 2*e ≤ D := le_max_right ..
  have raises (a : ℕ) (leD : a ≤ D) : z^a ≤ scale := Nat.pow_le_pow_right hz leD
  have pos : 1 ≤ scale := Nat.one_le_pow _ _ hz
  have linear : z ≤ scale := by simpa using raises 1 (by omega)
  have quadratic := raises 2 (by omega)
  have const : 4*scale ≤ C*scale := Nat.mul_le_mul_right _ (show 4 ≤ C from le_trans (by decide : 4≤8) c8)
  have simple := (Nat.le_mul_of_pos_left scale (lt_of_lt_of_le (by decide : 0<8) c8))
  have thin := linear.trans simple
  have small := (Nat.mul_le_mul_left 4 quadratic).trans const
  have bits := Nat.le_mul_of_pos_right (argumentWidth dim b h K sym) (show 0<scale by omega)
  have width : argumentWidth dim b h K sym ≤ C*scale := bits.trans
    (Nat.mul_le_mul_right _ cw)
  have p2 : 1 ≤ z^2 := Nat.one_le_pow _ _ hz
  have A : 4*z^2+2 ≤ 6*z^2 := by omega
  have V := (vertex_before_stop arena).trans ((stop _ p source).trans (Nat.pow_le_pow_left A e))
  rw [Nat.mul_pow,←pow_mul] at V
  have vertex := V.trans (Nat.mul_le_mul c6 (raises _ e2))
  rw [Nat.mul_pow] at mark
  have mBound : marked ≤ (2*4^60)*z^60 := by rwa [Nat.mul_assoc]
  have markedRoom := mBound.trans (Nat.mul_le_mul (le_trans (by decide : 2*4^60≤18*4^60+6) cs) (raises 60 (by omega)))
  have z60 : 1 ≤ z^60 := Nat.one_le_pow _ _ hz
  have add : 9*marked+6 ≤ (18*4^60+6)*z^60 := by rw [Nat.add_mul]; omega
  have supp := Nat.mul_le_mul bundle add
  rw [show z*((18*4^60+6)*z^60)=(18*4^60+6)*z^61 by ring] at supp
  have finalSupp := supp.trans (Nat.mul_le_mul cs (raises 61 e61))
  have cell := source.2.2.2.1.trans small
  obtain ⟨ab,sy,tr,ce,ca,ro,te,st⟩ := source
  refine ⟨⟨ab.trans small,sy.trans small,tr.trans small,ce.trans small,ca.trans small,ro.trans small,
    te.trans small,st.trans small⟩,⟨?_,par.trans thin,?_,?_,hw.trans thin,hu.trans thin,hv.trans thin,hg.trans thin⟩⟩
  · exact ⟨cell,bundle.trans thin,markedRoom,uses.trans thin,labels.trans thin,hw.trans thin,vertex,width,finalSupp⟩
  · exact (Nat.pow_le_pow_left hn 2).trans (quadratic.trans simple)
  · exact hn.trans thin

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenTerminalRoster
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.ProgramSchemas

open Crossing Cover Epoch DeckGrid Shortening.PublicCapacity PackedHistoryCircuit
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open Diagonal Diagonal.ExternalSew TeamScales Filter CellPacketGeometry.History
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : Normalized.SiteSchedule e)

/-- The row count of the routed seed grid is part of the actual bottom physical rectangle. -/
theorem seed_tiles_le (depth : ℕ) :
    GridHosts.tileCount (Fintype.card (Cube D)) depth ≤ physicalRows (boundaryShape S (depth+1) 0) := by
  have eqn : GridHosts.tileCount (Fintype.card (Cube D)) depth = CoverScale.sites (Cube D) (depth+1) := by
    simp only [GridHosts.tileCount,CoverScale.sites,Fintype.card_fun,Fintype.card_fin]
  rw [eqn]
  exact Nat.le_add_right _ _

/-- Reserved bit pins of the final binding writer, including all zero-width candidates. -/
theorem final_payload_le (shape : Shape) (cells original live w : ℕ) :
    Fintype.card (FinalTies.Row (shape.edges+4*live) live × Fin 9 × Fin w) ≤
      9*routingRows shape cells original live*w := by
  have h : (shape.edges+4*live)*2+live ≤ routingRows shape cells original live := by
    unfold routingRows CellAddressCircuit.count; omega
  simp only [FinalTies.Row,Subdivision.Gates.Old,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,Fintype.card_bool]
  exact (Nat.mul_le_mul_right (9*w) h).trans_eq (by ring)

local notation3 (prettyPrint := false) "q" => Fintype.card (Cube D)

/-- The genuine bottom frame may reserve up to a fixed number of disabled slots per tile.
The cumulative chronological record source, all its bit pins, and the actual final binding
rows fit the terminal routing rectangle times a quadratic logarithm. The fixed constant is
chosen before the input length, number of teams, public row IDs and hidden verifier. -/
theorem eventually_seed_roster {a x : ℕ} (scale : EpochScales S a x) (H : ℕ) :
    ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r →
      let start := CoverScale.initialDepth (Cube D) r n
      let depth := start-1
      let T := epochs scale.τ n
      let w := 60*logWidth r n
      ∀ {qe qa : ℕ} (order : Fin (GridHosts.tileCount q depth) ≃ (Fin q → Deck (depth+2)))
        (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
        (channels : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
        (groups : Fin (GridHosts.tileCount q depth) ↪ Fin qa) (copies holes : ℕ),
        holes ≤ H*GridHosts.tileCount q depth → ∀ cells original live : ℕ,
        let base := Format.bottom (Seed.rows n r order position channels groups copies) holes w
        let G := epoch S start w base T
        let shape := boundaryShape S start T
        let L := FinalTies.tieSchema (shape.edges+4*live) live w
        G.schema.rows.length+tagWords G.schema+L.rows.length+tagWords L+
          Fintype.card G.Payload+Fintype.card (FinalTies.Row (shape.edges+4*live) live × Fin 9 × Fin w) ≤
          C*routingRows shape cells original live*(logWidth r n)^2 := by
  let seedCap := 9*(2+2*Fintype.card (Direction q))+H
  obtain ⟨C,counts⟩ := eventually_measures S scale seedCap
  refine ⟨3*C+550,?_⟩
  filter_upwards [counts,eventually_ge_atTop 1] with n use hn
  intro r hr start depth T w qe qa order position channels groups copies holes vacant cells original live base G shape L
  let log := logWidth r n
  let R := routingRows shape cells original live
  have pos : 0 < start := Nat.succ_pos _
  have d : depth+1 = start := by change start-1+1 = start; omega
  have tiles : GridHosts.tileCount q depth ≤ physicalRows (boundaryShape S start 0) := d ▸ seed_tiles_le S depth
  have one : 1 ≤ log := by
    rw [show log = Nat.clog 2 (2*n*r) from public_logWidth n r]
    exact (by decide : 1 ≤ Nat.clog 2 2).trans (Nat.clog_mono_right 2 (by nlinarith [Nat.mul_le_mul hn hr]))
  have measured (M : Measure) : M.count G ≤ C*R*log^2 := by
    apply use r hr base M ?_ cells original live
    exact (Seed.bottom_measure_le n r order position channels groups copies holes w H M vacant).trans
      (Nat.mul_le_mul_left _ tiles)
  have row : G.schema.rows.length ≤ C*R*log^2 := measured .rows
  have tag : tagWords G.schema ≤ C*R*log^2 := measured .words
  have payload : Fintype.card G.Payload ≤ C*R*log^2 := measured .payload
  have front : L.rows.length+tagWords L ≤ 10*R*log^2 :=
    (final_roster_le shape cells original live w).trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ one))
  have pin := final_payload_le shape cells original live w
  have square : log ≤ log^2 := by simpa only [pow_two] using Nat.le_mul_of_pos_right log one
  have last : Fintype.card (FinalTies.Row (shape.edges+4*live) live × Fin 9 × Fin w) ≤ 540*R*log^2 := by
    exact pin.trans ((Nat.mul_le_mul_left (9*R) (Nat.mul_le_mul_left 60 square)).trans_eq (by ring))
  rw [show (3*C+550)*R*log^2 = 3*(C*R*log^2)+10*R*log^2+540*R*log^2 by ring]
  omega

end Packing.Inherited.FrozenTape.ProgramSchemas

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedTerminalSewnRoster
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open CellPacketGeometry.History PackedHistoryCircuit.Normalized.SelectedSchedule Shortening.PublicCapacity
open scoped BigOperators

namespace Sewn

/-- Each of the two row shapes contributes once at each allocated interval
ordinal, irrespective of which physical owner is active. -/
theorem schema_scalar_volume (n w : ℕ) :
    (schema n w).rows.length + tagWords (schema n w) = 17*n := by
  have fields (xs : List (Fin n)) :
      (((xs.flatMap fun i => [(i,false),(i,true)]).map fun r => ((schema n w).tags r).length).sum) =
        15*xs.length := by
    induction xs with
    | nil => simp
    | cons i tail ih =>
      change 6+ (9+(((tail.flatMap fun i => [(i,false),(i,true)]).map fun r => ((schema n w).tags r).length).sum)) =
        15*(tail.length+1)
      omega
  have h := fields (List.finRange n)
  simp only [List.length_finRange] at h
  have rows : (schema n w).rows.length = 2*n := by
    simp [schema,List.length_flatMap,Nat.mul_comm]
  unfold tagWords
  rw [rows]
  change 2*n+(((List.finRange n).flatMap fun i => [(i,false),(i,true)]).map fun r => ((schema n w).tags r).length).sum =
    17*n
  omega

end Sewn

namespace ProgramSchemas

open Crossing Cover Epoch DeckGrid PackedHistoryCircuit PackedHistoryCircuit.Normalized
open Diagonal Diagonal.ExternalSew TeamScales Filter
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : Normalized.SiteSchedule e)

/-- Both true sparse schemas consumed by the signed and field packet join:
the complete chosen history followed by its sewn endpoint intervals, then
the final absolute binding rows. The constant is uniform in processor count,
degree of padding and every realized public or private input branch. -/
theorem eventually_sewn_roster {a x : ℕ} (scale : EpochScales S a x) (H : ℕ) :
    ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r →
      let start := CoverScale.initialDepth (Cube D) r n
      let depth := start-1
      let T := epochs scale.τ n
      let w := 60*logWidth r n
      ∀ {qe qa : ℕ} (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) depth) ≃ (Fin (Fintype.card (Cube D)) → Deck (depth+2)))
        (position : (Fin (Fintype.card (Cube D)) → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
        (channels : ((Fin (Fintype.card (Cube D)) → Deck (depth+2)) × Direction (Fintype.card (Cube D))) ↪ Fin qe)
        (groups : Fin (GridHosts.tileCount (Fintype.card (Cube D)) depth) ↪ Fin qa) (copies holes : ℕ),
        holes ≤ H*GridHosts.tileCount (Fintype.card (Cube D)) depth → ∀ cells original live : ℕ,
        let base := Format.bottom (Seed.rows n r order position channels groups copies) holes w
        let G := epoch S start w base T
        let shape := boundaryShape S start T
        let F := G.schema.append (Sewn.schema (2*shape.edges+6*live) w)
        let L := FinalTies.tieSchema (shape.edges+4*live) live w
        F.rows.length+tagWords F+L.rows.length+tagWords L ≤
          C*routingRows shape cells original live*(logWidth r n)^2 := by
  obtain ⟨C,accepted⟩ := eventually_seed_roster S scale H
  refine ⟨C+17,?_⟩
  filter_upwards [accepted,eventually_ge_atTop 1] with n fit hn
  intro r hr start depth T w qe qa order position channels groups copies holes h cells original live base G shape F L
  let R := routingRows shape cells original live
  have prior := fit r hr order position channels groups copies holes h cells original live
  change G.schema.rows.length+tagWords G.schema+L.rows.length+tagWords L+_+_ ≤ C*R*(logWidth r n)^2 at prior
  have slots : 2*shape.edges+6*live ≤ R := by unfold R routingRows CellAddressCircuit.count; omega
  have sew := Sewn.schema_scalar_volume (2*shape.edges+6*live) w
  have pow : 1≤(logWidth r n)^2 := Nat.succ_le_of_lt (pow_pos (GeometryAdviceRate.indexWidths hr hn).1 _)
  have newCap := Nat.mul_le_mul_left 17 (slots.trans (Nat.le_mul_of_pos_right R pow))
  dsimp only [F]
  rw [Schema.append_length,Schema.append_words]
  change _ ≤ (C+17)*R*(logWidth r n)^2
  have bound : (C+17)*R*(logWidth r n)^2 = C*R*(logWidth r n)^2+17*(R*(logWidth r n)^2) := by ring
  rw [bound]
  omega

end ProgramSchemas
end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedTerminalScheduledSourceRate
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.ProgramSchemas

open Crossing Cover Epoch DeckGrid Shortening.PublicCapacity PackedHistoryCircuit
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open PackedHistoryCircuit.Normalized.EnrichedOuter Diagonal Diagonal.ExternalSew TeamScales Filter
open CellPacketGeometry.History
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : Normalized.SiteSchedule e)
local notation "q" => Fintype.card (Cube D)

/-- Sparse source words of the *actual* signed terminal including the live
site-sewing interval records, final absolute binding tape, scheduled one-copy
paid/original boxes, transmitted original pointer bank and the spare report
cell. The rectangle uses the genuine transmitted original count. -/
theorem eventually_scheduled_sourceVolume {a x : ℕ} (scale : EpochScales S a x) (holesCap g digitsCap digitsDegree : ℕ) :
    ∃ A : ℕ, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r →
      let start := CoverScale.initialDepth (Cube D) r n
      let depth := start-1
      let T := epochs scale.τ n
      let w := 60*logWidth r n
      ∀ {qe qa : ℕ} (order : Fin (GridHosts.tileCount q depth) ≃ (Fin q → Deck (depth+2)))
        (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
        (channels : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
        (groups : Fin (GridHosts.tileCount q depth) ↪ Fin qa) (copies holes : ℕ),
        holes≤holesCap*GridHosts.tileCount q depth → ∀ cells live : ℕ,
        let shape := boundaryShape S start T
        ∀ (dir : Directory.Layout) (count : dir.entries=(fan S)^T*dir.sites) (number : e.Entry → ℕ)
          (positive : 0<shape.sites) (digits : ℕ), digits≤digitsCap*(logWidth r n)^digitsDegree →
          let base := Format.bottom (Seed.rows n r order position channels groups copies) holes w
          let G := epoch S start w base T
          let F := G.schema.append (Sewn.schema (2*shape.edges+6*live) w)
          let L := FinalTies.tieSchema (shape.edges+4*live) live w
          let boxes := scheduledBoxes dir count number positive
          let report := FinalReports.Spare.reports (C:=cells) (g:=g) (digits:=digits) (E:=Fin dir.entries)
          sourceVolume F L boxes report ≤ A*routingRows shape cells dir.entries live*(logWidth r n)^(max 2 digitsDegree) := by
  obtain ⟨A,roster⟩ := eventually_sewn_roster S scale holesCap
  refine ⟨(3+BoxRoster.paidWordLimit e)*(A+4+g*(1+digitsCap)),?_⟩
  filter_upwards [roster,eventually_ge_atTop 1] with n issued hn
  intro r hr start depth T w qe qa order position channels groups copies holes hholes cells live shape
    dir count number positive digits hd base G F L boxes report
  let R := routingRows shape cells dir.entries live
  let H := logWidth r n
  let d := max 2 digitsDegree
  let U := R*H^d
  have pins := issued r hr order position channels groups copies holes hholes cells dir.entries live
  change F.rows.length+tagWords F+L.rows.length+tagWords L ≤ A*R*H^2 at pins
  have hh : 1≤H := (GeometryAdviceRate.indexWidths hr hn).1
  have one : 1≤R := by unfold R routingRows; omega
  have sites : shape.sites≤R := by unfold R routingRows CellAddressCircuit.count; omega
  have cs : cells≤R := by unfold R routingRows CellAddressCircuit.count; omega
  have orig : dir.entries≤R := by unfold R routingRows; omega
  have large : R≤U := Nat.le_mul_of_pos_right _ (Nat.succ_le_of_lt (pow_pos hh _))
  have digitsPower : H^digitsDegree≤H^d := Nat.pow_le_pow_right hh (le_max_right ..)
  have schemaPower : H^2≤H^d := Nat.pow_le_pow_right hh (le_max_left ..)
  have cg : cells*g≤g*U := (Nat.mul_le_mul_right g (cs.trans large)).trans_eq (Nat.mul_comm ..)
  have cd : cells*g*digits ≤ g*digitsCap*U := by
    calc
      _ ≤ (R*g)*(digitsCap*H^digitsDegree) := Nat.mul_le_mul (Nat.mul_le_mul_right g cs) hd
      _ ≤ (R*g)*(digitsCap*H^d) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ digitsPower)
      _ = _ := by dsimp only [U]; ring
  have charge : 1+shape.sites+cells*(1+g*(1+digits))+F.rows.length+tagWords F+L.rows.length+tagWords L+dir.entries ≤
      (A+4+g*(1+digitsCap))*U := by
    have schema : F.rows.length+tagWords F+L.rows.length+tagWords L ≤ A*U :=
      pins.trans ((Nat.mul_le_mul_left _ schemaPower).trans_eq (by dsimp only [U]; ring))
    nlinarith only [one.trans large,sites.trans large,cs.trans large,orig.trans large,cg,cd,schema]
  exact (scheduledBoxes_sourceVolume (g:=g) (digits:=digits) (C:=cells) dir count number positive F L).trans
    ((Nat.mul_le_mul_left _ charge).trans_eq (by dsimp only [U,R,H,d]; ring))

end Packing.Inherited.FrozenTape.ProgramSchemas

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISASignedPhysicalRoomSeed
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales Crossing Cover Packing PackedHistoryCircuit.Normalized
open PackedHistoryCircuit.Normalized.SelectedSchedule RoutingISA.CubeArena _root_.OAI.Computability.BorderVNP.Cube.Physical
open scoped Classical BorderVNP.Epoch.Cube

private theorem header_word_polynomial {n r : ℕ} (hn : 1≤n) (hr : 1≤r) :
    2^(60*logWidth r n) ≤ (4*(r*n+1))^60 := by
  have pos : 1 < 2*n*r := by
    have h := Nat.mul_le_mul_right (2*n) hr
    rw [one_mul,Nat.mul_comm r (2*n)] at h; omega
  have before := Nat.pow_pred_clog_lt_self (b:=2) (by decide) pos
  have power : 2^Nat.clog 2 (2*n*r) ≤ 4*(r*n+1) := by
    have step : Nat.clog 2 (2*n*r) = Nat.clog 2 (2*n*r)-1+1 := by
      have := Nat.clog_pos (by decide : 1<2) pos; omega
    conv_lhs => rw [step,pow_succ]
    have adjusted : (2:ℕ)^(Nat.clog 2 (2*n*r)-1)<2*n*r := before
    have right : 2*n*r = 2*(r*n) := by ring
    have raw := Nat.mul_le_mul_right 2 adjusted.le
    omega
  rw [OAI.Computability.BorderVNP.TeamContraction.ProcessorSlots.log_width,Nat.mul_comm 60,pow_mul]
  exact Nat.pow_le_pow_left power _

universe u
variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {extra E dlog Q A B j : ℕ}

/-- The public seed's actually installed channel width has a polynomial
ceiling before any private routing choices are made. -/
theorem channel_room_of_seed {a : ℕ} (scales : EpochScales S a extra) {n r header : ℕ}
    (hn : 1≤n) (hr : 1≤r) (seed : Nonempty (SeedPlan S n r (CoverScale.initialDepth (Epoch.Cube D) r n-1)
      (epochs scales.τ n) (TeamScales.width n scales.α) header Q)) :
    DeckGrid.seedChannelWidth n r (Fintype.card (Epoch.Cube D))
        (CoverScale.initialDepth (Epoch.Cube D) r n-1) ≤ (4*(r*n+1))^60 := by
  obtain ⟨plan⟩ := seed
  have copies : 1≤width n scales.α := by
    have real : 1≤(n:ℝ) := by exact_mod_cast hn
    exact Nat.le_floor (by simpa using Real.one_le_rpow real (by exact_mod_cast scales.alpha_pos.le))
  have size := plan.small
  have channel := (Nat.le_mul_of_pos_left _ copies).trans size.le
  exact channel.trans (header_word_polynomial hn hr)

/-- The actual nonempty seed plan supplies the one-copy mark ceiling. This
polynomial estimate uses only its already fitted physical channel and holds
for every original-tile placement and every accepted history. -/
theorem mark_room_of_seed {a : ℕ} (scales : EpochScales S a extra) {n r header : ℕ}
    (hn : 1≤n) (hr : 1≤r) (seed : Nonempty (SeedPlan S n r (CoverScale.initialDepth (Epoch.Cube D) r n-1)
      (epochs scales.τ n) (TeamScales.width n scales.α) header Q)) :
    DeckGrid.seedSiteCapacity n r (Fintype.card (Epoch.Cube D))
        (CoverScale.initialDepth (Epoch.Cube D) r n-1) ≤ 2*(4*(r*n+1))^60 :=
  (DeckGrid.seed_capacity_le n r _ _).2.trans (Nat.mul_le_mul_left 2 (channel_room_of_seed scales hn hr seed))

/-- Primitive bounds for the exact selected cube and the global number of
retained original bundle rows. The geometry end is the real allocated end of
the decoder preceding the cube. -/
theorem JointSchedule.eventually_signed_source_sizes {K : Type*} [Field K] (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{u} s (E+1) dlog Q A B j) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let R := b.physical.teamsPred n+1
      let W := b.physical.word n
      let X := R*exterior ((s.τ:ℝ)/5) r n
      let symbols := Cube.alphabet s.α n
      let start := CoverScale.initialDepth (Epoch.Cube D) r n
      let V := CoverScale.sites (Epoch.Cube D) start
      let T := epochs s.τ n
      let cells := CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S start T)
      let cables := (boundary S start T).edges+4*(R*V)
      ∀ (dir : Directory.Layout) (next profile gates outputs width : ℕ),
        let base := GeometryAdvice.Allocation.stop (next+7*dir.candidates) profile gates outputs width W
        base ≤ 2*r*n →
        (selectedSizes base symbols X cells cables dir.candidates R r n profile).Le (4*(r*n+1)^2) ∧
          (epochCopies S)^T*V ≤ r*n+1 := by
  filter_upwards [b.eventually_cube_primitives cube,eventually_compiled_dimensions S s,eventually_ge_atTop 1]
    with n primitive geometry hn
  intro r R W X symbols start V T cells cables dir next profile gates outputs width base baseFit
  have hr := stretch_one b.ρ n
  have bounds := (geometry r hr).2.2.1
  have teams := (b.sizes hn).1
  change R=TeamScales.teams s.α s.τ (S.fanIn^S.rounds) n at teams
  rw [←teams] at bounds
  change routingRows (boundary S start T) cells ((epochCopies S)^T*V) (R*V)≤r*n at bounds
  unfold routingRows CellAddressCircuit.count at bounds
  refine ⟨selectedSizes_bound hr baseFit primitive.2.1 primitive.2.2.2.2.1 (by omega)
    (by dsimp only [cables]; omega) (candidates_le_geometry_stop dir next profile gates outputs width W) primitive.2.2.1,by omega⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISASignedReaderRoom
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open TeamContraction.ProcessorSlots

/-- All four startup sources lie below the true serialized totals bank
whenever the true geometric workspace follows startup. -/
theorem Layout.reader_room (l : Layout) (A : StartupArena) {w u v gates pins : ℕ}
    (geometry : A.next ≤ l.cube.header.header) (indices : pins ≤ A.count)
    (packet : (6+3*gates+u)*w ≤ A.copied) (endFit : l.endAddress w u v gates < 2^w) :
    A.frame+30<2^w ∧ A.ibase+pins ≤ l.tallyBits ∧ A.hbase+pins ≤ l.tallyBits ∧
      A.dense+(6+3*gates+u)*w ≤ l.tallyBits := by
  have H : A.next ≤ l.cube.packetEnd := by
    unfold CubeArena.Layout.packetEnd CubeHeaderInstall.bankStop CubeHeaderInstall.Inputs.packetBase
    omega
  have start : A.next ≤ l.before.start := by
    have sep := l.cube.separated
    have upto : A.next ≤ l.cube.stop := by
      have pb : l.cube.pairBase ≤ l.cube.cellBank := by unfold CubeArena.Layout.cellBank; omega
      omega
    apply (upto.trans _).trans l.constants_le_before
    unfold CubeConstants.arenaEnd CubeConstants.idBase
    omega
  have free : l.before.start ≤ l.after.fresh := by
    have before : l.before.start ≤ l.before.limit := by rw [l.before.footprint]; omega
    have between : l.before.limit ≤ l.after.start := by
      change l.before.limit ≤ l.before.limit+3*l.cube.cells+7*l.cube.cells+
        l.p.scratchStride*l.cube.cells+l.p.burstStride*l.cube.cells
      omega
    have after : l.after.start ≤ l.after.fresh := by rw [l.after.footprint]; omega
    exact before.trans (between.trans after)
  have next : A.next ≤ l.tallyBits := (start.trans free).trans (by
    unfold tallyBits DiagonalTallyAllocation.AfterTasks.localBase
    omega)
  have last : l.tallyBits < 2^w := by
    unfold endAddress entry valuation DiagonalResidueRAM.gateBase at endFit
    omega
  have dense : A.dense+A.copied ≤ A.next := by
    unfold StartupArena.next StartupArena.hbase StartupArena.ibase StartupArena.broadcastBase
    omega
  have hI : A.ibase+pins ≤ A.next := by unfold StartupArena.next StartupArena.hbase; omega
  have hH : A.hbase+pins ≤ A.next := by unfold StartupArena.next; omega
  have f : A.frame+30 ≤ A.dense := by unfold StartupArena.dense; omega
  exact ⟨f.trans_lt ((Nat.le_add_right A.dense A.copied).trans dense |>.trans next |>.trans_lt last),
    hI.trans next,hH.trans next,((Nat.add_le_add_left packet A.dense).trans dense).trans next⟩

end RoutingISA.SignedTaskArena

namespace RoutingISA.Evaluator.PositiveTeam

open VPVNP.BurstRAM CompactMachine CellMacro.Generator BorderVNP.Cube

variable {dim b h K s n w : ℕ} {id : TableEntry dim b h K s → ℕ} {gen : Fragment IO}

end RoutingISA.Evaluator.PositiveTeam

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedTerminalSignedIndexRange
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Filter TeamScales Diagonal Packing Packing.Inherited.FrozenTape CellPacketGeometry CellPacketGeometry.History
open CellPacketGeometry.LiveWords Shortening.PublicCapacity TerminalCells CellSparse.Packet
open scoped Classical

/-- The row and factor counts of the terminal directory are independent of its
final binding-word width. Early geometry words can stay short when the signed
report and final bindings use the full hardware word. -/
theorem signedSource_width_irrel {R B Orig E : Type} [Fintype E]
    {s C m n : ℕ} (S : Schema R B) (boxes : Fin s → List (Source.Box Orig))
    (rep : Fin (C+1) → List (List E)) (u v : ℕ) :
    sourceVolume S (Inherited.FinalTies.tieSchema m n u) boxes rep =
    sourceVolume S (Inherited.FinalTies.tieSchema m n v) boxes rep := rfl

/-- A fixed number of times any polynomial in the logarithmic report width
and the signed rectangle fits an actual native word. The threshold is uniform
in the batch count, including one. -/
theorem eventually_signed_packet_room (A degree E : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → ∀ rows vol : ℕ, rows ≤ r*n →
      vol ≤ A*rows*(logWidth r n)^degree →
      256*vol+2*rows+1 < 2^((logWidth r n)^(E+2)) := by
  filter_upwards [eventually_polynomial_words (256*A+3) (degree+1) E] with n all
  intro r hr rows vol rowCap cap
  let z := r*n+1
  have logFit : logWidth r n ≤ z := by
    rw [public_logWidth]
    apply Nat.clog_le_of_le_pow
    change 2*n*r ≤ 2^(r*n+1)
    rw [pow_succ]
    have h := Nat.mul_le_mul_right 2 (Nat.lt_two_pow_self (n := r*n)).le
    simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using h
  have room : rows ≤ z := rowCap.trans (Nat.le_succ _)
  have zpos : 1 ≤ z := Nat.succ_pos _
  have grow : z ≤ z^(degree+1) := (Nat.le_mul_of_pos_left _ (Nat.pow_pos zpos)).trans_eq (pow_succ ..).symm
  have volBound : vol ≤ A*z^(degree+1) := cap.trans ((Nat.mul_le_mul (Nat.mul_le_mul_left _ room)
    (Nat.pow_le_pow_left logFit degree)).trans_eq (by rw [pow_succ]; ring))
  apply lt_of_le_of_lt _ (all r hr)
  change 256*vol+2*rows+1 ≤ (256*A+3)*z^(degree+1)
  have scaled := Nat.mul_le_mul_left 256 volBound
  have remaining := room.trans grow
  have pos := zpos.trans grow
  simp only [Nat.add_mul,Nat.mul_assoc] at scaled ⊢
  omega

/-- The common sparse volume gives all five ordered packet sort depths and
the strict site and row bounds used by the signed index encoders. -/
theorem signedPacket_depths {Row B U V E Orig : Type} [Fintype E] {s C cap W : ℕ}
    (S : Schema Row B) (T : Schema U V) (boxes : Fin s → List (Source.Box Orig))
    (sh : ∀ r, (S.tags r).length ≤ cap) (th : ∀ r, (T.tags r).length ≤ cap)
    (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E))
    (room : 256*sourceVolume S T boxes rep < 2^W) :
    let tpl := template S T boxes sh th priv rep
    let l := (roster s S T).length
    s < 2^W ∧ C < 2^W ∧ l < 2^W ∧
    tpl.publicDepth ≤ W ∧ tpl.chunkDepth ≤ W ∧ tpl.recordDepth ≤ W ∧
    Nat.clog 2 (l+(C+1)) ≤ W ∧ Nat.clog 2 ((s+1)+l) ≤ W := by
  intro tpl l
  let volume := sourceVolume S T boxes rep
  have pay : 4*tpl.publicVolume ≤ 2^W := (Nat.mul_le_mul_left 4
    (publicVolume_le_source S T boxes sh th priv rep)).trans (by
      change 4*(64*volume) ≤ 2^W
      change 256*volume < 2^W at room
      omega)
  obtain ⟨pub,chunk,recDepth,clog⟩ := packet_depths tpl pay
  have rows : (s+1)+l ≤ 3*volume ∧ C ≤ volume := by
    dsimp only [l,volume,sourceVolume,roster]
    simp only [List.length_append,List.length_map,List.length_cons,List.length_nil,List.length_finRange]
    omega
  change 256*volume < 2^W at room
  exact ⟨by omega,by omega,by omega,pub,chunk,recDepth,clog,Nat.clog_le_of_le_pow (by omega)⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedTerminalSignedSelectedRange
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.ProgramSchemas

open Crossing Cover Epoch DeckGrid Shortening.PublicCapacity PackedHistoryCircuit
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open PackedHistoryCircuit.Normalized.EnrichedOuter Diagonal Diagonal.ExternalSew TeamScales Filter
open Cover.AddressCircuit CellPacketGeometry CellPacketGeometry.History CellPacketGeometry.LiveWords CellSparse.Packet
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : Normalized.SiteSchedule e)
local notation "axes" => Fintype.card (Cube D)

/-- Both word widths on the selected native signed tape. Its chronological
records retain their short scalar fields; the binding and report tables use
the actual hardware word. The same native capacity fits both anchor sorts
and every level of the ordered packet. -/
theorem eventually_signed_directory_bounds {a x : ℕ} (scale : EpochScales S a x)
    (holesCap g E : ℕ) :
    ∃ A : ℕ, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r →
      let start := CoverScale.initialDepth (Cube D) r n
      let depth := start-1
      let T := epochs scale.τ n
      let log := logWidth r n
      let w := 60*log
      let native := log^(E+2)
      let tiles := CoverScale.sites (Cube D) start
      let cells := CoverScale.sites (Cube D) (EnrichedOuter.depth S start T)
      let live := teams scale.α scale.τ (fan S) n*tiles
      let shape := boundaryShape S start T
      let cap := signedTagCapacity (e := e)
      ∀ {qe qa : ℕ} (order : Fin (GridHosts.tileCount axes depth) ≃ (Fin axes → Deck (depth+2)))
        (position : (Fin axes → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
        (channels : ((Fin axes → Deck (depth+2)) × Direction axes) ↪ Fin qe)
        (groups : Fin (GridHosts.tileCount axes depth) ↪ Fin qa) (copies holes : ℕ),
        holes ≤ holesCap*GridHosts.tileCount axes depth →
        ∀ (dir : Directory.Layout) (_sites : dir.sites=tiles) (count : dir.entries=(fan S)^T*dir.sites)
          (number : e.Entry → ℕ) (positive : 0<shape.sites),
          let G := epoch S start w (Format.bottom (Seed.rows n r order position channels groups copies) holes w) T
          let F := G.schema.append (Sewn.schema (2*shape.edges+6*live) w)
          let L := FinalTies.tieSchema (shape.edges+4*live) live native
          let boxes := scheduledBoxes dir count number positive
          let rep := FinalReports.Spare.reports (C:=cells) (g:=g) (digits:=native) (E:=Fin dir.entries)
          let priv := FinalReports.Spare.priv (C:=cells) (g:=g) (digits:=native) (E:=Fin dir.entries)
          let rows := routingRows shape cells dir.entries live
          sourceVolume F L boxes rep ≤ A*rows*log^(max 2 (E+2)) ∧
          (256*sourceVolume F L boxes rep+2*rows+1 < 2^native ∧
            keyWidth axes (EnrichedOuter.depth S start T+1) ≤ native ∧ Nat.clog 2 rows ≤ native ∧
            w ≤ native ∧ cells+1 < 2^w ∧ shape.sites ≤ 2^w) ∧
          (∀ z, F.width z ≤ native) ∧ (∀ z, L.width z ≤ native) ∧
          ∃ sh : ∀ z, (F.tags z).length ≤ cap, ∃ th : ∀ z, (L.tags z).length ≤ cap,
          let tpl := template F L boxes sh th priv rep
          let len := (roster shape.sites F L).length
          shape.sites < 2^native ∧ cells < 2^native ∧ len < 2^native ∧
          tpl.publicDepth ≤ native ∧ tpl.chunkDepth ≤ native ∧ tpl.recordDepth ≤ native ∧
          Nat.clog 2 (len+(cells+1)) ≤ native ∧ Nat.clog 2 ((shape.sites+1)+len) ≤ native := by
  obtain ⟨A,source⟩ := eventually_scheduled_sourceVolume S scale holesCap g 1 (E+2)
  refine ⟨A,?_⟩
  filter_upwards [source,eventually_signed_packet_room A (max 2 (E+2)) E,
    eventually_compiled_dimensions S scale,eventually_ge_atTop (2^(360*axes+60))] with n numerator capacity dim hn
  intro r hr start depth T log w native tiles cells live shape cap qe qa order position channels groups copies holes holesBound
    dir siteCount count number positive G F L boxes rep priv rows
  let seed := Seed.rows n r order position channels groups copies
  let base := Format.bottom seed holes w
  have dims := dim r hr
  have rowFit : rows≤r*n := by
    change routingRows shape cells dir.entries live ≤ r*n
    rw [count,siteCount]
    exact dims.2.2.1
  have num := numerator r hr order position channels groups copies holes holesBound cells live dir count number positive
    native (by change native≤1*native; omega)
  have volume : sourceVolume F L boxes rep ≤ A*rows*log^(max 2 (E+2)) := by
    rw [signedSource_width_irrel F boxes rep native w]
    exact num
  have range := capacity r hr rows (sourceVolume F L boxes rep) rowFit volume
  have low : 360*axes+60 ≤ log := by
    change 360*axes+60 ≤ logWidth r n
    rw [public_logWidth,← Nat.clog_pow 2 (360*axes+60) (by decide)]
    exact Nat.clog_mono_right 2 (hn.trans ((Nat.le_mul_of_pos_left n (by decide : 0<2)).trans (Nat.le_mul_of_pos_right _ hr)))
  have maxWidth : (360*axes+60)*log ≤ native :=
    (Nat.mul_le_mul_right log low).trans ((sq log).symm.le.trans (Nat.pow_le_pow_right (by omega) (by omega)))
  have large : w ≤ native := (Nat.mul_le_mul_right log (Nat.le_add_left 60 (360*axes))).trans maxWidth
  have keySize : keyWidth axes (EnrichedOuter.depth S start T+1) ≤ native := dims.2.2.2.1.trans maxWidth
  have logs : Nat.clog 2 rows ≤ native := by
    change Nat.clog 2 (routingRows shape cells dir.entries live) ≤ native
    rw [count,siteCount]
    exact dims.2.2.2.2.2.1.trans maxWidth
  have rowWords : rows+1 < 2^w := by
    have npos : 0 < n := (Nat.two_pow_pos _).trans_le hn
    have rn : r*n+1 ≤ 2*n*r := by nlinarith only [Nat.mul_pos npos hr]
    have boxed : 2*n*r ≤ 2^log := by
      change 2*n*r ≤ 2^logWidth r n
      rw [public_logWidth]
      exact Nat.le_pow_clog (by decide) _
    exact ((Nat.succ_le_succ rowFit).trans (rn.trans boxed)).trans_lt (Nat.pow_lt_pow_right (by decide) (by
      change log < 60*log
      omega))
  have cellsSmall : cells+1 < 2^w := (Nat.succ_le_succ (show cells ≤ rows by
    dsimp only [rows,routingRows,CellAddressCircuit.count]; omega)).trans_lt rowWords
  have sitesSmall : shape.sites ≤ 2^w := (show shape.sites ≤ rows by
    dsimp only [rows,routingRows,CellAddressCircuit.count]; omega).trans (by omega)
  have h9 : 9 ≤ cap := le_max_left ..
  have initial : base.Bounded cap native := Format.bounded_bottom seed holes w
    (fun v u hu => (Seed.row_fields n r order position channels groups copies v u hu).elim
      (fun h => h.le.trans ((by decide : 5≤9).trans h9)) (fun h => h.le.trans h9)) large
  have prior := (all_bounded S start w h9 (le_max_right ..) large base initial).1 T
  have full := prior.append (Sewn.schema_bounded (2*shape.edges+6*live) w h9 large)
  have fixar (z : FinalTies.Row (shape.edges+4*live) live) : (L.tags z).length ≤ cap := by
    change (List.ofFn Layer.kind).length ≤ cap
    simpa only [List.length_ofFn] using h9
  exact ⟨volume,⟨range,keySize,logs,large,cellsSmall,sitesSmall⟩,full.width,fun _ => le_rfl,full.fields,fixar,
    signedPacket_depths F L boxes full.fields fixar priv rep
      ((Nat.le_add_right (256*sourceVolume F L boxes rep) (2*rows)).trans_lt ((Nat.le_succ _).trans_lt range))⟩

end Packing.Inherited.FrozenTape.ProgramSchemas

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalFrozenPacketInputs
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Cover Cover.AddressCircuit Epoch Packing DeckGrid PackedHistoryCircuit
open Packing.Inherited FrozenTape CellPacketGeometry CellPacketGeometry.History
open CellPacketGeometry.LiveWords CellSparse.Packet Shortening.PublicCapacity
open ExternalSew ExternalSew.RowTrace TeamContraction PackedHistoryCircuit.Normalized SelectedSchedule EnrichedOuter TeamScales Filter
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
local notation "axes" => Fintype.card (Cube D)

/-- One constant chosen before the processor exponents applies to all input
wiring choices and original pointer directories. The proof uses the scheduled
number of teams, the actual source format with zero additional holes and the
true RAM word; there is no premise bounding the emitted source volume. -/
theorem EpochScales.exists_frozen_packet_bounds {a extra : ℕ} (scales : EpochScales S a extra) (g E : ℕ) :
    ∃ A : ℕ, ∀ {deg Q a₀ b₀ j : ℕ} (b : JointSchedule scales (E+1) deg Q a₀ b₀ j),
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let d := CoverScale.initialDepth (Cube D) r n-1
      let tiles := GridHosts.tileCount axes d
      let T := epochs scales.τ n
      let cells := CoverScale.sites (Cube D) (EnrichedOuter.depth S (d+1) T)
      let copies := TeamScales.width n scales.α
      let R := b.physical.teamsPred n
      ∀ {teams time pins link inner : ℕ} {Edge : Type} (G : Wiring teams r time pins link inner n Edge)
        (order : Fin tiles ≃ (Fin axes → Deck (d+2)))
        (position : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
        (dir : Directory.Layout) (number : e.Entry → ℕ),
        let physical := {dir with sites := tiles, entries := (fan S)^T*tiles}
        SignedPacketInputBounds S (d+1) T cells ((R+1)*tiles) (60*logWidth r n) (b.physical.word n)
          (logWidth r n) E A g (Boundary.seedFormat G order position copies) physical rfl number := by
  obtain ⟨A,range⟩ := ProgramSchemas.eventually_signed_directory_bounds S scales 0 g E
  refine ⟨A,?_⟩
  intro deg Q a₀ b₀ j b
  filter_upwards [range,eventually_ge_atTop 1] with n inputs hn
  intro r d tiles T cells copies R teams time pins link inner Edge G order position dir number physical
  let start := CoverScale.initialDepth (Cube D) r n
  have level : d+1=start := by
    change start-1+1=start
    exact Nat.sub_add_cancel (Nat.succ_pos _)
  have card : tiles = CoverScale.sites (Cube D) start := (seedPortCount (D:=D) d).trans (congrArg _ level)
  have team : R+1 = TeamScales.teams scales.α scales.τ (fan S) n := (b.sizes hn).1
  have size : b.physical.word n = (logWidth r n)^(E+2) := rfl
  let orig := (groupedGridRows G axes d order position copies).edge
  let group := (Equiv.refl (Fin tiles)).toEmbedding
  have source := inputs r (stretch_one ..) order position orig group copies 0 (Nat.zero_le _) physical
    (show physical.sites=CoverScale.sites (Cube D) start from card) rfl number
  change SignedPacketInputBounds S (d+1) T (CoverScale.sites (Cube D) (EnrichedOuter.depth S (d+1) T))
    ((R+1)*tiles) _ _ _ _ _ _ _ _ _ _
  rw [level,team,card,size]
  exact source

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalPhysicalGeometryClock
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales Crossing Cover Packing PackedHistoryCircuit PackedHistoryCircuit.Normalized
open VPVNP.VerifierNetwork GeometryAdviceRate
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m} {S : SiteSchedule e}
variable {a extra E dlog Q A B j : ℕ} {s : EpochScales S a extra}

set_option maxRecDepth 5000 in
/-- At the chosen stretched batch, admit the genuine interpreter at any numerical
gate count bounded by the Boolean budget, including a length-only reservation. -/
theorem JointSchedule.eventually_numeric_geometry_charge
    (b : JointSchedule.{u} s (E+1) dlog Q A B j) (degree : ℕ) (power : degree+(E+2) ≤ dlog)
    (H : ℝ) (nonneg : 0 ≤ H) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let w := b.physical.word n
      let R := b.physical.teamsPred n+1
      let V := CoverScale.sites (Epoch.Cube D) (CoverScale.initialDepth (Epoch.Cube D) r n)
      let J := (epochCopies S)^(epochs s.τ n)*V
      ∀ {g k reserve o field : ℕ},
        1 ≤ field → k ≤ 4*g →
        ((g+reserve+o*field:ℕ):ℝ) ≤
          H*r*(n:ℝ)^(92/100:ℝ)*(logWidth r n:ℝ)^degree →
        let bits := packetWords k reserve o field*w
        let work := GeometryAdviceRate.ticks k reserve o field w+bits+reserve+deliveryScanTicks J R V
        (work:ℝ) < r*(n:ℝ)^(93/100:ℝ) ∧
          GeometryAdviceRate.ticks k reserve o field w+bits ≤ r*TeamScales.width n (95/100:ℝ) := by
  let C : ℝ := 3072*(H+1)*2
  let cost : ℕ := RoutingISA.PrivatePlacement.setup.slots+Directory.ISA.setup.slots+8*Directory.ISA.candidate.slots+200
  let coeff : ℝ := 2*C+2*cost
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have tau : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  filter_upwards [b.eventually_lengths 0,b.eventually_directory_cover,eventually_ge_atTop 1,
    eventually_rpow_gap (by norm_num : (925/1000:ℝ)<93/100) (coeff+1),
    eventually_le_rounded_width (by norm_num : (93/100:ℝ)<95/100) (by norm_num : (0:ℝ)<95/100)
      (by norm_num : (0:ℝ)<1) 1] with n length cover hn gap rounded
  intro r w R V J g k reserve o field fieldPos count size bits work
  let L := logWidth r n
  let N := (n:ℝ)^(925/1000:ℝ)
  have hr := stretch_one b.ρ n
  have one : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have npos := zero_lt_one.trans_le one
  have lpos : 1 ≤ L := (indexWidths hr hn).1
  have lreal : 1 ≤ (L:ℝ) := by exact_mod_cast lpos
  have word : (w:ℝ) ≤ 1*(L:ℝ)^(E+2) := by
    change ((L^(E+2):ℕ):ℝ) ≤ _
    simp
  have measured := OAI.Computability.BorderVNP.GeometryAdviceRate.charge_bound (σ := 92/100) (E := E+2) (D := degree) (by norm_num)
    hr hn fieldPos count size word
  rw [show (1:ℝ)+1=2 by norm_num] at measured
  change (GeometryAdviceRate.ticks k reserve o field w + bits:ℕ) ≤
    (r:ℝ)*(C*(n:ℝ)^(92/100:ℝ)*(L:ℝ)^(degree+(E+2))) at measured
  have logs : (L:ℝ)^(degree+(E+2)) ≤ (n:ℝ)^((s.τ:ℝ)/2000) :=
    (pow_le_pow_right₀ lreal power).trans length.logs
  have base : (n:ℝ)^(92/100:ℝ)*(L:ℝ)^(degree+(E+2)) ≤ N := calc
    _ ≤ (n:ℝ)^(92/100:ℝ)*(n:ℝ)^((s.τ:ℝ)/2000) := by gcongr
    _ = (n:ℝ)^((92/100:ℝ)+(s.τ:ℝ)/2000) := (Real.rpow_add npos _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one (by linarith only [s.tau_small,s.alpha_small])
  have geometry : (GeometryAdviceRate.ticks k reserve o field w + bits:ℕ) ≤ (r:ℝ)*(C*N) := by
    apply measured.trans
    rw [mul_assoc C]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left base hC) (Nat.cast_nonneg r)
  have jfit : J ≤ R*V := Nat.mul_le_mul_right V cover.2.2
  have rowBound : ((R*V:ℕ):ℝ) ≤ (r:ℝ)*N := calc
    _ ≤ (n:ℝ)^(2*(s.α:ℝ))*(r*(n:ℝ)^(9/10:ℝ)) := by
      rw [Nat.cast_mul]
      exact mul_le_mul length.teams.2 length.cover.2.2.2.1 (Nat.cast_nonneg _) (by positivity)
    _ = (r:ℝ)*(n:ℝ)^(2*(s.α:ℝ)+9/10) := by rw [Real.rpow_add npos]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one (by linarith only [s.alpha_small])) (Nat.cast_nonneg r)
  have rpos : 0 < (r:ℝ) := by exact_mod_cast hr
  have nval : 1 ≤ N := Real.one_le_rpow one (by norm_num)
  have rN : 1 ≤ (r:ℝ)*N := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hr) nval
  have scan : (deliveryScanTicks J R V:ℝ) ≤ 2*cost*((r:ℝ)*N) := calc
    _ ≤ (cost:ℝ)*(((R*V:ℕ):ℝ)+1) := by exact_mod_cast OAI.Computability.BorderVNP.PackedHistoryCircuit.scan_bound J R V jfit
    _ ≤ (cost:ℝ)*(2*((r:ℝ)*N)) := mul_le_mul_of_nonneg_left (by linarith only [rowBound,rN]) (Nat.cast_nonneg cost)
    _ = _ := by ring
  have wpos : 1 ≤ w := Nat.one_le_pow _ _ lpos
  have reserved : reserve ≤ bits := (show reserve ≤ packetWords k reserve o field by unfold packetWords; omega).trans
    (Nat.le_mul_of_pos_right _ wpos)
  have add : (reserve:ℝ) ≤ (r:ℝ)*(C*N) := ((Nat.cast_le (α := ℝ)).mpr
    (reserved.trans (Nat.le_add_left bits (GeometryAdviceRate.ticks k reserve o field w)))).trans geometry
  have all : (work:ℝ) ≤ (r:ℝ)*(coeff*N) := by
    change ((GeometryAdviceRate.ticks k reserve o field w+bits+reserve+deliveryScanTicks J R V:ℕ):ℝ) ≤ _
    rw [Nat.cast_add,Nat.cast_add]
    dsimp only [coeff]
    nlinarith only [geometry,add,scan]
  have strict : coeff*N < (n:ℝ)^(93/100:ℝ) := by
    change (coeff+1)*N ≤ _ at gap
    nlinarith only [gap,zero_lt_one.trans_le nval]
  have final := all.trans_lt (mul_lt_mul_of_pos_left strict rpos)
  refine ⟨final,?_⟩
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_mul]
  exact ((Nat.cast_le (α := ℝ)).mpr (show GeometryAdviceRate.ticks k reserve o field w+bits ≤ work by
    dsimp only [work]; omega)).trans (final.le.trans (mul_le_mul_of_nonneg_left (by simpa only [one_mul] using rounded) (Nat.cast_nonneg r)))

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalPhysicalGeometryStripe
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales Crossing Packing PackedHistoryCircuit.Normalized
open GeometryAdviceRate TeamContraction TeamContraction.ProcessorSlots VPVNP

universe u
variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m} {S : SiteSchedule e}
    {a extra E dlog Q A B j : ℕ} {s : EpochScales S a extra}

/-- The complete physical program prefix, the geometry bit stripe and the
original private half-literal occupy disjoint parts of the same processor
word. The charged packet is serialized at the true joint-schedule width.
The result holds for each fixed signed or field-valued hardware program. -/
theorem JointSchedule.eventually_geometry_literal_stripe (b : JointSchedule.{u} s (E+1) dlog Q A B j)
    (power : E+2 ≤ dlog) (p : UniversalMachine.Program) (args regs : ℕ) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      let w := b.physical.word n
      ∀ bits : ℕ, bits ≤ r*width n (95/100:ℝ) →
        entryLiteral p (w+1) n (prefixCapacity r args regs w n+1) < literal s.α n/4 ∧
        bits ≤ r*stripeWidth bits r ∧ stripeWidth bits r ≤ literal s.α n/8 ∧
        literal s.α n/4+stripeWidth bits r ≤ literal s.α n-literal s.α n/2 := by
  let C := (UniversalMachine.programPrefix p).length+(args+regs+12)+12+16
  have exponent : 0 < 1-(s.α:ℝ)/3 := by linarith only [s.alpha_small]
  filter_upwards [b.eventually_lengths 0,eventually_ge_atTop 1,
    eventually_le_rounded_width (by linarith only [s.tau_small,s.alpha_small] : (s.τ:ℝ)/2000 < 1-(s.α:ℝ)/3) exponent
      (by norm_num : (0:ℝ) < 1/8) C,
    eventually_le_rounded_width (by linarith only [s.alpha_small] : (95/100:ℝ) < 1-(s.α:ℝ)/3) exponent
      (by norm_num : (0:ℝ)<1) 16,
    eventually_le_rounded_width exponent exponent (by norm_num : (0:ℝ)<1) 8] with n lengths hn head stripe floor
  intro r w bits paid
  let L := logWidth r n
  let pre := entryLiteral p (w+1) n (prefixCapacity r args regs w n+1)
  have hr := stretch_one b.ρ n
  have hL : 1 ≤ L := (indexWidths hr hn).1
  have smallW : (w:ℝ) ≤ (n:ℝ)^((s.τ:ℝ)/2000) := by
    change ((L^(E+2):ℕ):ℝ) ≤ _
    rw [Nat.cast_pow]
    exact (pow_le_pow_right₀ (by exact_mod_cast hL : (1:ℝ) ≤ L) power).trans lengths.logs
  have Lw : L ≤ w := Nat.le_self_pow (by omega : E+2 ≠ 0) L
  have wpos := hL.trans Lw
  have preW : pre ≤ C*w := calc
    _ ≤ (UniversalMachine.programPrefix p).length + (args+regs+12)*w + 12*L+16 := prefix_le p args regs w hr hn
    _ ≤ (UniversalMachine.programPrefix p).length*w + (args+regs+12)*w + 12*w+16*w :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ wpos) _) (Nat.mul_le_mul_left 12 Lw))
        (Nat.le_mul_of_pos_right _ wpos)
    _ = _ := by simp only [C,Nat.add_mul]
  have preScale : (pre:ℝ) ≤ (C:ℝ)*(n:ℝ)^((s.τ:ℝ)/2000) :=
    (show (pre:ℝ) ≤ (C:ℝ)*w by exact_mod_cast preW).trans
      (mul_le_mul_of_nonneg_left smallW (Nat.cast_nonneg _))
  have litRoom : 8*pre ≤ literal s.α n := by
    change (C:ℝ)*(n:ℝ)^((s.τ:ℝ)/2000) ≤ (1/8:ℝ)*literal s.α n at head
    exact_mod_cast (show (8:ℝ)*pre ≤ literal s.α n by linarith only [preScale,head])
  have low : 8 ≤ literal s.α n := by simpa only [Real.rpow_zero,mul_one,one_mul,literal,←Nat.cast_ofNat (R := ℝ),Nat.cast_le] using floor
  have nOne : (1:ℝ) ≤ n := by exact_mod_cast hn
  have count : 1 ≤ width n (95/100:ℝ) := Nat.le_floor (by simpa using Real.one_le_rpow nOne (by norm_num : (0:ℝ) ≤ 95/100))
  have str : stripeWidth bits r ≤ width n (95/100:ℝ) := max_le count ((ceilDiv_le_iff_le_mul hr).mpr paid)
  have bound : 16*width n (95/100:ℝ) ≤ literal s.α n := by
    have rounded : (width n (95/100:ℝ):ℝ) ≤ (n:ℝ)^(95/100:ℝ) := Nat.floor_le (by positivity)
    have rhs : (16:ℝ)*(n:ℝ)^(95/100:ℝ) ≤ (literal (s.α:ℝ) n:ℝ) := by
      simpa only [literal,one_mul] using stripe
    have cap : (16:ℝ)*width n (95/100:ℝ) ≤ literal s.α n :=
      (mul_le_mul_of_nonneg_left rounded (by norm_num : (0:ℝ) ≤ 16)).trans rhs
    exact_mod_cast cap
  exact ⟨by change pre < _; omega,stripe_capacity bits hr,by omega,by omega⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalPhysicalGeometryComponents
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales Crossing Cover Packing PackedHistoryCircuit PackedHistoryCircuit.Normalized
open PackedHistoryCircuit.Normalized.SelectedSchedule VPVNP.VerifierNetwork GeometryAdviceRate
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m} {S : SiteSchedule e}
variable {a extra E dlog Q A B j : ℕ} {s : EpochScales S a extra}

/-- The total Boolean circuit and output width from the charged history and
the additional terminal emitter. The reserved profile is exactly the floor
of the geometry budget, independent of the current branch. -/
theorem geometry_size_of_components {n r hist active emit o field mult rows degree U : ℕ}
    (hn : 1 ≤ n) (hr : 1 ≤ r)
    (paid : ((mult*hist+active:ℕ):ℝ) ≤ r*(n:ℝ)^(92/100:ℝ))
    (rowFit : (rows:ℝ) ≤ r*(n:ℝ)^(92/100:ℝ))
    (cost : hist+emit+o*field ≤ mult*hist+U*rows*(logWidth r n)^degree) :
    let reserve := SeedPlan.profileReserve r n
    ((hist+emit+3*(reserve-active)+3+reserve+o*field:ℕ):ℝ) ≤
      ((U:ℝ)+8)*r*(n:ℝ)^(92/100:ℝ)*(logWidth r n:ℝ)^degree := by
  intro reserve
  let Z := (r:ℝ)*(n:ℝ)^(92/100:ℝ)
  let L := logWidth r n
  have one : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have zpos : 1 ≤ Z := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hr) (Real.one_le_rpow one (by norm_num))
  have logs : 1 ≤ (L:ℝ)^degree := one_le_pow₀ (by exact_mod_cast (indexWidths hr hn).1)
  have reserveFit : (reserve:ℝ) ≤ Z := Nat.floor_le (by positivity)
  have padding : ((reserve-active:ℕ):ℝ) ≤ Z := ((Nat.cast_le (α := ℝ)).mpr (Nat.sub_le reserve active)).trans reserveFit
  have gates : ((hist+emit+o*field:ℕ):ℝ) ≤ Z + U*Z*(L:ℝ)^degree := by
    apply ((Nat.cast_le (α := ℝ)).mpr cost).trans
    rw [Nat.cast_add,Nat.cast_mul (U*rows),Nat.cast_mul U,Nat.cast_pow]
    refine add_le_add ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left rowFit (Nat.cast_nonneg U)) (by positivity))
    exact ((Nat.cast_le (α := ℝ)).mpr (Nat.le_add_right (mult*hist) active)).trans paid
  have zlog : Z ≤ Z*(L:ℝ)^degree := le_mul_of_one_le_right (zero_le_one.trans zpos) logs
  rw [mul_assoc ((U:ℝ)+8) (r:ℝ) ((n:ℝ)^(92/100:ℝ))]
  change _ ≤ ((U:ℝ)+8)*Z*(L:ℝ)^degree
  push_cast only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at gates ⊢
  nlinarith only [gates,padding,reserveFit,zpos,zlog]

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalSignedProfilePlacement
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales Crossing Cover Packing ExternalSew PackedHistoryCircuit.Normalized
open PackedHistoryCircuit.Normalized.SelectedSchedule RoutingISA GeometryAdvice GeometryAdviceRate
open TeamContraction TeamContraction.ProcessorSlots VPVNP
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {extra E dlog Q A B j : ℕ} (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra}

set_option maxHeartbeats 1200000 in
/-- At a single threshold, every paid reserved table occupies the correct second
stripe and has an addressable end sentinel. The directory has exactly one row
per expanded leaf and initial tile, two true input fields and the selected
cover block width. All supplied gate numbers may already include padding. -/
theorem JointSchedule.eventually_signed_profile_placement (b : JointSchedule.{u} s (E+1) dlog Q A B j)
    (power : E+2 ≤ dlog) (physical : UniversalMachine.Program) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let R := b.physical.teamsPred n
      let w := b.physical.word n
      let link := b.physical.link n
      let lit := literal s.α n
      let start := freeStartWith physical r 32 64 w n
      let free := FieldProcessor.freeWidth physical s.α 32 64 r w n
      let V := CoverScale.sites (Epoch.Cube D) (CoverScale.initialDepth (Epoch.Cube D) r n)
      let entries := (epochCopies S)^epochs s.τ n*V
      ∀ (desc len copied reserve gates outputs bits : ℕ), (len:ℝ) ≤ r*(n:ℝ)^(24/25:ℝ) → copied ≤ r →
        1 ≤ bits → packetWords gates reserve outputs bits*w ≤ r*width n (95/100:ℝ) →
        let dir := freeDirectory R r lit link V (blockWidth (r*n) V) entries desc
        let arena : StartupArena := ⟨R+1,r,lit,link,len,copied⟩
        let fresh := arena.next+7*dir.candidates
        let ell := stripeWidth (packetWords gates reserve outputs bits*w) r
        JointRoom dir start free (signedBootStripe start) (Allocation.stripe fresh reserve gates outputs bits (lit/4) ell) ∧
        Allocation.stop fresh reserve gates outputs bits w < 2^w := by
  filter_upwards [b.eventually_geometry_literal_stripe power physical 32 64,
    b.eventually_cube_startup_workspace cube,b.eventually_word_capacity 2 1,eventually_ge_atTop 1]
      with n stripes space cap hn
  intro r R w link lit start free V entries desc len copied reserve gates outputs bits head hc hb cost dir arena fresh ell
  have h := stripes _ cost
  have hs : start < lit/4 := h.1
  have hu : start ≤ lit := hs.le.trans (Nat.div_le_self ..)
  have hr : 1 ≤ r := stretch_one ..
  have ha : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have exp : 1-(s.α:ℝ)/3 ≤ 1 := by linarith
  have litBound : lit ≤ n := Nat.floor_le_of_le (by
    simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : 1 ≤ (n:ℝ)) exp)
  have cell := space dir len copied (r*n) reserve gates outputs bits head hc (Nat.mul_pos hr hn)
    (Nat.mul_le_mul_left _ litBound) le_rfl rfl rfl rfl (by exact Nat.le_refl 2) rfl rfl hb cost
  have bound : 2*(r*n+1)^1 < 2^w := cap.2.2.1
  refine ⟨⟨?_,le_rfl,hs.le,?_⟩,?_⟩
  · change start+(lit-start) = lit
    omega
  · exact h.2.2.2
  · have address : 2*r*n < 2^w := by
      rw [Nat.mul_assoc]
      simpa only [pow_one] using (Nat.mul_le_mul_left 2 (Nat.le_succ (r*n))).trans_lt (by simpa only [pow_one] using bound)
    exact cell.2.1.trans_lt address

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISASignedPhysicalRoom
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing Cover Packing PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open TeamScales Filter DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins VPVNP
open RoutingISA RoutingISA.SignedTaskArena RoutingISA.CubeArena BorderVNP.Cube
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {F : Type*} [Field F] {D m : ℕ} [NeZero D] {G : PaidIdentity F D m}
    {ι : Type} [Fintype ι] {aux : ι → F} {q : ℕ}
    {S : SiteSchedule G} {extra E dlog Q A B j : ℕ}

/-- A single cutoff precedes the choice of the actual chart, its reader
board, every owned cell, and every terminal history. It fits the complete
signed allocation selected from the physical seed and public geometry.
The input ceiling on the preceding geometry is its allocated high-water
address, as supplied by the selected cover workspace theorem. -/
theorem JointSchedule.eventually_signed_physical_room {K : Type*} [Field K] (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{u} s (E+1) dlog Q A B j)
    (f : ℕ → ℕ) (hf : PolynomiallyBounded f) (c k headerFactor : ℕ) :
    ∃ C power : ℕ, ∀ᶠ n : ℕ in atTop, ∀ l, n=l+1 →
      let r := stretch b.ρ n
      let R := b.physical.teamsPred n+1
      let W := b.physical.word n
      let X := R*exterior ((s.τ:ℝ)/5) r n
      let symbols := Cube.alphabet s.α n
      let start := CoverScale.initialDepth (Epoch.Cube D) r n
      let V := CoverScale.sites (Epoch.Cube D) start
      let T := epochs s.τ n
      let cells := CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S start T)
      let cables := (boundary S start T).edges+4*(R*V)
      let bundles := (epochCopies S)^T*V
      let axes := Fintype.card (Epoch.Cube D)
      let marked := DeckGrid.seedSiteCapacity n r axes (start-1)
      let body := BottomGridBank.bodyBudget (DeckGrid.seedBoxCapacity n r axes (start-1) (Fintype.card (DeckGrid.Direction axes)))
      let lim := f (adviceScale b.σ b.ρ n)
      let pin := lim+6
      Nonempty (SeedPlan S n r (start-1) T (width n s.α) headerFactor Q) →
      ∀ (dir : Directory.Layout) (next profile program outputs codeWidth : ℕ),
        let base := GeometryAdvice.Allocation.stop (next+7*dir.candidates) profile program outputs codeWidth W
        base≤2*r*n →
        let p := selectedSizes base symbols X cells cables dir.candidates R r n profile
        let arena := p.selected cube.pred cube.b cube.h cube.copies cube.width
        ∀ (id : TableEntry arena.n arena.b arena.h arena.K arena.s → ℕ) (geometry : GeometryDirectories)
          {size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
          {common : CommonField G aux q l size ord} (chart : AdvisedBranch common)
          [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
          (reader : ChosenReader chart R r W W W pin),
          reader.charge≤c*(lim+1)^k →
          let par := pairedTableParameters (l+1) size
          let expBits := Nat.clog 2 (r*(2*l+1)+1)
          let labels := Fintype.card (G.Entry ⊕ ι)
          let query := Fintype.card (Board.Physical par pin W (G.Entry ⊕ ι))
          let guesses := Fintype.card (Guess (Fin par) reader.gridRank (Nat.clog 2 common.p+1) (Nat.clog 2 common.p))
          let params := physicalParameters arena geometry n bundles marked par expBits labels W
            (headerFactor*logWidth r n) body
          let task : SignedTaskArena.Layout := ⟨arena,id,params⟩
          let envelope := C*(r*n+1)^power
          p.Le envelope ∧ task.ScalarRoom W query guesses reader.gates envelope ∧
            task.endAddress W query guesses reader.gates < 2^W := by
  obtain ⟨C,power,parameters⟩ := parameters_polynomial cube.pred cube.b cube.h cube.copies cube.width
  refine ⟨C,power,?_⟩
  filter_upwards [b.eventually_signed_source_sizes cube,b.eventually_reader_physical_room (aux:=aux) (q:=q) f hf c k,
    eventually_signed_word cube.pred cube.b cube.h cube.copies cube.width C power E,eventually_ge_atTop 1]
    with n primitive readers word hn
  intro l eqn r R W X symbols start V T cells cables bundles axes marked body lim pin seed dir next profile
    program outputs codeWidth base baseFits p arena id geo size ord common chart prime alg reader charge
    par expBits labels query guesses params task envelope
  have hr := stretch_one b.ρ n
  have data := primitive dir next profile program outputs codeWidth baseFits
  have board := (readers l eqn chart reader charge).1
  have markedRoom := mark_room_of_seed s hn hr seed
  have nz : n+1≤r*n+1 := Nat.add_le_add_right (Nat.le_mul_of_pos_left _ hr) 1
  obtain ⟨cubeFit,allFit⟩ := parameters n (r*n+1) p (Nat.succ_pos _) nz data.1 id geo bundles marked par
    expBits labels W (headerFactor*logWidth r n) body query guesses reader.gates data.2 markedRoom
    board.powerSlots board.parameters board.gadgets board.word board.queryBits board.choiceBits board.gates
  have fitted := word r hr p task W query guesses reader.gates cubeFit rfl allFit
  have wordSize : W=logWidth r n^(E+2) := (b.sizes hn).2.2.1
  exact ⟨cubeFit,allFit,fitted.trans_eq (congrArg (fun k : ℕ => 2^k) wordSize.symm)⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISASignedPhysicalRoomStartup
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing Cover Packing PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open TeamScales Filter DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins VPVNP
open RoutingISA RoutingISA.SignedTaskArena RoutingISA.CubeArena BorderVNP.Cube
open TeamContraction.ProcessorSlots
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {F : Type*} [Field F] {D m : ℕ} [NeZero D] {G : PaidIdentity F D m}
    {ι : Type} [Fintype ι] {aux : ι → F} {q : ℕ}
    {S : SiteSchedule G} {extra E dlog Q A B j : ℕ}

/-- The real length-only startup, physical processor slots, and public
geometry packet bound give the signed allocation directly. The final
address bound and the common scalar ceiling precede every chart and
terminal execution. -/
theorem JointSchedule.eventually_signed_from_startup {K : Type*} [Field K] (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{u} s (E+1) dlog Q A B j)
    (f : ℕ → ℕ) (hf : PolynomiallyBounded f) (c k headerFactor : ℕ) :
    ∃ C power : ℕ, ∀ᶠ n : ℕ in atTop, ∀ l, n=l+1 →
      let r := stretch b.ρ n
      let R := b.physical.teamsPred n+1
      let W := b.physical.word n
      let X := R*exterior ((s.τ:ℝ)/5) r n
      let symbols := Cube.alphabet s.α n
      let start := CoverScale.initialDepth (Epoch.Cube D) r n
      let V := CoverScale.sites (Epoch.Cube D) start
      let T := epochs s.τ n
      let cells := CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S start T)
      let cables := (boundary S start T).edges+4*(R*V)
      let bundles := (epochCopies S)^T*V
      let axes := Fintype.card (Epoch.Cube D)
      let marked := DeckGrid.seedSiteCapacity n r axes (start-1)
      let body := BottomGridBank.bodyBudget (DeckGrid.seedBoxCapacity n r axes (start-1) (Fintype.card (DeckGrid.Direction axes)))
      let lim := f (adviceScale b.σ b.ρ n)
      let pin := lim+6
      Nonempty (SeedPlan S n r (start-1) T (width n s.α) headerFactor Q) →
      ∀ (dir : Directory.Layout) (len copied slots profile program outputs codeWidth : ℕ),
        (len:ℝ) ≤ r*(n:ℝ)^(24/25:ℝ) → copied ≤ r → 0<slots → r*literal s.α n ≤ slots →
        slots ≤ r*n → dir.teams=R → dir.processors=r → dir.entries=bundles → dir.fields≤2 →
        dir.block=blockWidth slots V → dir.literal=literal s.α n → 1≤codeWidth →
        GeometryAdviceRate.packetWords program profile outputs codeWidth*W ≤ r*width n (95/100:ℝ) →
        let initial : StartupArena := ⟨R,r,literal s.α n,b.physical.link n,len,copied⟩
        let base := GeometryAdvice.Allocation.stop (initial.next+7*dir.candidates) profile program outputs codeWidth W
        let p := selectedSizes base symbols X cells cables dir.candidates R r n profile
        let arena := p.selected cube.pred cube.b cube.h cube.copies cube.width
        ∀ (id : TableEntry arena.n arena.b arena.h arena.K arena.s → ℕ) (geometry : GeometryDirectories)
          {size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
          {common : CommonField G aux q l size ord} (chart : AdvisedBranch common)
          [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
          (reader : ChosenReader chart R r W W W pin),
          reader.charge≤c*(lim+1)^k →
          let par := pairedTableParameters (l+1) size
          let expBits := Nat.clog 2 (r*(2*l+1)+1)
          let labels := Fintype.card (G.Entry ⊕ ι)
          let query := Fintype.card (Board.Physical par pin W (G.Entry ⊕ ι))
          let guesses := Fintype.card (Guess (Fin par) reader.gridRank (Nat.clog 2 common.p+1) (Nat.clog 2 common.p))
          let params := physicalParameters arena geometry n bundles marked par expBits labels W
            (headerFactor*logWidth r n) body
          let task : SignedTaskArena.Layout := ⟨arena,id,params⟩
          let envelope := C*(r*n+1)^power
          p.Le envelope ∧ task.ScalarRoom W query guesses reader.gates envelope ∧
            task.endAddress W query guesses reader.gates < 2^W := by
  obtain ⟨C,power,physical⟩ := b.eventually_signed_physical_room (aux:=aux) (q:=q) cube f hf c k headerFactor
  refine ⟨C,power,?_⟩
  filter_upwards [physical,b.eventually_cube_startup_workspace cube] with n selected workspace
  intro l eqn r R W X symbols start V T cells cables bundles axes marked body lim pin seed
    dir len copied slots profile program outputs codeWidth lenFit copiedFit positive enough slotBound
    teams processors entries fields block literals widthFit packet initial base p arena id dirs size ord
    common chart prime alg reader charge
  have ready := workspace dir len copied slots profile program outputs codeWidth lenFit copiedFit positive
    enough slotBound teams processors entries fields block literals widthFit packet
  exact selected l eqn seed dir initial.next profile program outputs codeWidth ready.2.1 id dirs chart reader charge

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.GeometryGateCeiling
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales Cover Packing PackedHistoryCircuit VPVNP.VerifierNetwork GeometryAdviceRate
open PackedHistoryCircuit.Normalized.SelectedSchedule

variable {X Y V : Type*} [Fintype X] [Fintype Y] [Fintype V]

/-- Every admissible concrete frame fits one common gate allocation. The
output references and reserved profile also fit the numerical charge of that
same allocation. This estimate permits the frames to contain addresses
computed from the common ceiling itself. -/
theorem geometry_reserve_components {active o field mult rows degree U n r : ℕ}
    (hn : 1 ≤ n) (hr : 1 ≤ r)
    (history : Frame (X ⊕ Y) (V ⊕ Unit)) (order : Y ≃ Fin active) (fit : active ≤ SeedPlan.profileReserve r n)
    (emit : Frame ((X ⊕ Fin (SeedPlan.profileReserve r n)) ⊕ V) (Fin o × Fin field)) (x : X → Bool)
    (paid : ((mult*history.size+active:ℕ):ℝ) ≤ r*(n:ℝ)^(92/100:ℝ))
    (rowFit : (rows:ℝ) ≤ r*(n:ℝ)^(92/100:ℝ))
    (cost : history.size+emit.size+o*field ≤ mult*history.size+U*rows*(logWidth r n)^degree) :
    let reserve := SeedPlan.profileReserve r n
    let ceiling := geometryGateCeiling U degree r n
    let t := geometryTable history order fit emit x
    t.size ≤ ceiling ∧ (t.reserve ceiling).size = ceiling ∧
      ((geometryGateBudget U degree r n+reserve+o*field:ℕ):ℝ) ≤
        (2*((U:ℝ)+8))*r*(n:ℝ)^(92/100:ℝ)*(logWidth r n:ℝ)^degree := by
  intro reserve ceiling t
  let mass := ((U:ℝ)+8)*r*(n:ℝ)^(92/100:ℝ)*(logWidth r n:ℝ)^degree
  have charge := geometry_size_of_components hn hr paid rowFit cost
  have natCharge := Nat.le_floor charge
  change history.size+emit.size+3*(reserve-active)+3+reserve+o*field ≤ geometryGateBudget U degree r n at natCharge
  have gates : history.size+emit.size+3*(reserve-active)+3 ≤ geometryGateBudget U degree r n := by omega
  have admitted := (exportRows_size history order fit emit x).trans (Nat.mul_le_mul_left 4 gates)
  have aux : reserve+o*field ≤ geometryGateBudget U degree r n := by omega
  have cap : (geometryGateBudget U degree r n:ℝ) ≤ mass := Nat.floor_le (by positivity)
  refine ⟨admitted,t.reserve_size ceiling admitted,?_⟩
  have bound : ((geometryGateBudget U degree r n+reserve+o*field:ℕ):ℝ) ≤ mass+mass := by
    rw [Nat.add_assoc,Nat.cast_add]
    exact add_le_add cap (((Nat.cast_le (α := ℝ)).mpr aux).trans cap)
  apply bound.trans_eq
  dsimp only [mass]
  ring

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalReservedGeometryClock
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales Crossing Cover Packing PackedHistoryCircuit PackedHistoryCircuit.Normalized
open PackedHistoryCircuit.Normalized.SelectedSchedule VPVNP.VerifierNetwork GeometryAdviceRate
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m} {S : SiteSchedule e}
variable {a extra E dlog Q A B j : ℕ} {s : EpochScales S a extra}

/-- Combine the charged augmented history, the reserved profile and the terminal
routing-row polynomial on the same actual branch. A public projection charged
to the history can occur in the emitter through the fixed multiplier Q. -/
theorem JointSchedule.eventually_reserved_geometry_charge
    (b : JointSchedule.{u} s (E+1) dlog Q A B j) (degree U : ℕ) (power : degree+(E+2) ≤ dlog) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let w := b.physical.word n
      let R := b.physical.teamsPred n+1
      let start := CoverScale.initialDepth (Epoch.Cube D) r n
      let V := CoverScale.sites (Epoch.Cube D) start
      let t := epochs s.τ n
      let cells := CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S start t)
      let J := (epochCopies S)^t*V
      let rows := routingRows (boundary S start t) cells J (R*V)
      let reserve := SeedPlan.profileReserve r n
      ∀ {X Y P : Type*} [Fintype X] [Fintype Y] [Fintype P] {active o field mult : ℕ}
        (history : Frame (X ⊕ Y) (P ⊕ Unit)) (order : Y ≃ Fin active) (fit : active ≤ reserve)
        (emit : Frame ((X ⊕ Fin reserve) ⊕ P) (Fin o × Fin field)) (x : X → Bool),
        1 ≤ field → ((mult*history.size+active:ℕ):ℝ) ≤ r*(n:ℝ)^(92/100:ℝ) →
        history.size+emit.size+o*field ≤ mult*history.size+U*rows*(logWidth r n)^degree →
        let table := geometryTable history order fit emit x
        let ceiling := geometryGateCeiling U degree r n
        let bits := packetWords ceiling reserve o field*w
        table.size ≤ ceiling ∧ (table.reserve ceiling).size=ceiling ∧
        (GeometryAdviceRate.ticks ceiling reserve o field w+bits+reserve+deliveryScanTicks J R V:ℕ) <
          (r:ℝ)*(n:ℝ)^(93/100:ℝ) ∧
          GeometryAdviceRate.ticks ceiling reserve o field w+bits ≤ r*TeamScales.width n (95/100:ℝ) := by
  filter_upwards [b.eventually_numeric_geometry_charge degree power (2*(U+8)) (by positivity),
    eventually_compiled_dimensions S s,eventually_ge_atTop 1] with n clock dimensions hn
  intro r w R start V t cells J rows reserve X Y P _ _ _ active o field mult hist ord fit emit x fieldPos paid cost table ceiling bits
  have one : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hr := stretch_one b.ρ n
  have rr := (dimensions r hr).2.1
  have count := (b.sizes hn).1
  change R = TeamScales.teams s.α s.τ (S.fanIn^S.rounds) n at count
  rw [← count] at rr
  have rowFit : (rows:ℝ) ≤ r*(n:ℝ)^(92/100:ℝ) := rr.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le one (by norm_num)) (Nat.cast_nonneg r))
  obtain ⟨rawSize,reservedSize,size⟩ := geometry_reserve_components hn hr hist ord fit emit x paid rowFit cost
  exact ⟨rawSize,reservedSize,clock fieldPos (Nat.le_refl ceiling) size⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalNativeGeometryWindow
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales Crossing Cover Epoch Packing PackedHistoryCircuit PackedHistoryCircuit.Normalized
open SelectedSchedule EnrichedOuter VPVNP.VerifierNetwork GeometryAdviceRate
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {F : Type} [Field F] {e : PaidIdentity F D m} {S : SiteSchedule e}
    {a x E dlog Q A B j : ℕ} {scale : EpochScales S a x}

/-- The numerical window for the *chosen* physical sites and actual number
of original bundles. Its constant precedes all geometry runs and field data. -/
theorem JointSchedule.eventually_native_geometry_window (b : JointSchedule scale (E+1) dlog Q A B j)
    (U degree : ℕ) (power : degree+(E+2) ≤ dlog) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      let d := CoverScale.initialDepth (Cube D) r n-1
      let tiles := ExternalSew.GridHosts.tileCount (Fintype.card (Cube D)) d
      let T := epochs scale.τ n
      let C := CoverScale.sites (Cube D) (EnrichedOuter.depth S (d+1) T)
      let R := b.physical.teamsPred n+1
      let J := (fan S)^T*tiles
      let rows := routingRows (boundaryShape S (d+1) T) C J (R*tiles)
      NativeGeometryWindow U degree n r (b.physical.word n) R tiles J rows := by
  filter_upwards [b.eventually_reserved_geometry_charge degree U power] with n clock
  intro r d tiles T C R J rows
  let start := CoverScale.initialDepth (Cube D) r n
  have level : d+1=start := Nat.sub_add_cancel (by change 1 ≤ start; exact Nat.succ_pos _)
  have card : tiles=CoverScale.sites (Cube D) start := (seedPortCount (D:=D) d).trans (congrArg _ level)
  change NativeGeometryWindow U degree n r (b.physical.word n) R tiles ((fan S)^T*tiles)
    (routingRows (boundaryShape S (d+1) T) (CoverScale.sites (Cube D) (EnrichedOuter.depth S (d+1) T))
      ((fan S)^T*tiles) (R*tiles))
  rw [card,level]
  intro X Y P _ _ _ active o mult history order fit output x hw paid bound
  exact clock history order fit output x hw paid bound

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallySignedHeaderRoom
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM TeamContraction TeamContraction.JointHeader TeamContraction.ProcessorSlots
open DiagonalTallyRAM DiagonalTallyAllocation DiagonalResidueRAM

variable {reserve axes groups cap width w : ℕ} (l : Layout) (A : StartupArena)
variable (p : PositiveFields reserve axes groups cap l.cube.teams l.dim width)

local notation "raw" => rawAddress A reserve axes groups cap

/-- The last subtotal bit is strictly before the first private pin position.
The sparse signed program may therefore replay the same bits through every
choice of pins and every later cell preparation. -/
theorem rawAddress_room (exactWidth : A.header=PositiveFields.width reserve axes groups cap l.cube.teams l.dim width) :
    A.frame+112 ≤ raw ∧ raw+l.cube.teams*l.dim*width=A.ibase ∧ A.ibase ≤ A.next := by
  refine ⟨?_,?_,?_⟩
  · unfold rawAddress StartupArena.broadcastBase StartupArena.dense; omega
  · rw [StartupArena.ibase,exactWidth]
    unfold rawAddress PositiveFields.width; omega
  · unfold StartupArena.next StartupArena.hbase; omega

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalFrozenSignedTask
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing Cover Packing ExternalSew PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open TeamScales Filter DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins VPVNP VPVNP.BurstRAM
open RoutingISA RoutingISA.SignedTaskArena RoutingISA.CubeArena TeamContraction TeamContraction.JointHeader
open TeamContraction.ProcessorSlots GeometryAdvice _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical
open scoped Classical BorderVNP.Epoch.Cube

set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

variable {F K : Type} [Field F] [Field K] {D m : ℕ} [NeZero D] {G : PaidIdentity F D m}
    {S : SiteSchedule G} {extra E dlog Q A B j : ℕ} (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{0} s (E+1) dlog Q A B j)

variable {ι : Type} [Fintype ι] {aux : ι → F} {q l size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField G aux q l size ord} {chart : AdvisedBranch common}
    [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    {R r w pin : ℕ} (reader : ChosenReader chart (R+1) r w w w pin)





/-- The selected positive header fits this fixed task. Its aligned raw claims
end at the first input pin. Every tally digit and reader address is below the
native cutoff, with the threshold uniform over all admitted readers. -/
theorem JointSchedule.eventually_frozen_signed_task (φ : K →+* F) (q : ℕ)
    (f : ℕ → ℕ) (hf : PolynomiallyBounded f) (c k headerFactor : ℕ) :
    ∃ C power : ℕ, ∀ᶠ n : ℕ in atTop, ∀ l, n=l+1 →
      let r := stretch b.ρ n
      let R := b.physical.teamsPred n
      let W := b.physical.word n
      let link := b.physical.link n
      let lit := literal s.α n
      let start := CoverScale.initialDepth (Epoch.Cube D) r n
      let V := CoverScale.sites (Epoch.Cube D) start
      let T := epochs s.τ n
      let entries := (epochCopies S)^T*V
      let reserve := SeedPlan.profileReserve r n
      let symbols := alphabet s.α n
      let X := (R+1)*exterior ((s.τ:ℝ)/5) r n
      let cap := declarationCap cube.pred symbols (blocksFor X (cube.h*cube.b) (symbols^(cube.pred+1)))
        cube.b cube.h cube.width
      let lim := f (adviceScale b.σ b.ρ n)
      Nonempty (SeedPlan S n r (start-1) T (width n s.α) headerFactor Q) →
      ∀ {size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
        {common : CommonField G (φ ∘ cube.table) q l size ord} (chart : AdvisedBranch common)
        [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
        (reader : ChosenReader chart (R+1) r W W W (lim+6)), reader.charge≤c*(lim+1)^k →
        let par := pairedTableParameters (l+1) size
        let scalars := Fintype.card (G.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width)
        let len := PositiveFields.width reserve cube.pred symbols cap (R+1) (par+scalars) W
        let initial : StartupArena := ⟨R+1,r,lit,link,len,reader.packetBitCount⟩
        let query := Fintype.card (Board.Physical par (lim+6) W (G.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width))
        let guesses := Fintype.card (Guess (Fin par) reader.gridRank (Nat.clog 2 common.p+1) (Nat.clog 2 common.p))
        ∀ (desc ceiling outputs field : ℕ) (dirs : GeometryDirectories), 1≤field →
          GeometryAdviceRate.packetWords ceiling reserve outputs field*W ≤ r*width n (95/100:ℝ) →
          let dir := freeDirectory R r lit link V (blockWidth (r*n) V) entries desc
          let task := b.frozenSignedTask cube n l size headerFactor initial dir reserve ceiling outputs field dirs
          let raw := rawAddress initial reserve cube.pred symbols cap
          task.ScalarRoom W query guesses reader.gates (C*(r*n+1)^power) ∧
            task.endAddress W query guesses reader.gates < 2^W ∧
            initial.next ≤ task.cube.header.header ∧ raw+(R+1)*(par+scalars)*W = initial.ibase ∧
            initial.frame+30 < 2^W ∧ initial.ibase+(par+2)*(lim+6) ≤ task.tallyBits ∧
            initial.hbase+(par+2)*(lim+6) ≤ task.tallyBits ∧
            initial.dense+(6+3*reader.gates+query)*W ≤ task.tallyBits := by
  obtain ⟨C,power,room⟩ := b.eventually_signed_from_startup (aux := φ ∘ cube.table) (q := q) cube f hf c k headerFactor
  refine ⟨C,power,?_⟩
  filter_upwards [room,b.eventually_common_route_header (aux := φ ∘ cube.table) (q := q) cube f hf c k,
    b.physical.eventually_nativePackets (G := G) (aux := φ ∘ cube.table) (q := q) f hf c k 1,
    eventually_ge_atTop 1] with n before header packets hn
  intro l eqn r R W link lit start V T entries reserve symbols X cap lim seed size ord common chart _ _ reader cost
    par scalars len initial query guesses desc ceiling outputs field dirs fieldPos packetLimit dir task raw
  let sample := reader.nativePacket 0 0 0 0 0 (fun _ => 0)
  have budget := packets chart reader cost 0 0 0 0 0 (fun _ => 0)
  change 1*(sample.bits.length+_+_+1+_) < r at budget
  let dummy : ReaderPlacement W := ⟨0,0,0,0,0,0,0,0,fun _ => 0⟩
  have counted : sample.bits.length = reader.packetBitCount := reader.packetAt_length dummy
  have copied : reader.packetBitCount ≤ r := by omega
  have hr := stretch_one b.ρ n
  have α : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have litLe : lit ≤ n := Nat.floor_le_of_le (by
    simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : 1≤(n:ℝ))
      (show 1-(s.α:ℝ)/3 ≤ 1 by linarith))
  have litPos : 1 ≤ lit := Nat.le_floor (by
    simpa using Real.one_le_rpow (by exact_mod_cast hn : 1≤(n:ℝ))
      (show 0 ≤ 1-(s.α:ℝ)/3 by linarith [s.alpha_small]))
  have charged := before l eqn seed dir len reader.packetBitCount (r*n) reserve ceiling outputs field
    (header.2 chart reader cost).2.1 copied (Nat.mul_pos hr hn) (Nat.mul_le_mul_left r litLe) le_rfl
    rfl rfl rfl (le_refl 2) rfl rfl fieldPos packetLimit (cube.cubeID G) dirs chart reader cost
  have valid : task.endAddress W query guesses reader.gates < 2^W := charged.2.2
  have layout : initial.next ≤ task.cube.header.header := by
    change initial.next ≤ Allocation.stop (initial.next+7*dir.candidates) reserve ceiling outputs field W
    unfold Allocation.stop Allocation.packed Allocation.dense Allocation.dest Allocation.temp
    omega
  have countedWidth : reader.packetBitCount = W*(6+3*reader.gates+query+81)+(par+2)*(lim+6) := rfl
  have pins : (par+2)*(lim+6) ≤ initial.count := by
    change _ ≤ r*lit
    exact ((Nat.le_add_left _ _).trans (countedWidth ▸ copied)).trans (Nat.le_mul_of_pos_right _ litPos)
  have entryBits : (6+3*reader.gates+query)*W ≤ initial.copied := by
    change _ ≤ reader.packetBitCount
    rw [countedWidth,Nat.mul_comm (6+3*reader.gates+query)]
    exact (Nat.mul_le_mul_left W (Nat.le_add_right _ 81)).trans (Nat.le_add_right _ _)
  have addr := (rawAddress_room task initial (reserve:=reserve) (axes:=cube.pred) (groups:=symbols)
    (cap:=cap) (width:=W) rfl).2.1
  exact ⟨charged.2.1,valid,layout,addr,task.reader_room initial layout pins entryBits valid⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalCalibratedSignedOutput
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Cover Cover.AddressCircuit Epoch Packing DeckGrid PackedHistoryCircuit
open Packing.Inherited FrozenTape CellPacketGeometry CellPacketGeometry.History
open CellPacketGeometry.LiveWords CellSparse.Packet Shortening.PublicCapacity
open ExternalSew ExternalSew.RowTrace TeamContraction PackedHistoryCircuit.Normalized SelectedSchedule EnrichedOuter TeamScales Filter
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
local notation "axes" => Fintype.card (Cube D)

/-- Choose the size constant of the actual public geometry table before the
two stretch exponents or any later field data. At every sufficiently large
degree both the native interpretation window and the slot/word certificates
for the same real signed output are available together. -/
theorem EpochScales.exists_signed_output_calibration {a extra : ℕ} (scales : EpochScales S a extra) (g E controlsCap : ℕ) :
    ∃ A : ℕ, ∀ {deg Q a₀ b₀ j : ℕ} (b : JointSchedule scales (E+1) deg Q a₀ b₀ j), 5*(E+2) ≤ deg →
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let d := CoverScale.initialDepth (Cube D) r n-1
      let tiles := GridHosts.tileCount axes d
      let T := epochs scales.τ n
      let cells := CoverScale.sites (Cube D) (EnrichedOuter.depth S (d+1) T)
      let copies := TeamScales.width n scales.α
      let R := b.physical.teamsPred n
      NativeGeometryWindow (8*(11920000+1500000+16008100*A+controlsCap)) (4*(E+2)) n r
        (b.physical.word n) (R+1) tiles ((fan S)^T*tiles)
        (routingRows (boundaryShape S (d+1) T) cells ((fan S)^T*tiles) ((R+1)*tiles)) ∧
      ∀ {teams time pins link inner : ℕ} {Edge : Type} (G : Wiring teams r time pins link inner n Edge)
        (order : Fin tiles ≃ (Fin axes → Deck (d+2)))
        (position : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
        (dir : Directory.Layout) (number : e.Entry → ℕ),
        let physical := {dir with sites := tiles, entries := (fan S)^T*tiles}
        SignedPacketInputBounds S (d+1) T cells ((R+1)*tiles) (60*logWidth r n) (b.physical.word n)
          (logWidth r n) E A g (Boundary.seedFormat G order position copies) physical rfl number := by
  obtain ⟨A,selected⟩ := scales.exists_frozen_packet_bounds g E
  refine ⟨A,?_⟩
  intro deg Q a₀ b₀ j b power
  let U := 8*(11920000+1500000+16008100*A+controlsCap)
  have measured := b.eventually_native_geometry_window U (4*(E+2)) (by omega)
  filter_upwards [measured,selected b] with n window inputs
  exact ⟨window,inputs⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalChargedSignedPacket
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Branch Crossing Cover VPVNP BurstRAM VerifierNetwork Packing ExternalSew TeamScales
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open TeamContraction TeamContraction.ProcessorSlots JointHeader RoutingISA GeometryAdvice GeometryAdviceRate
open _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {e : PaidIdentity F D m} {S : SiteSchedule e}
    {extra E dlog Q A B j : ℕ} (cube : FixedCube K) {s : EpochScales S (cube.pred+1) extra}
    {ι : Type} [Fintype ι] {aux : ι → F} {q : ℕ}

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
/-- Install the very same true table, header, program, literal, common field
packet and free description directory when the evaluator returns its measured
receipt. The share includes the actual lower-memory geometry endpoint. -/
theorem JointSchedule.eventually_install_signed_receipts (b : JointSchedule.{0} s (E+1) dlog Q A B j)
    (physical : UniversalMachine.Program) (adv : ℕ → ℕ) (poly : PolynomiallyBounded adv)
    (c k factor degree U : ℕ) (deg : E+2 ≤ dlog) :
    ∀ᶠ n : ℕ in atTop, SignedReaderInstallAt (aux:=aux) (q:=q) cube b physical adv c k factor degree U n := by
  filter_upwards [b.eventually_common_route_header (aux:=aux) (q:=q) cube adv poly c k,
    b.eventually_signed_profile_placement cube deg physical,
    b.eventually_signed_profile_clock (aux:=aux) (q:=q) adv poly c k factor,
    b.physical.eventually_nativePackets (G:=e) (aux:=aux) (q:=q) adv poly c k 1]
    with n header place clock short
  unfold SignedReaderInstallAt
  intro r₀ W₀ reserve₀ X Y P _ _ _ active o field scanTeams scanSites scanEntries hist order fit emit x fieldPos receipt
    desc ceiling source
  unfold SignedTableStartupAt
  intro r W R ξ link lit start V T entries reserve cap input first free l size ord common chart _ _ reader small
    dim len arena ell dir fresh
  let table := source.reserve ceiling
  have gates : table.size=ceiling := receipt.2.1
  have tablePaid : GeometryAdviceRate.ticks table.size reserve o field W+
      packetWords table.size reserve o field*W ≤ r*width n (95/100:ℝ) := by
    rw [gates]
    exact receipt.2.2.2
  have ready := header.2 chart reader small
  let loc : ReaderPlacement W := ⟨0,0,0,0,0,0,0,0,fun _ => 0⟩
  have bit := short chart reader small loc.valuation loc.entry loc.row loc.column loc.totals loc.extension
  change 1*((reader.packetAt loc).bits.length+_+_+1+_) < r at bit
  rw [one_mul,reader.packetAt_length] at bit
  have copied : reader.packetBitCount ≤ r := by omega
  have fits := place desc len reader.packetBitCount reserve table.size o field ready.2.1 copied fieldPos
    ((Nat.le_add_left ..).trans tablePaid)
  exact ⟨receipt.1,gates,copied,ready.1,fits.1,fits.2,fun L f a mem procs teams peers =>
    clock chart reader small L f a _ mem procs teams peers ((Nat.le_add_right ..).trans tablePaid)⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalChargedFrozenOutput
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Cover Epoch Packing DeckGrid PackedHistoryCircuit Packing.Inherited FrozenTape
open ExternalSew TeamContraction PackedHistoryCircuit.Normalized SelectedSchedule EnrichedOuter TeamScales Filter
open _root_.OAI.Computability.BorderVNP.Cube VPVNP TeamContraction.ProcessorSlots
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {e : PaidIdentity F D m} {S : SiteSchedule e}
local notation "axes" => Fintype.card (Cube D)

/-- Select the geometry ceiling once, before the field reader or the candidate
word. The resulting receipt installs the actual lowered table of the frozen
signed program at its designated free literal and computes the native stop
and branch-clock share on that same startup arena and free directory. -/
theorem EpochScales.exists_charged_signed_output {extra : ℕ} (cube : FixedCube K)
    (scales : EpochScales S (cube.pred+1) extra) (φ : K →+* F) (q E : ℕ) :
    let g := Fintype.card (e.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width)
    ∃ A : ℕ, ∀ {deg Q a₀ b₀ j : ℕ} (b : JointSchedule.{0} scales (E+1) deg Q a₀ b₀ j), 5*(E+2) ≤ deg →
    ∀ adv : ℕ → ℕ, PolynomiallyBounded adv → ∀ c k factor : ℕ, ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let d := CoverScale.initialDepth (Cube D) r n-1
      let tiles := GridHosts.tileCount axes d
      let T := epochs scales.τ n
      let cells := CoverScale.sites (Cube D) (EnrichedOuter.depth S (d+1) T)
      let copies := TeamScales.width n scales.α
      let R := b.physical.teamsPred n
      NativeGeometryWindow (8*(11920000+1500000+16008100*A+37)) (4*(E+2)) n r
        (b.physical.word n) (R+1) tiles ((fan S)^T*tiles)
        (routingRows (boundaryShape S (d+1) T) cells ((fan S)^T*tiles) ((R+1)*tiles)) ∧
      SignedReaderInstallAt (aux:=φ ∘ cube.table) (q:=q) cube b (cube.signedSiteProgram e) adv c k factor
        (4*(E+2)) (8*(11920000+1500000+16008100*A+37)) n ∧
      ∀ {teams time pins link inner : ℕ} {Edge : Type} (G : Wiring teams r time pins link inner n Edge)
        (order : Fin tiles ≃ (Fin axes → Deck (d+2)))
        (position : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
        (desc : ℕ) (number : e.Entry → ℕ),
        let dir := b.signedStartupDirectory n desc
        let physical : Directory.Layout := {dir with sites := tiles, entries := (fan S)^T*tiles}
        physical = dir ∧ SignedPacketInputBounds S (d+1) T cells ((R+1)*tiles) (60*logWidth r n) (b.physical.word n)
          (logWidth r n) E A g (Boundary.seedFormat G order position copies) physical rfl number := by
  intro g
  obtain ⟨A,selected⟩ := scales.exists_signed_output_calibration g E 37
  refine ⟨A,?_⟩
  intro deg Q a₀ b₀ j b power adv poly c k factor
  let U := 8*(11920000+1500000+16008100*A+37)
  have installed := b.eventually_install_signed_receipts (aux:=φ ∘ cube.table) (q:=q) cube
    (cube.signedSiteProgram e) adv poly c k factor (4*(E+2)) U (by omega)
  filter_upwards [selected b power,installed] with n checked deploy
  refine ⟨checked.1,deploy,?_⟩
  intro teams time pins link inner Edge G order position desc number dir physical
  let start := CoverScale.initialDepth (Cube D) (stretch b.ρ n) n
  let d := start-1
  have positive : 1 ≤ start := Nat.succ_pos _
  have depth : d+1=start := by dsimp only [d]; omega
  have grid : GridHosts.tileCount axes d=CoverScale.sites (Cube D) start := by
    rw [←depth]
    simp only [GridHosts.tileCount,CoverScale.sites,Fintype.card_fun,Fintype.card_fin]
  refine ⟨?_,checked.2 G order position dir number⟩
  dsimp only [physical,dir,JointSchedule.signedStartupDirectory,freeDirectory]
  rw [show GridHosts.tileCount axes (CoverScale.initialDepth (Cube D) (stretch b.ρ n) n-1) =
    CoverScale.sites (Cube D) (CoverScale.initialDepth (Cube D) (stretch b.ρ n) n) from grid]
  rfl

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalChosenSignedCalendar
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Branch Crossing Cover Epoch Packing DeckGrid PackedHistoryCircuit RoutingISA VPVNP
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule EnrichedOuter TeamScales
open Packing.Inherited FrozenTape ExternalSew TeamContraction TeamContraction.JointHeader TeamContraction.ProcessorSlots
open DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins
open RoutingISA.SignedTaskArena _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical
open scoped Classical BorderVNP.Epoch.Cube

set_option maxRecDepth 6500
set_option maxHeartbeats 1800000

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {G : PaidIdentity F D m}
    {S : SiteSchedule G} (cube : FixedCube K) {extra E deg Q a₀ b₀ j : ℕ}
    {scales : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{0} scales (E+1) deg Q a₀ b₀ j)
    (φ : K →+* F) (q : ℕ) (adv : ℕ → ℕ)

/-- Select the cube, shortening, fixed-source bounds and stretched batch before
any polynomial advice bound, field reader, candidate or pin assignment. Afterwards
one length threshold obtains every physical estimate for that characteristic. -/
theorem reductionHelper838a4c526f71 (G : PaidIdentity F D m) (φ : K →+* F) (q : ℕ) [CharP F q]
    (hm : 0 < m) (minimum : ℕ) :
    ringChar F = q ∧
    ∃ cube : FixedCube K, minimum ≤ cube.h*cube.b ∧
    ∃ S : SiteSchedule G, (∀ z ≥ S.floor, S.FitsLevels z ∧ S.HasLeaves z ∧ S.RunsEnriched.{1} z) ∧
    ∀ extra : ℕ, ∃ scales : EpochScales S (cube.pred+1) extra, ∃ C p : ℕ,
    ∀ E : ℕ, ∃ outputCoeff : ℕ, ∀ headerExtra Qextra sourceDigitCoeff sourceDigitPower : ℕ,
    let header := 8+headerExtra
    let Q := Qextra+1
    let g := Fintype.card (G.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width)
    let breadth := max ((g-1).size+1) sourceDigitCoeff
    ∃ A₀ a B₀ b₁ J j : ℕ, ∀ limit : ℝ, 0 < limit →
    ∃ b : JointSchedule.{0} scales (E+1) (max (5*(E+2)) p) Q 3076 (breadth+10) (sourceDigitPower+1),
      b.ω ≤ limit ∧ ∀ cut : ℕ, ∀ adv : ℕ → ℕ, PolynomiallyBounded adv → ∀ c k factor : ℕ,
      ∃ addr pow : ℕ, ∀ᶠ n : ℕ in atTop,
        SignedCalendarAt cube b φ q hm header C A₀ a B₀ b₁ J j outputCoeff addr pow cut adv c k factor n := by
  refine ⟨ringChar.eq F q,?_⟩
  obtain ⟨cube,width,S,physical,select⟩ := exists_signed_seed_schedule G φ q hm minimum
  refine ⟨cube,width,S,physical,?_⟩
  intro extra
  obtain ⟨scales,C,p,choose⟩ := select extra
  refine ⟨scales,C,p,?_⟩
  intro E
  obtain ⟨outputCoeff,outputs⟩ := scales.exists_charged_signed_output cube φ q E
  refine ⟨outputCoeff,?_⟩
  intro headerExtra Qextra sourceDigitCoeff sourceDigitPower header Q g breadth
  let sel := Cube.Tally.selectorWidth cube.pred cube.copies cube.h
  let routeK := 512*(cube.pred+1+sel+1)
  let fixed := (CubeConstants.install (cube.cubeID G)).slots
  let packet := Cube.Tally.argumentWidth cube.pred cube.b cube.h cube.copies cube.width
  let finish := Evaluator.ScheduleClock.cubeCoefficient cube.pred cube.b cube.h cube.copies cube.width packet
  let read := Cube.TeamRowClock.physicalCoefficient cube.pred cube.b cube.h cube.copies cube.width
  obtain ⟨A₀,a,B₀,b₁,J,j,batch⟩ := choose header E (5*(E+2)) Q 3076 (tableLimit G) (breadth+10)
    (sourceDigitPower+1) (16*(G.count+1)) 1 (E+2) (E+2) routeK fixed finish read
  refine ⟨A₀,a,B₀,b₁,J,j,?_⟩
  intro limit positive
  obtain ⟨b,cap,all⟩ := batch limit positive
  refine ⟨b,cap,?_⟩
  intro cut adv poly c k factor
  obtain ⟨addr,pow,tasks⟩ := b.eventually_frozen_signed_task cube φ q adv poly c k header
  refine ⟨addr,pow,?_⟩
  have output := outputs b (le_max_left ..) adv poly c k factor
  have blank := b.eventually_blank_signed_layout (aux := φ ∘ cube.table) (q := q) cube adv poly c k
  filter_upwards [all cut adv poly c k,output,blank,tasks] with n bounds emit free fits
  let r := stretch b.ρ n
  have digits : (g-1).size+1 ≤ breadth*(logWidth r n+1)^sourceDigitPower :=
    (le_max_left _ _).trans (Nat.le_mul_of_pos_right _ (pow_pos (Nat.succ_pos _) _))
  have report : b.physical.word n ≤ (logWidth r n+1)^(E+2) :=
    Nat.pow_le_pow_left (Nat.le_succ (logWidth r n)) _
  refine ⟨bounds.1,bounds.2.1,bounds.2.2.1,bounds.2.2.2.1,digits,report,bounds.2.2.2.2.1,
    bounds.2.2.2.2.2.1,bounds.2.2.2.2.2.2.1,bounds.2.2.2.2.2.2.2,emit,free,?_⟩
  exact fun l hn => fits l hn ⟨bounds.2.2.1.choose⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
set_option linter.all false
set_option autoImplicit false
open OAI
open OAI.Computability
open OAI.Computability.BorderVNP
open OAI.Computability.BorderVNP.Diagonal
open Filter Branch Crossing Cover Epoch Packing DeckGrid PackedHistoryCircuit RoutingISA VPVNP
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule EnrichedOuter TeamScales
open Packing.Inherited FrozenTape ExternalSew TeamContraction TeamContraction.JointHeader TeamContraction.ProcessorSlots
open DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins
open RoutingISA.SignedTaskArena _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical
open scoped Classical BorderVNP.Epoch.Cube
set_option maxRecDepth 6500
set_option maxHeartbeats 1800000
variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {G : PaidIdentity F D m}
    {S : SiteSchedule G} (cube : FixedCube K) {extra E deg Q a₀ b₀ j : ℕ}
    {scales : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{0} scales (E+1) deg Q a₀ b₀ j)
    (φ : K →+* F) (q : ℕ) (adv : ℕ → ℕ)
theorem solution (G : PaidIdentity F D m) (φ : K →+* F) (q : ℕ) [CharP F q]
    (hm : 0 < m) (minimum : ℕ) :
    ringChar F = q ∧
    ∃ cube : FixedCube K, minimum ≤ cube.h*cube.b ∧
    ∃ S : SiteSchedule G, (∀ z ≥ S.floor, S.FitsLevels z ∧ S.HasLeaves z ∧ S.RunsEnriched.{1} z) ∧
    ∀ extra : ℕ, ∃ scales : EpochScales S (cube.pred+1) extra, ∃ C p : ℕ,
    ∀ E : ℕ, ∃ outputCoeff : ℕ, ∀ headerExtra Qextra sourceDigitCoeff sourceDigitPower : ℕ,
    let header := 8+headerExtra
    let Q := Qextra+1
    let g := Fintype.card (G.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width)
    let breadth := max ((g-1).size+1) sourceDigitCoeff
    ∃ A₀ a B₀ b₁ J j : ℕ, ∀ limit : ℝ, 0 < limit →
    ∃ b : JointSchedule.{0} scales (E+1) (max (5*(E+2)) p) Q 3076 (breadth+10) (sourceDigitPower+1),
      b.ω ≤ limit ∧ ∀ cut : ℕ, ∀ adv : ℕ → ℕ, PolynomiallyBounded adv → ∀ c k factor : ℕ,
      ∃ addr pow : ℕ, ∀ᶠ n : ℕ in atTop,
        SignedCalendarAt cube b φ q hm header C A₀ a B₀ b₁ J j outputCoeff addr pow cut adv c k factor n := by
  first
  | exact @OAI.Computability.BorderVNP.Diagonal.reductionHelper838a4c526f71
  | apply OAI.Computability.BorderVNP.Diagonal.reductionHelper838a4c526f71 <;> assumption
end
