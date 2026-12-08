-- Prove2me | solution 1 for OAI.Computability.BorderVNP.Diagonal.exists_frozen_execution_calendar
-- status  : ACCEPTED   (prove)
-- author  : @plainreed
-- created : 2026-12-08T20:54:39.996906+00:00
-- url     : https://prove2.me/submissions/625f89b3-378f-4a19-8787-ea9a81cbc7ed

import Mathlib
import Definitions.hex_3f.hex_f1.Def_BorderCalendar433D01
import Definitions.hex_1e.hex_40.Def_BorderCalendar433D02
import Definitions.hex_81.hex_61.Def_BorderCalendar433D03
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
import Theorems.hex_5c.hex_9b.Thm_OAI_Computability_BorderVNP_Diagonal_JointSchedule_eventually_located_frozen_routing
import Theorems.hex_f4.hex_3b.Thm_OAI_Computability_BorderVNP_Diagonal_JointSchedule_eventually_located_signed_grid
import Theorems.hex_da.hex_73.Thm_OAI_Computability_BorderVNP_Diagonal_exists_chosen_signed_calendar
import Definitions.hex_a9.hex_20.Def_OAIQ682EF000

/- Derived from OpenAI, openai/math 3344da59991ed94f9ba711217b29c1d760badfa6
   (Apache 2.0). Adapted to Prove2Me, Lean 4.33.1. -/
set_option linter.all false
set_option autoImplicit false

namespace OAI.Computability.BorderVNP.FiniteEvaluator
end OAI.Computability.BorderVNP.FiniteEvaluator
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

-- OAI.Computability.BorderVNP.CubeMeanClock
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.MeanChoice

open TeamScales Filter

/-- Under the sparse Section 7.3 descriptor bounds the full label scan is strictly within the
public budget, uniformly for every positive team size. -/
theorem eventually_scanEnvelope {α : ℝ} (hα : 0 < α) (a : ℕ)
    (small : α*a < 1/10^6) (K B : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ r cells degree : ℕ, 1 ≤ r →
      (cells : ℝ) ≤ B*r*(n : ℝ)^(9/10 : ℝ) → (degree : ℝ) ≤ (n : ℝ)^(1/100 : ℝ) →
      (scanEnvelope K cells degree (labelCount α a n) : ℝ) < r*(n : ℝ)^(95/100 : ℝ) := by
  let e : ℝ := 9/10+1/100+4*α*a*6
  have gap : e < 95/100 := by dsimp [e]; linarith only [small]
  let C := (K:ℝ)*(B+1)*2*2^6
  filter_upwards [eventually_labelCount_power hα a 6, eventually_rpow_gap gap (C+1),
    eventually_ge_atTop 1] with n hZ hC hn
  intro r cells degree hr hv hm
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have npos := zero_lt_one.trans_le hn'
  have rpos := zero_lt_one.trans_le hr'
  have oneV : 1 ≤ r*(n:ℝ)^(9/10 : ℝ) := one_le_mul_of_one_le_of_one_le hr' (Real.one_le_rpow hn' (by norm_num))
  have hcells : (cells:ℝ)+1 ≤ (B+1)*r*(n:ℝ)^(9/10:ℝ) := by
    rw [add_mul,one_mul,add_mul]; exact add_le_add hv oneV
  have hdegree : (degree:ℝ)+1 ≤ 2*(n:ℝ)^(1/100:ℝ) := by
    rw [two_mul]; exact add_le_add hm (Real.one_le_rpow hn' (by norm_num))
  have halph : 0 < alphabet α n := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos npos _)
  have hzpos : 1 ≤ labelCount α a n := pow_pos halph a
  have hz : (labelCount α a n:ℝ)+1 ≤ 2*labelCount α a n := by
    have hz' : 1 ≤ (labelCount α a n:ℝ) := by exact_mod_cast hzpos
    linarith only [hz']
  have hz6 := pow_le_pow_left₀ (by positivity : 0 ≤ (labelCount α a n:ℝ)+1) hz 6
  rw [mul_pow] at hz6
  calc
    _ = (K:ℝ)*((cells:ℝ)+1)*((degree:ℝ)+1)*((labelCount α a n:ℝ)+1)^6 := by
      simp [scanEnvelope]
    _ ≤ K*((B+1)*r*(n:ℝ)^(9/10:ℝ))*(2*(n:ℝ)^(1/100:ℝ))*(2^6*(n:ℝ)^(4*α*a*(6:ℕ))) := by
      gcongr
      exact hz6.trans (mul_le_mul_of_nonneg_left hZ (by positivity))
    _ = r*(C*(n:ℝ)^e) := by dsimp [e,C]; rw [Real.rpow_add npos,Real.rpow_add npos]; ring
    _ < r*((C+1)*(n:ℝ)^e) := by gcongr; exact lt_add_one _
    _ ≤ _ := mul_le_mul_of_nonneg_left hC rpos.le

end Cube.MeanChoice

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

-- OAI.Computability.BorderVNP.CubeISAOwnedDigits
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.Owned

private theorem consRank {r n : ℕ} (x : Fin r) (f : Fin n → Fin r) :
    (finFunctionFinEquiv (Fin.cons x f) : ℕ) = x.val + r * (finFunctionFinEquiv f : ℕ) := by
  rw [finFunctionFinEquiv_apply, Fin.sum_univ_succ, finFunctionFinEquiv_apply, Finset.mul_sum]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, pow_zero, mul_one, pow_succ']
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem insertDigit_step {r : ℕ} (x : Fin r) (place digit tail : ℕ) :
    insertDigit r (r * place) digit (x.val + r * tail) =
      x.val + r * insertDigit r place digit tail := by
  have hx := x.isLt
  have hr : 0 < r := Nat.zero_lt_of_lt hx
  have hm : (x.val + r * tail) % r = x.val := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
  have hd : (x.val + r * tail) / r = tail := by
    rw [Nat.add_mul_div_left _ _ hr, Nat.div_eq_of_lt hx, Nat.zero_add]
  unfold insertDigit
  rw [Nat.mod_mul, hm, hd, ← Nat.div_div_eq_div_mul, hd]
  ring

/-- The ordinary word-arithmetic formula is the exact `finFunctionFinEquiv` code
of the full tuple with its specified coordinate inserted. -/
theorem rank_insertNth {r n : ℕ} (i : Fin (n+1)) (digit : Fin r) (tail : Fin n → Fin r) :
    (finFunctionFinEquiv (i.insertNth (α := fun _ => Fin r) digit tail) : ℕ) =
      insertDigit r (r^i.val) digit.val (finFunctionFinEquiv tail).val := by
  induction n with
  | zero =>
    obtain rfl : i = 0 := Fin.ext (by have := i.isLt; omega)
    rw [Fin.insertNth_zero', consRank]
    simp [insertDigit, Nat.mod_one]
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      rw [Fin.insertNth_zero', consRank]
      simp [insertDigit, Nat.mod_one]
    | succ i =>
      rw [← Fin.cons_self_tail tail, Fin.insertNth_succ_cons, consRank, ih, consRank,
        Fin.val_succ, pow_succ', insertDigit_step]

end Cube.Physical.Owned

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

-- OAI.Computability.BorderVNP.DiagonalExternalSewIntervals
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Finset
open scoped Classical

variable {F : Type} {link : ℕ} (start : F → Bool → ℕ) (g : ℕ)

/-- Both ends agree on the original order of the bits in a cable. -/
theorem pieceOffset_strictMono (c : Pieces start g link) : StrictMono (pieceOffset start g c) :=
  fun _ _ h => ((pieceOffsets start g c).orderIsoOfFin rfl).strictMono h

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalExternalSewFieldCount
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Finset
open scoped Classical

variable {F T : Type} {r R : ℕ} (ends : Bool × F ↪ T × (Fin r × Fin R))
variable (literal stride link g : ℕ)

private theorem ordinal_inj : Function.Injective (fieldOrdinal (r := r) (R := R)) := by
  intro v w h
  apply finProdFinEquiv.injective
  apply Fin.ext
  simpa [fieldOrdinal,finProdFinEquiv_apply_val,Nat.add_comm,Nat.mul_comm] using h

private theorem proc_le {v w : Fin r × Fin R} (h : fieldOrdinal v ≤ fieldOrdinal w) : v.1.val ≤ w.1.val := by
  by_contra! hz
  have hx := Nat.mul_le_mul_right R (Nat.succ_le_of_lt hz)
  rw [Nat.succ_mul] at hx
  have := w.2.isLt
  dsimp [fieldOrdinal] at h
  omega

private theorem gap (fits : R*link ≤ stride) (a b : Bool × F) (k : ℕ)
    (h : fieldOrdinal (ends a).2 + k ≤ fieldOrdinal (ends b).2) :
    endStart ends literal stride link a.2 a.1 + k*link ≤ endStart ends literal stride link b.2 b.1 := by
  have hz (x : Bool × F) : endStart ends literal stride link x.2 x.1 =
      fieldOrdinal (ends x).2 * link + (ends x).2.1.val*(stride-R*link) + literal := by
    rcases x with ⟨s,f⟩
    unfold endStart fieldOrdinal
    rw [show stride = (stride-R*link)+R*link from (Nat.sub_add_cancel fits).symm] at ⊢
    rw [Nat.add_sub_cancel]
    ring
  have hl := Nat.mul_le_mul_right link h
  have hp := Nat.mul_le_mul_right (stride-R*link) (proc_le (show fieldOrdinal (ends a).2 ≤ fieldOrdinal (ends b).2 by omega))
  rw [Nat.add_mul] at hl
  rw [hz a,hz b]
  omega

private theorem same_block_lt {x y b : ℕ} (hb : 0 < b) (he : x/b = y/b) : x < y+b := by
  have hx := Nat.div_add_mod' x b
  have hy := Nat.div_add_mod' y b
  have hm := Nat.mod_lt x hb
  rw [he] at hx
  omega

private theorem sample_block (c : Pieces (endStart ends literal stride link) g link) (s : Bool) :
    (endStart ends literal stride link c.1 s + (sample ends literal stride link g c).val)/g =
      (endBlock ends literal stride link g c s).2 := by
  have h := pieceOffset_blocks _ _ c ⟨0,pieceWidth_pos _ _ c⟩
  cases s
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

variable {ends literal stride link g}

/-- One fixed-width block meets at most two successive fields in the actual
processor-major order, including the gap for literal and additional pin fields. -/
theorem field_ordinal_le_succ {a b : Bool × F} {i j : Fin link}
    (fits : R*link ≤ stride) (hg : 0 < g) (small : g ≤ link)
    (he : (endStart ends literal stride link a.2 a.1 + i.val)/g =
      (endStart ends literal stride link b.2 b.1 + j.val)/g) :
    fieldOrdinal (ends a).2 ≤ fieldOrdinal (ends b).2+1 := by
  by_contra! h
  have hh := gap ends literal stride link fits b a 2 (by omega)
  have hc := same_block_lt hg he
  have hj := j.isLt
  omega

/-- The public descriptors for positive exterior cables at one site of one
team number at most four. Empty intervals receive no descriptors. -/
theorem ends_per_block [Fintype F] [DecidableEq T] (fits : R*link ≤ stride) (hg : 0 < g) (small : g ≤ link) (u : T) (s : ℕ) :
    (univ.filter fun x : Bool × Pieces (endStart ends literal stride link) g link =>
      endBlock ends literal stride link g x.2 x.1 = (u,s)).card ≤ 4 := by
  let L := endStart ends literal stride link
  let A := {x : Bool × Pieces L g link // endBlock ends literal stride link g x.2 x.1 = (u,s)}
  let code (x : A) : Fin 2 × Fin 2 :=
    (⟨fieldOrdinal (ends (x.val.1,x.val.2.1)).2 % 2, Nat.mod_lt _ (by decide)⟩,
     ⟨(endBlock ends literal stride link g x.val.2 (!x.val.1)).2 % 2, Nat.mod_lt _ (by decide)⟩)
  have inj : Function.Injective code := by
    rintro ⟨⟨a,c⟩,ha⟩ ⟨⟨b,d⟩,hb⟩ he
    have hx := congrArg (fun y : Fin 2 × Fin 2 => y.1.val) he
    have hy := congrArg (fun y : Fin 2 × Fin 2 => y.2.val) he
    dsimp only [code] at hx hy
    let i := sample ends literal stride link g c
    let j := sample ends literal stride link g d
    have site : (L c.1 a + i.val)/g = (L d.1 b + j.val)/g :=
      (sample_block _ _ _ _ _ c a).trans ((congrArg Prod.snd (ha.trans hb.symm)).trans
        (sample_block _ _ _ _ _ d b).symm)
    have h₁ := field_ordinal_le_succ (a := (a,c.1)) (b := (b,d.1)) fits hg small site
    have h₂ := field_ordinal_le_succ (a := (b,d.1)) (b := (a,c.1)) fits hg small site.symm
    have hv : fieldOrdinal (ends (a,c.1)).2 = fieldOrdinal (ends (b,d.1)).2 := by omega
    have hteam := congrArg Prod.fst (ha.trans hb.symm)
    change (ends (a,c.1)).1 = (ends (b,d.1)).1 at hteam
    have hfield := ends.injective (Prod.ext hteam (ordinal_inj hv))
    rcases c with ⟨f,c,hc⟩
    rcases d with ⟨z,d,hd⟩
    change (a,f) = (b,z) at hfield
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hfield
    have ij := same_block_lt hg site
    have ji := same_block_lt hg site.symm
    change L f a + i.val < L f a + j.val + g at ij
    change L f a + j.val < L f a + i.val + g at ji
    have nr (v w : Fin link) (h : v.val < w.val+g) :
        (L f (!a)+v.val)/g ≤ (L f (!a)+w.val)/g + 1 := by
      rw [← Nat.add_div_right _ hg]
      exact Nat.div_le_div_right (by omega)
    have rem₁ := nr i j (by omega)
    have rem₂ := nr j i (by omega)
    have hi := sample_block ends literal stride link g (⟨f,⟨c,hc⟩⟩ : Pieces L g link) (!a)
    have hj := sample_block ends literal stride link g (⟨f,⟨d,hd⟩⟩ : Pieces L g link) (!a)
    change (L f (!a)+i.val)/g = _ at hi
    change (L f (!a)+j.val)/g = _ at hj
    rw [hi,hj] at rem₁ rem₂
    have hremote : (endBlock ends literal stride link g (⟨f,⟨c,hc⟩⟩ : Pieces L g link) (!a)).2 =
      (endBlock ends literal stride link g (⟨f,⟨d,hd⟩⟩ : Pieces L g link) (!a)).2 := by omega
    have hlocal := congrArg Prod.snd (ha.trans hb.symm)
    have hcd : c = d := by
      cases a
      · exact Prod.ext hlocal hremote
      · exact Prod.ext hremote hlocal
    subst d
    rfl
  simpa [A,Fintype.card_subtype] using Fintype.card_le_of_injective code inj

private theorem ordinal_le_of_raw {a b : Bool × F} {i j : Fin link}
    (fits : R*link ≤ stride)
    (he : endStart ends literal stride link a.2 a.1 + i.val =
      endStart ends literal stride link b.2 b.1 + j.val) :
    fieldOrdinal (ends a).2 ≤ fieldOrdinal (ends b).2 := by
  by_contra! h
  have hz := gap ends literal stride link fits b a 1 (by omega)
  have := j.isLt
  omega

/-- All bits in the incident exterior intervals at one team and block together
fit in its actual `g` raw slots. Distinct intervals cannot claim the same bit. -/
theorem width_per_block [Fintype F] [DecidableEq T] (fits : R*link ≤ stride) (hg : 0 < g) (u : T) (s : ℕ) :
    (∑ x : {x : Bool × Pieces (endStart ends literal stride link) g link //
      endBlock ends literal stride link g x.2 x.1 = (u,s)}, pieceWidth _ _ x.val.2) ≤ g := by
  let L := endStart ends literal stride link
  let A := {x : Bool × Pieces L g link // endBlock ends literal stride link g x.2 x.1 = (u,s)}
  let Bits := Σ x : A, Fin (pieceWidth L g x.val.2)
  let pos (x : Bits) := L x.1.val.2.1 x.1.val.1 + (pieceOffset L g x.1.val.2 x.2).val
  let loc (x : Bits) : Fin g := ⟨pos x % g,Nat.mod_lt _ hg⟩
  have addr (x : Bits) : pos x / g = s := by
    have h := pieceOffset_blocks L g x.1.val.2 x.2
    have he := congrArg Prod.snd x.1.property
    rcases x with ⟨⟨⟨a,c⟩,ha⟩,i⟩
    cases a
    · exact (congrArg Prod.fst h).trans he
    · exact (congrArg Prod.snd h).trans he
  have hi : Function.Injective loc := by
    intro x y h
    have hx := Nat.div_add_mod' (pos x) g
    have hy := Nat.div_add_mod' (pos y) g
    have hm := congrArg Fin.val h
    change pos x % g = pos y % g at hm
    rw [addr x,hm] at hx
    rw [addr y] at hy
    have he := hx.symm.trans hy
    rcases x with ⟨⟨⟨a,⟨f,⟨c,hc⟩⟩⟩,ha⟩,i⟩
    rcases y with ⟨⟨⟨b,⟨z,⟨d,hd⟩⟩⟩,hb⟩,j⟩
    let ci : Pieces L g link := ⟨f,⟨c,hc⟩⟩
    let cj : Pieces L g link := ⟨z,⟨d,hd⟩⟩
    change L f a + (pieceOffset L g ci i).val = L z b + (pieceOffset L g cj j).val at he
    have hv := Nat.le_antisymm (ordinal_le_of_raw (a := (a,f)) (b := (b,z)) fits he)
      (ordinal_le_of_raw (a := (b,z)) (b := (a,f)) fits he.symm)
    have ht := congrArg Prod.fst (ha.trans hb.symm)
    change (ends (a,f)).1 = (ends (b,z)).1 at ht
    have hfield := ends.injective (Prod.ext ht (ordinal_inj hv))
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hfield
    have hoff := Fin.ext (Nat.add_left_cancel he)
    have hcd := (pieceOffset_blocks L g ci i).symm.trans
      ((congrArg (blockPair L g f) hoff).trans (pieceOffset_blocks L g cj j))
    change c = d at hcd
    subst d
    have hij := (pieceOffset_strictMono L g ci).injective hoff
    subst j
    rfl
  simpa [Bits,A,Fintype.card_sigma] using Fintype.card_le_of_injective loc hi

end Diagonal.ExternalSew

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

-- OAI.Computability.BorderVNP.PackedDirectoryBits
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

/-- With the consecutive initial-site slot allocation, all three passes together inspect
at most eight candidates per team and initial site, independently of the bit widths. -/
theorem Layout.candidates_le (d : Layout) (hb : 0 < d.block) (fields : d.fields ≤ 2)
    (room : d.processors*d.literal ≤ d.sites*d.block) (sites : d.processors ≤ d.sites)
    (entries : d.entries ≤ d.teams*d.sites) : d.candidates ≤ 8*(d.teams*d.sites) := by
  have hmul : (d.processors*(d.literal/d.block))*d.block ≤ d.sites*d.block := by
    rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)).trans room
  have hpieces : d.processors*(d.literal/d.block+2) ≤ 3*d.sites := by
    have h := Nat.le_of_mul_le_mul_right hmul hb
    rw [Nat.mul_add]
    omega
  calc
    d.candidates = 2*d.entries + (d.teams*d.fields)*(d.processors*(d.literal/d.block+2)) := by
      unfold candidates; ring
    _ ≤ 2*(d.teams*d.sites) + (d.teams*2)*(3*d.sites) := Nat.add_le_add
      (Nat.mul_le_mul_left _ entries) (Nat.mul_le_mul (Nat.mul_le_mul_left _ fields) hpieces)
    _ = _ := by ring

end Packing.Directory

end BorderVNP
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

-- OAI.Computability.BorderVNP.CubeISAOwnedPackets
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.Owned

variable {n d blocks : ℕ}

/-- The arithmetic readout for every field of the counter. -/
theorem packetDigits_values (t : Fin (packetTrials n d blocks)) :
    let x := packetDigits n d blocks t
    x.2.val = t.val % blocks ∧
    x.1.2 = decide (t.val / blocks % 2 = 1) ∧
    ∀ j : Fin n, let v := t.val / blocks / 2 / (d*d)^j.val % (d*d)
                 (x.1.1 j).1.val = v / d ∧ (x.1.1 j).2.val = v % d := by
  refine ⟨rfl, ?_, fun _ => ⟨rfl, rfl⟩⟩
  change ((_ : Fin 2) == 1) = _
  rw [Bool.eq_iff_iff]
  simp [Fin.ext_iff, Fin.modNat, Fin.divNat]

end Cube.Physical.Owned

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

-- OAI.Computability.BorderVNP.CubeISAOwnedPacketRank
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.Owned

variable {n d blocks : ℕ}

private theorem rank_tail (t : Fin (packetTrials n d blocks)) :
    (finFunctionFinEquiv (fun j => finProdFinEquiv ((packetDigits n d blocks t).1.1 j))).val =
      t.val / blocks / 2 := by
  let code := (finProdFinEquiv.symm (finProdFinEquiv.symm t).1).1
  have he (j : Fin n) : finProdFinEquiv ((packetDigits n d blocks t).1.1 j) =
      finFunctionFinEquiv.symm code j := Equiv.apply_symm_apply ..
  rw [funext he, Equiv.apply_symm_apply]
  rfl

/-- Reading the index on a valid local trial produces the same global index
as directly reading the resulting physical packet. -/
theorem trialPacketIndex_eq (i : Fin (n+1)) (s : Symbols d)
    (t : {t : Fin (packetTrials n d blocks) // packetTrialValid t}) :
    trialPacketIndex d ((d*d)^i.val) blocks s.val.1.val s.val.2.val t.val.val =
      packetIndex (packetRowEquiv i s t).val := by
  let x := packetDigits n d blocks t.val
  let p := (packetRowEquiv i s t).val
  have codes : (fun j => finProdFinEquiv (p.1.1 j).val) =
      i.insertNth (α := fun _ => Fin (d*d)) (finProdFinEquiv s.val)
        (fun j => finProdFinEquiv (x.1.1 j)) := by
    apply Fin.eq_insertNth_iff.mpr
    exact ⟨by simp [p, packetRowEquiv], by ext j; simp [p, packetRowEquiv, Fin.removeNth, x]⟩
  have orientation : x.1.2.toNat = t.val.val / blocks % 2 := by
    rw [(packetDigits_values t.val).2.1]
    have hr := Nat.mod_lt (t.val.val / blocks) (by decide : 0 < 2)
    by_cases h : t.val.val / blocks % 2 = 1
    · simp [h]
    · simp [h]; omega
  change _ = ((finFunctionFinEquiv (fun j => finProdFinEquiv (p.1.1 j).val)).val * 2 +
    x.1.2.toNat) * blocks + x.2.val
  rw [codes, rank_insertNth, rank_tail, orientation, (packetDigits_values t.val).1]
  simp [trialPacketIndex, finProdFinEquiv, Nat.add_comm, Nat.mul_comm]

/-- Every candidate address, including a rejected one, fits in the padded
global packet bank. Thus a single interval allocation covers the entire scan. -/
theorem trialPacketIndex_lt (i : Fin (n+1)) (s : Symbols d) (t : Fin (packetTrials n d blocks)) :
    trialPacketIndex d ((d*d)^i.val) blocks s.val.1.val s.val.2.val t.val <
      (d*d)^(n+1)*2*blocks := by
  let low := finProdFinEquiv.symm t
  let upper := finProdFinEquiv.symm low.1
  let full : Fin ((d*d)^(n+1)) := finFunctionFinEquiv (i.insertNth (α := fun _ => Fin (d*d))
    (finProdFinEquiv s.val) (finFunctionFinEquiv.symm upper.1))
  let addr := finProdFinEquiv (finProdFinEquiv (full, upper.2), low.2)
  have hf : full.val = insertDigit (d*d) ((d*d)^i.val) (s.val.1.val*d+s.val.2.val)
      (t.val/blocks/2) := by
    dsimp only [full]
    rw [rank_insertNth, Equiv.apply_symm_apply]
    change insertDigit _ _ (s.val.2.val + d*s.val.1.val) _ = _
    rw [show s.val.2.val + d*s.val.1.val = s.val.1.val*d+s.val.2.val by ring]
    rfl
  have eqn : addr.val = trialPacketIndex d ((d*d)^i.val) blocks s.val.1.val s.val.2.val t.val := by
    change t.val%blocks + blocks*(t.val/blocks%2 + 2*full.val) = _
    rw [hf]
    unfold trialPacketIndex
    ring
  exact eqn ▸ addr.isLt

end Cube.Physical.Owned

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISATableModel
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open Finset

/-- A stored index has the form base plus an offset within the corresponding array. -/
theorem TableLayout.contains_offset (l : TableLayout) {a : TableArray} {i : ℕ} (hi : i < l.length a) :
    l.contains a (l.base a+i) := ⟨Nat.le_add_right .., Nat.add_lt_add_left hi _⟩

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISATableBounds
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open Finset

variable {l : TableLayout} {w : ℕ}

/-- Every interval member represents an actual word address. -/
theorem TableLayout.Allocated.address {a : TableArray} {i : ℕ} (al : l.Allocated w) (hi : l.contains a i) :
    i < 2^w := hi.2.trans_le (al.fits a)

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISATableAddressImage
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open Finset

/-- The word-level partner length equals the public schedule's list length. -/
theorem TableLayout.partnerLength_eq (l : TableLayout) (row : ℕ → TableRow) (u v j : Fin l.teams) :
    l.partnerLength row u v j = Routing.scheduledLength u j v (Routing.demand (l.widthMatrix row) u j) := by
  simp only [TableLayout.partnerLength, u.isLt, v.isLt, j.isLt, and_self, dite_true]
  by_cases h : u = j
  · subst j
    simp [Routing.scheduledLength]
  · rw [Routing.demand, ite_eq_right h]
    rfl

/-- The square array of used lengths agrees with the oriented load computed from actual
cyclic relay assignment. -/
theorem TableLayout.legPrefix_eq_legLoad (l : TableLayout) (row : ℕ → TableRow) (hR : 2 < l.teams)
    (u v : Fin l.teams) : l.legPrefix row u v l.teams = Routing.legLoad hR (l.widthMatrix row) u v := by
  rw [TableLayout.legPrefix, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun j _ => (l.partnerLength_eq row u v j).trans (Routing.scheduledLength_eq ..)

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISATableIntervalImage
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open Finset

/-- A transmission's accessed fields lie in the actual allocated record array. -/
theorem TableLayout.contains_record {l : TableLayout} {i q : ℕ} (hi : i < l.count) (hq : q < 7) :
    l.contains .records (7*i+l.records+q) := by
  change l.records ≤ _ ∧ _ < l.records+7*l.count
  omega

end RoutingISA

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

-- OAI.Computability.BorderVNP.CubeLabelISATicks
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open Finset

/-- The fitted scoring and commit allowances in one complete iteration, including
its loop guard. The dependence on the number of incident descriptors is linear. -/
theorem cellTicks_exact (z c : ℕ) (degree : ℕ → ℕ) :
    cellTicks z (fun i => scoreTicks (z+1) (degree i)) (fun i => commitTicks (z+1) (degree i)) c =
      let Z := z+1
      let G := Z^2+Z
      24*(Z+1)*G*degree c + (18*(Z+1)*G+8*Z+11) := by
  dsimp [cellTicks,scoreTicks,commitTicks]
  ring

/-- The loop's allowance is an explicit affine function of the number of cells
and the total number of incidences, with no maximal-degree replacement. -/
theorem assignmentTicks_exact (setupSlots z cells : ℕ) (degree : ℕ → ℕ) :
    assignmentTicks setupSlots z cells degree =
      let Z := z+1
      let G := Z^2+Z
      setupSlots+1 + 24*(Z+1)*G*(∑ c ∈ range cells, degree c) +
        (18*(Z+1)*G+8*Z+11)*cells := by
  simp only [assignmentTicks,cellTicks_exact,Nat.Ico_zero_eq_range,sum_add_distrib,
    ← mul_sum, sum_const,card_range,smul_eq_mul]
  ring

private theorem coefficients (Z : ℕ) :
    24*(Z+1)*(Z^2+Z) ≤ 200*(Z+1)^3 ∧ 18*(Z+1)*(Z^2+Z)+8*Z+11 ≤ 200*(Z+1)^3 := by
  constructor <;> nlinarith only [Nat.zero_le (Z^3), Nat.zero_le (Z^2), Nat.zero_le Z]

/-- A fixed setup of fewer than 200 slots and the sparse public scan together
fit a cubic alphabet factor times one plus the cell and incidence counts. -/
theorem assignmentTicks_le {setupSlots : ℕ} (hs : setupSlots < 200) (z cells : ℕ) (degree : ℕ → ℕ) :
    assignmentTicks setupSlots z cells degree ≤
      200*(1+cells+(∑ c ∈ range cells, degree c))*((z+1)+1)^3 := by
  rw [assignmentTicks_exact]
  let Z := z+1
  let D := ∑ c ∈ range cells, degree c
  have hz : 1 ≤ (Z+1)^3 := Nat.one_le_pow _ _ (by omega)
  have hsetup : setupSlots+1 ≤ 200*(Z+1)^3 := Nat.le_trans hs (Nat.le_mul_of_pos_right _ hz)
  obtain ⟨hd,hc⟩ := coefficients Z
  calc
    _ ≤ 200*(Z+1)^3 + 200*(Z+1)^3*D + 200*(Z+1)^3*cells :=
      Nat.add_le_add (Nat.add_le_add hsetup (Nat.mul_le_mul_right _ hd)) (Nat.mul_le_mul_right _ hc)
    _ = _ := by dsimp [Z,D]; ring

end RoutingISA.LabelTrial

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

-- OAI.Computability.BorderVNP.RoutingISARelayModel
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open Finset

/-- At a fixed relay the total number of occupied inner iterations is at most
the exterior budget plus one incomplete round per endpoint pair. -/
theorem relayIterations_le (l : TableLayout) (row : ℕ → TableRow) (hR : 2 < l.teams)
    (v : Fin l.teams) (X : ℕ)
    (budget : ∀ u, ∑ j, Routing.demand (l.widthMatrix row) u j ≤ X / 64) :
    ∑ u ∈ Ico 0 l.teams, ∑ j ∈ Ico (u+1) l.teams, l.partnerLength row u v j ≤ X+l.teams^2 := by
  have one (u : Fin l.teams) :
      ∑ j ∈ Ico (u.val+1) l.teams, l.partnerLength row u v j ≤ X/(64*(l.teams-2))+l.teams := by
    calc
      _ ≤ ∑ j ∈ range l.teams, l.partnerLength row u v j := by
        apply sum_le_sum_of_subset_of_nonneg
        · exact fun j hj ↦ mem_range.mpr (mem_Ico.mp hj).2
        · exact fun _ _ _ ↦ Nat.zero_le _
      _ = Routing.legLoad hR (l.widthMatrix row) u v := l.legPrefix_eq_legLoad row hR u v
      _ ≤ X/(64*(l.teams-2))+l.teams := by
        rw [← Nat.div_div_eq_div_mul]
        exact (Routing.legLoad_le hR _ u v).trans (Nat.add_le_add_right
          (Nat.div_le_div_right (budget u)) _)
  have denom : l.teams ≤ 64*(l.teams-2) := by omega
  have prod : l.teams * (X/(64*(l.teams-2))) ≤ X :=
    (Nat.mul_le_mul_right _ denom).trans (Nat.mul_div_le X _)
  calc
    _ = ∑ u : Fin l.teams, ∑ j ∈ Ico (u.val+1) l.teams, l.partnerLength row u v j := by
      rw [Nat.Ico_zero_eq_range]
      exact (Fin.sum_univ_eq_sum_range (fun u ↦ ∑ j ∈ Ico (u+1) l.teams, l.partnerLength row u v j) _).symm
    _ ≤ ∑ _u : Fin l.teams, (X/(64*(l.teams-2))+l.teams) := sum_le_sum fun u _ ↦ one u
    _ = l.teams * (X/(64*(l.teams-2))) + l.teams^2 := by simp [Nat.mul_add,pow_two]
    _ ≤ X+l.teams^2 := Nat.add_le_add_right prod _

/-- A single team's physical relay scan uses O(X+R²) native ticks, including
all zero-length pair scans and all guard ticks. -/
theorem relayCheckCost_le (l : TableLayout) (row : ℕ → TableRow) (hR : 2 < l.teams)
    (v : Fin l.teams) (X : ℕ)
    (budget : ∀ u, ∑ j, Routing.demand (l.widthMatrix row) u j ≤ X/64) :
    relayCheckCost l.teams (fun u j ↦ l.partnerLength row u v j) ≤
      tableSetup.slots+6+l.teams*4+l.teams^2*(scheduledLengthWord.slots+4)+
        (X+l.teams^2)*(relayBody.slots+1) := by
  let len := fun (u j : ℕ) ↦ l.partnerLength row u v j
  let K := scheduledLengthWord.slots+4
  let B := relayBody.slots+1
  have each (u : ℕ) :
      relayRowCost l.teams len u+1 ≤ 4 + l.teams*K +
        (∑ j ∈ Ico (u+1) l.teams, len u j)*B := by
    have eq (j : ℕ) : relayPairCost (len u j)+1 = K+len u j*B := by
      dsimp [relayPairCost,K,B]; omega
    simp only [relayRowCost,eq,sum_add_distrib,sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.cast_id,←sum_mul]
    have bound := Nat.mul_le_mul_right K (Nat.sub_le l.teams (u+1))
    omega
  have bound := sum_le_sum (s := Ico 0 l.teams) (fun u _ ↦ each u)
  simp only [sum_add_distrib,sum_const,Nat.card_Ico,Nat.sub_zero,nsmul_eq_mul,Nat.cast_id,←sum_mul] at bound
  have prod := Nat.mul_le_mul_right B (relayIterations_le l row hR v X budget)
  unfold relayCheckCost
  change tableSetup.slots+4+1+((∑ u ∈ Ico 0 l.teams, (relayRowCost l.teams len u+1))+1) ≤
    tableSetup.slots+6+l.teams*4+l.teams^2*K+(X+l.teams^2)*B
  rw [pow_two, Nat.mul_assoc]
  change _ ≤ tableSetup.slots+6+l.teams*4+l.teams*(l.teams*K)+(X+l.teams*l.teams)*B
  rw [pow_two] at prod
  change (∑ u ∈ Ico 0 l.teams, ∑ j ∈ Ico (u+1) l.teams, len u j)*B ≤
    (X+l.teams*l.teams)*B at prod
  simp only [sum_add_distrib,sum_const,Nat.card_Ico,Nat.sub_zero,nsmul_eq_mul,Nat.cast_id,mul_one]
  omega

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISAPaddingSchedule
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- With the actual rounded per-partner field width, the number of scan ticks is linear in
the exterior budget of (7.2) and the team count, independently of literal or pin lengths. -/
theorem BroadcastFrame.linkCheckTicks_le_exterior (f : BroadcastFrame) (ξ : ℝ) (n setup extra : ℕ)
    (hlink : f.link = TeamScales.link ξ f.teams n) :
    f.linkCheckTicks setup extra ≤ (setup+extra+(zeroScanBody.slots+1)+6) *
      (TeamScales.exterior ξ f.processors n + f.teams+1) := by
  let X := TeamScales.exterior ξ f.processors n
  let nbits := TeamScales.width n (1-ξ)
  let total := X+f.teams+1
  let perBit := zeroScanBody.slots+1
  have hcap : f.teams*f.capacity ≤ X := by
    change f.teams*(f.link*f.processors) ≤ f.processors*nbits
    have h := Nat.div_mul_le_self nbits f.teams
    change f.link = nbits/f.teams at hlink
    rw [hlink]
    calc
      _ = f.processors * (nbits/f.teams*f.teams) := by ring
      _ ≤ f.processors * nbits := Nat.mul_le_mul_left _ h
  have hsetup := Nat.le_mul_of_pos_right (setup+1) (Nat.zero_lt_succ (X+f.teams))
  have hteam : (extra+5)*f.teams ≤ (extra+5)*total :=
    Nat.mul_le_mul_left _ (by dsimp [total]; omega)
  have hbits : perBit*(f.teams*f.capacity) ≤ perBit*total :=
    Nat.mul_le_mul_left _ (by dsimp [total]; omega)
  calc
    f.linkCheckTicks setup extra = (setup+1) + (extra+5)*f.teams + perBit*(f.teams*f.capacity) := by
      simp only [BroadcastFrame.linkCheckTicks,perBit]
      ring
    _ ≤ (setup+1)*total + (extra+5)*total + perBit*total :=
      Nat.add_le_add (Nat.add_le_add hsetup hteam) hbits
    _ = _ := by change _ = (setup+extra+perBit+6)*total; ring

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionScheduled
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

private theorem addFieldVal {w : ℕ} (base : Word w) (k : ℕ) (h : base.val+k < 2^w) :
    (base + Fin.ofNat _ k).val = base.val+k := by
  rw [Fin.val_add, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : k < 2^w), Nat.mod_eq_of_lt h]

private theorem cursorVal {w : ℕ} (base stride i : ℕ) (h : base + i*stride < 2^w) :
    (cursorAt (Fin.ofNat _ base : Word w) (Fin.ofNat _ stride) i).val = base + i*stride := by
  induction i with
  | zero =>
    simp only [cursorAt, zero_nsmul, add_zero, Nat.zero_mul] at h ⊢
    exact Nat.mod_eq_of_lt (by omega)
  | succ i ih =>
    rw [Nat.succ_mul] at h ⊢
    have prior := ih (by omega)
    rw [cursorAt, succ_nsmul, ← add_assoc]
    change (cursorAt (Fin.ofNat _ base : Word w) (Fin.ofNat _ stride) i + Fin.ofNat _ stride).val = _
    rw [addFieldVal _ _ (by omega), prior, Nat.add_assoc]

/-- After scheduling, the actual two-cursor load returns the kind, original
endpoint numbers, recorded bit length, and the newly computed ordinal for this row. -/
theorem tableRange_fields {l : TableLayout} {row : ℕ → TableRow} {w : ℕ}
    {before : ℕ → ℕ} {m : Memory w} (image : l.Image row before (readings m)) (al : l.Allocated w)
    (initial : l.recordsMatch row before) {i : ℕ} (hi : i < l.count) :
    let r := tableRange l m i
    r.kind.val = (row i).kind ∧ r.teamA.val = (row i).first ∧ r.teamB.val = (row i).second ∧
      r.width.val = (row i).width ∧ r.ordinal.val = l.ordinal row i := by
  let base : Word w := cursorAt (Fin.ofNat _ l.records) 7 i
  let ord : Word w := cursorAt (Fin.ofNat _ l.ordinals) 1 i
  have hf : 7*i+l.records+3 < 2^w := al.address (l.contains_record hi (by decide : 3 < 7))
  have hb : base.val = 7*i+l.records := by
    have hfit : l.records + i*7 < 2^w := by omega
    calc
      base.val = l.records+i*7 := cursorVal l.records 7 i hfit
      _ = 7*i+l.records := by omega
  have ho : ord.val = l.ordinals+i := by
    have hfit : l.ordinals + i < 2^w := al.address (l.contains_offset (a := .ordinals) hi)
    calc
      ord.val = l.ordinals+i*1 := cursorVal l.ordinals 1 i (by simpa only [Nat.mul_one] using hfit)
      _ = l.ordinals+i := by rw [Nat.mul_one]
  have addr (k : ℕ) (hk : k ≤ 3) : (base + Fin.ofNat _ k).val = 7*i+l.records+k :=
    (addFieldVal base k (by omega)).trans (congrArg (· + k) hb)
  have record (k : ℕ) (hk : k ≤ 3) : readings m (7*i+l.records+k) = before (7*i+l.records+k) := by
    have h := l.contains_record hi (by omega : k < 7)
    exact image.outside _ (al.separate .records .widths _ (by decide) h)
      (al.separate .records .ordinals _ (by decide) h) (al.separate .records .offsets _ (by decide) h)
      (al.separate .records .used _ (by decide) h)
  change readings m base.val = _ ∧ readings m (base+Fin.ofNat _ 1).val = _ ∧ readings m (base+Fin.ofNat _ 2).val = _ ∧
    readings m (base+Fin.ofNat _ 3).val = _ ∧ readings m ord.val = _
  rw [addr 1 (by decide), addr 2 (by decide), addr 3 (by decide), ho,
    record 1 (by decide), record 2 (by decide), record 3 (by decide), image.ordinals i hi, hb]
  have keep := record 0 (by decide)
  simp only [Nat.add_zero] at keep
  exact ⟨keep.trans (initial i hi).1,(initial i hi).2.1,(initial i hi).2.2.1,(initial i hi).2.2.2,rfl⟩

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeLabelDirectoryProgram
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.LabelIndex

open RoutingISA VPVNP.BurstRAM

/-- Clearing and construction take linear time in the cells, descriptors and mean bins. -/
theorem initTicks_le (l : Layout) :
    initTicks l ≤ 63*(l.cells+l.cableCount+l.deliveryCount+l.labels^2+1) := by
  have leq : l.labels ≤ l.labels^2 := Nat.le_self_pow (by decide) _
  unfold initTicks
  omega

end Cube.LabelIndex

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeLabelDirectoryTicks
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.LabelIndex

open RoutingISA.LabelTrial Finset
open scoped BigOperators

/-- Adding a live oriented cable increases the degree only at its two endpoints. -/
theorem Cable.prepend_length (e : Cable) (c : ℕ) (xs : List Incident) :
    (e.prepend c xs).length ≤ xs.length + (if c=e.src then 1 else 0) + (if c=e.dst then 1 else 0) := by
  unfold Cable.prepend
  split_ifs <;> (try simp only [List.length_cons]) <;> omega

/-- The total number of linked visits across the cells is at most twice the number
of physical cable descriptors, even with parallel cables and absorbed rows. -/
theorem incidence_count_le (rows : ℕ → Cable) (cells n : ℕ) :
    (∑ c ∈ range cells, (incidents rows c n).length) ≤ 2*n := by
  induction n with
  | zero => simp [incidents]
  | succ i ih =>
    have h := sum_le_sum (s := range cells) (fun c _ => (rows i).prepend_length c (incidents rows c i))
    change (∑ c ∈ range cells, ((rows i).prepend c (incidents rows c i)).length) ≤ _
    apply h.trans
    rw [sum_add_distrib,sum_add_distrib]
    simp only [sum_ite_eq',Finset.mem_range]
    split_ifs <;> omega

/-- The complete machine is linear in the actual cell and descriptor counts and
uses a cubic factor in the number of labels. -/
theorem directoryTicks_le (l : Layout) (m : ℕ → ℕ) (z : ℕ) (hz : l.labels = z+1) :
    directoryTicks l z m ≤ 600*(1+l.cells+l.cableCount+l.deliveryCount)*(l.labels+1)^3 := by
  let n := 1+l.cells+l.cableCount+l.deliveryCount
  let k := (l.labels+1)^3
  have pos : 0 < n := by dsimp [n]; omega
  have one : 0 < k := by dsimp [k]; positivity
  have sq : l.labels^2 ≤ k := by
    dsimp [k]
    nlinarith only [Nat.zero_le (l.labels^3), Nat.zero_le (l.labels^2), Nat.zero_le l.labels]
  have count : (∑ c ∈ range l.cells, (directoryRows l m c).length) ≤ 2*l.cableCount :=
    incidence_count_le _ _ _
  have scan := assignmentTicks_le (setupSlots := RoutingISA.LabelTrial.setup.slots) (by decide) z l.cells
    (fun c => (directoryRows l m c).length)
  rw [← hz] at scan
  have nn := Nat.le_mul_of_pos_right n one
  have kk := Nat.le_mul_of_pos_left k pos
  have init := initTicks_le l
  have a : initTicks l ≤ 126*(n*k) := by have hn : n = 1+l.cells+l.cableCount+l.deliveryCount := rfl; omega
  have c : 1+l.cells+(∑ i ∈ range l.cells, (directoryRows l m i).length) ≤ 2*n := by dsimp [n]; omega
  have b := (Nat.mul_le_mul_right k (Nat.mul_le_mul_left 200 c))
  change directoryTicks l z m ≤ 600*n*k
  unfold directoryTicks
  calc
    _ ≤ 126*(n*k)+(200*(2*n))*k := Nat.add_le_add a (scan.trans b)
    _ = 526*(n*k) := by ring
    _ ≤ 600*n*k := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by decide)

end Cube.LabelIndex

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

/-- The compiled physical route validators use O(X₀+R³+#rows) ticks per team,
with the actual double rounding and numerical ISA constants. -/
theorem routingCheckTicks_le (f : BroadcastFrame) (l : TableLayout) (row : ℕ → TableRow)
    {w base : ℕ} (fit : f.Fits w base) (same : f.teams = l.teams)
    (ξ : ℝ) (n : ℕ) (link : f.link = TeamScales.link ξ f.teams n)
    (budget : ∀ u, ∑ j, Routing.demand (l.widthMatrix row) u j ≤ TeamScales.exterior ξ f.processors n/64) :
    routingCheckTicks f l row ≤ 768*(TeamScales.exterior ξ f.processors n+(l.teams+1)^3+l.count+1) := by
  let X := TeamScales.exterior ξ f.processors n
  have b := f.readTicks_le_exterior fit ξ n link
  have p := f.linkCheckTicks_le_exterior ξ n
    (headerSetup.slots+(readFrame 19 62 63 18).slots+1) paddingStartBlock.slots link
  change f.readTicks ≤ 90*(X+f.teams+1) at b
  change f.linkCheckTicks _ _ ≤ 120*(X+f.teams+1) at p
  let v : Fin l.teams := ⟨f.team,fit.own.trans_eq same⟩
  have r := relayCheckCost_le l row (fit.three.trans_eq same) v X budget
  change relayCheckCost l.teams (fun u j ↦ l.partnerLength row u f.team j) ≤
    37+6+l.teams*4+l.teams^2*(29+4)+(X+l.teams^2)*(157+1) at r
  have sq : l.teams^2 ≤ (l.teams+1)^3 := by nlinarith only [Nat.zero_le (l.teams^3)]
  have team : l.teams ≤ (l.teams+1)^3 := by nlinarith only [Nat.zero_le (l.teams^3),Nat.zero_le (l.teams^2)]
  rw [same] at b p
  unfold routingCheckTicks
  change _ ≤ 768*(X+(l.teams+1)^3+l.count+1)
  omega

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeSharedRowsEmission
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.SharedRows

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- An absolute square-alphabet budget for this public preparation, including empty and singleton alphabets. -/
theorem budget_le (groups : ℕ) :
    budget groups ≤ (setup.slots+loadFields.slots+storeFields.slots+commit.slots+9)*(groups+1)^2 := by
  dsimp [budget]
  nlinarith [Nat.zero_le (setup.slots*groups),Nat.zero_le (setup.slots*groups^2),
    Nat.zero_le (commit.slots*groups),Nat.zero_le (commit.slots*groups^2),
    Nat.zero_le (loadFields.slots*groups),Nat.zero_le (storeFields.slots*groups)]

end Cube.SharedRows

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISATransmissionTicks
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM Finset

variable {w : ℕ}

/-- The payload work of any active mode costs at most 107 native ticks per
bit, including its cursor and loop guard. -/
theorem Range.teamCost_le_roleBits (r : Range w) (self : Word w) :
    r.teamCost self ≤ 107*(if self = r.teamA ∨ self = r.teamB then r.width.val else 0) := by
  by_cases h : self = r.teamA ∨ self = r.teamB
  · rw [ite_eq_left h]
    unfold Range.teamCost
    cases r.selected self with
    | none => simp
    | some role =>
      cases role with
      | none => simp [payloadCost]
      | some mode =>
        change r.width.val*(mode.bitCode.slots+2) ≤ 107*r.width.val
        rw [Nat.mul_comm 107]
        exact Nat.mul_le_mul_left _ (by cases mode <;> decide)
  · obtain ⟨ha,hb⟩ := not_or.mp h
    simp [Range.teamCost,Range.selected,decision,Decision.role,Range.bank,ha,hb,payloadCost]
    split <;> (try split) <;> rfl

end RoutingISA.Transmission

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

-- OAI.Computability.BorderVNP.CubeGroupWeightClock
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open Filter

/-- Exact native instruction accounting for the three consecutive stages. -/
theorem checkedTicks_eq (l : Layout) (teams : TeamNative.Layout) (hg : teams.groups = l.groups) :
    checkedTicks l teams = 124+13*l.groups+21*(l.groups*l.groups)+13*l.cells+
      13*(teams.r+1)+12*(l.groups*(teams.r+1)) := by
  change 66+(l.groups*4+2+(l.groups*l.groups*21+2+(l.cells*13+2)))+
    (22+(4*(teams.r+1)+2+(teams.groups*(12*(teams.r+1)+9)+2)))+
    (25+(teams.r+1)*9+1) = _
  rw [hg]
  ring

end Cube.GroupWeights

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

-- OAI.Computability.BorderVNP.CellPrivateBudget
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open Filter TeamScales RoutingISA

private theorem logWidth_pos {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) : 1 ≤ logWidth r n := by
  have h : 2 ≤ 2*(n:ℝ)*r := by
    have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast hr
    nlinarith
  have : (1:ℝ) ≤ Real.logb 2 (2*(n:ℝ)*r) := by
    rw [← Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2)]
    exact (Real.logb_le_logb (by norm_num) (by norm_num) (by linarith)).mpr h
  have hceil : (1:ℝ) ≤ logWidth r n := this.trans (Nat.le_ceil _)
  exact_mod_cast hceil

end CellSparse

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

-- OAI.Computability.BorderVNP.CubeScatterPaddingBanks
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding.Banks

open Physical Physical.Owned Physical.VertexIndex HostAddress Scatter RoutingISA
open VPVNP.BurstRAM VPVNP.MotifBase DiagonalResidueRAM Tally
open RoutingISA.OwnedVertex (bankAt)

variable {n d blocks b h K s w : ℕ}

variable (A : Data n d blocks b h K s)

private theorem singleAddr_range (q : SingleSlot n d blocks (h*b)) :
    A.singleBase ≤ A.singleAddr q ∧ A.singleAddr q < A.singleBase+d^(n+1)*d^(n+1)*(blocks*(h*b)) := by
  let k := code q.1.val.1*d^(n+1)+code q.1.val.2
  have lt : k < d^(n+1)*d^(n+1) := by
    have he := (finProdFinEquiv (finFunctionFinEquiv q.1.val.1,finFunctionFinEquiv q.1.val.2)).isLt
    change code q.1.val.2 + d^(n+1)*code q.1.val.1 < _ at he
    simpa only [k,Nat.mul_comm,Nat.add_comm] using he
  have lim := Nat.mul_le_mul_right (blocks*(h*b)) lt
  rw [Nat.succ_mul] at lim
  have hj := q.2.isLt
  change A.singleBase ≤ A.singleBase+k*(blocks*(h*b))+q.2.val ∧ _
  change _ ∧ A.singleBase+k*(blocks*(h*b))+q.2.val < _
  omega

end Cube.Padding.Banks

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeScatterPaddingBanksSide
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding.Banks

open Physical Physical.Owned Scatter RoutingISA RoutingISA.OwnedStages
open VPVNP.BurstRAM Tally

variable {n d blocks b h K s w : ℕ} (A : Data n d blocks b h K s)

private theorem packet_end_le (p : Packet n d blocks) : A.packetAddr p + bankWidth n b h K s ≤
    A.packetBase+(d*d)^(n+1)*2*blocks*bankWidth n b h K s := by
  let pair := p.1.1 A.axis
  let t := (packetRowEquiv A.axis pair).symm ⟨p,rfl⟩
  have he : (packetRowEquiv A.axis pair t).val = p := congrArg Subtype.val (Equiv.apply_symm_apply ..)
  have idx := trialPacketIndex_lt A.axis pair t.val
  rw [trialPacketIndex_eq A.axis pair t,he] at idx
  have cap := Nat.mul_le_mul_right (bankWidth n b h K s) idx
  rw [Nat.succ_mul] at cap
  change A.packetBase+packetIndex p*bankWidth n b h K s+bankWidth n b h K s ≤ _
  omega

end Cube.Padding.Banks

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

-- OAI.Computability.BorderVNP.CubeISALocalRowGeometrySpace
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open BorderVNP.Cube BorderVNP.Cube.Physical.Owned BorderVNP.Cube.Tally CubeHeaderInstall

private theorem payload_room (n b h K s : ℕ) : h*b ≤ bankWidth n b h K s ∧ h*s ≤ bankWidth n b h K s := by
  have ep : 0 < Fintype.card (Ends n) := Fintype.card_pos
  have eg : 0 < Fintype.card (Edge (n+1)) := Fintype.card_pos
  have eb := Nat.mul_le_mul_right (h*b) ep
  have es := Nat.mul_le_mul_right (h*s) eg
  change 1*(h*b) ≤ _ at eb
  change 1*(h*s) ≤ _ at es
  rw [one_mul] at eb es
  unfold bankWidth supplyBase
  omega

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalExternalSewVolume
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Finset
open scoped Classical

variable {D : ℕ} {P Free Cable : Type} [Fintype Cable] {width : Cable → ℕ}
variable {N : Network D P (fun _ => 1)} (B : Bundle N Free Cable width)

/-- Exact public or expanded cost at the selected sites after sewing. -/
theorem Bundle.localRecords_layout [Fintype Free] (expanded : Bool) (prior payload : N.Site → ℕ)
    (test : N.Site → Prop) :
    localRecords B.layout expanded prior payload test =
      boxCableRecords N expanded prior payload test +
        testedWidth (fun _ : Free => recordCost expanded 1) (fun f => test (N.attach (B.ports (.inl f)))) +
        B.endRecords expanded test := by
  let w := fun c => recordCost expanded (width c)
  have endSum : ∀ s : Bool, testedWidth (fun e => recordCost expanded (B.layout.width e))
      (fun e => test ((if s then B.layout.dst else B.layout.src) e)) =
      testedWidth (fun e => recordCost expanded (N.width e)) (fun e => test ((if s then N.dst else N.src) e)) +
      testedWidth w (fun c => test (B.endpoint c s)) := by
    intro s
    cases s <;> unfold testedWidth <;>
      change (∑ e : N.Edge ⊕ Cable, _) = _ <;>
      rw [Fintype.sum_sum_type] <;> rfl
  have hw : B.endRecords expanded test =
      testedWidth w (fun c => test (B.endpoint c true)) + testedWidth w (fun c => test (B.endpoint c false)) := by
    unfold Bundle.endRecords testedWidth
    rw [Fintype.sum_prod_type,Fintype.sum_bool]
  unfold localRecords boxCableRecords
  have hs := endSum false
  have hd := endSum true
  simp only [Bool.false_eq_true,ite_false,ite_true] at hs hd
  rw [hs,hd,hw]
  change testedWidth _ test + (_ + _) + (_ + _) + testedWidth (fun _ : Free => recordCost expanded 1) _ =
    testedWidth _ test + _ + _ + testedWidth (fun _ : Free => recordCost expanded 1) _ + (_ + _)
  ac_rfl

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalExternalSewPhysicalVolume
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Finset
open scoped Classical

variable {R r : ℕ} (literal stride link g : ℕ)

/-- Positive intervals add at most four public exterior descriptors per site and copy. -/
theorem physical_ends_per_block (fits : R*link ≤ stride) (hg : 0 < g) (small : g ≤ link)
    (u : Fin (R+1)) (s : ℕ) :
    (univ.filter fun x : Bool × Pieces (fieldStart (r := r) literal stride link) g link =>
      fieldBlock literal stride link g x.2 x.1 = (u,s)).card ≤ 4 := by
  exact ends_per_block (ends := physicalEnds R r) (literal := literal) (stride := stride) (link := link) (g := g)
    fits hg small u s

/-- The sum of the widths of all exterior ends at one site fits its real block. -/
theorem physical_width_per_block (fits : R*link ≤ stride) (hg : 0 < g) (u : Fin (R+1)) (s : ℕ) :
    (∑ x : {x : Bool × Pieces (fieldStart (r := r) literal stride link) g link //
      fieldBlock literal stride link g x.2 x.1 = (u,s)}, pieceWidth _ _ x.val.2) ≤ g := by
  exact width_per_block (ends := physicalEnds R r) (literal := literal) (stride := stride) (link := link) (g := g)
    fits hg u s

variable {D : ℕ} {P Free : Type} {N : Network D P (fun _ => 1)}
variable (B : Bundle N Free (Pieces (fieldStart (R := R) (r := r) literal stride link) g link)
    (pieceWidth _ _))

end Diagonal.ExternalSew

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

-- OAI.Computability.BorderVNP.CubeLabelProducerClock
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.LabelIndex

open Crossing Shortening Shortening.PublicCapacity Packing TeamScales Filter

/-- The maximal fixed-slot multiplicity per original tile obeys the sparse
power bound, for both shortening templates and exterior team copies. -/
theorem multiplicity_le {α τ : ℝ} {G K n : ℕ} (hn : 1 ≤ n) (hτ : 0 ≤ τ)
    (hα : α ≤ 1/1000) (hG : 1 ≤ G) (hK : 1 ≤ K)
    (growth : τ*Real.logb 2 G ≤ α/10) (fan : τ*Real.logb 2 K ≤ α) :
    ((max (G^epochs τ n) (teams α τ K n) : ℕ) : ℝ) ≤ (n:ℝ)^(1/100 : ℝ) := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have g := epoch_growth_le (show 1 ≤ (G:ℝ) by exact_mod_cast hG) hn hτ growth
  have k := teams_le hK hn hτ fan
  rw [Nat.cast_max]
  apply max_le
  · exact_mod_cast g.trans (Real.rpow_le_rpow_of_exponent_le hn' (show α/10 ≤ 1/100 by linarith))
  · exact k.trans (Real.rpow_le_rpow_of_exponent_le hn' (show 2*α ≤ 1/100 by linarith))

end Cube.LabelIndex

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

end RoutingISA.FragmentArena

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISALocalRowArena
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open BorderVNP.Cube BorderVNP.Cube.Physical.Owned BorderVNP.Cube.Tally CubeHeaderInstall

/-- The power-table extent follows the entire local checker and lies within
the actual post-geometry cube allocation. -/
theorem arenaExtents (a : CubeArena.Layout) :
    a.header.packetBase ≤ a.packetEnd ∧ a.singleBank ≤ a.powerBase ∧
    a.powerBase+(a.n+1) ≤ a.stop := by
  refine ⟨by simp [CubeArena.Layout.packetEnd,bankStop],?_,?_⟩
  · dsimp [CubeArena.Layout.powerBase,CubeArena.Layout.ordinalBase,CubeArena.Layout.widthBase,
      CubeArena.Layout.dataMean,CubeArena.Layout.cableMean,CubeArena.Layout.demands,
      CubeArena.Layout.nodes,CubeArena.Layout.heads,CubeArena.Layout.publicBase,CubeArena.Layout.vertexBase]
    omega
  · dsimp [CubeArena.Layout.stop,CubeArena.Layout.cellBank,CubeArena.Layout.pairBase,
      TableLayout.reserveEnd,CubeArena.Layout.records,CubeArena.Layout.hostDirectory,
      CubeArena.Layout.pairDirectory,CubeArena.Layout.ownerBase,CubeArena.Layout.teamTotals,
      CubeArena.Layout.groupWeights]
    omega

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISALocalRowDecoderRoom
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open BorderVNP.Cube BorderVNP.Cube.Physical CubeHeaderInstall TeamContraction.JointHeader

/-- The singleton bank bounds the physical block width and the public mean
array reserves one entry per product label. Thus both scalar operands of the
power/header boot fit whenever the actual arena fits. -/
theorem bootScalars_of_arena (a : CubeArena.Layout) (w : ℕ)
    (alphabet : 0 < a.header.d) (blocks : 0 < a.header.blocks) (high : a.stop < 2^w) :
    a.h*a.b < 2^w ∧ a.header.d^(a.n+1) < 2^w := by
  have labels : 0 < a.alphabet := pow_pos alphabet _
  have payload := (Nat.le_mul_of_pos_left (a.h*a.b) blocks).trans
    (Nat.le_mul_of_pos_left _ (pow_pos labels 2))
  have ⟨_,_,vertex,publicLe,views,cells⟩ := a.separated
  have single : a.alphabet^2*(a.header.blocks*(a.h*a.b)) ≤ a.vertexBase :=
    Nat.le_add_left _ _
  have counts := (arenaExtents a).2.2
  have table : a.alphabet ≤ a.powerBase := by
    unfold CubeArena.Layout.powerBase CubeArena.Layout.ordinalBase CubeArena.Layout.widthBase
    omega
  change _ ∧ a.alphabet < 2^w
  omega

end RoutingISA.LocalRow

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

-- OAI.Computability.BorderVNP.DiagonalExternalGridHosts
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.GridHosts

open Cover Crossing Packing Packing.DeckGrid TeamContraction ParseBatch.Prewire

variable {R r t pins link inner n : ℕ} {Edge : Type}
    (G : Wiring R r t pins link inner n Edge)

/-- The processor ordinals fit into the actual rounded number of tile words. -/
theorem gridRoom {V : ℕ} (hV : 0 < V) :
    r * publicWidth G ≤ V * blockWidth (r*n) V :=
  (publicRoom G).trans ((ceilDiv_le_iff_le_mul hV).mp le_rfl)

variable {D : ℕ} (q depth : ℕ)
    (order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2)))
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

end Diagonal.ExternalSew.GridHosts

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

-- OAI.Computability.BorderVNP.DiagonalExternalSewCellBudget
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Finset
open scoped BigOperators Classical

variable {D R r w link g V : ℕ} {P : Type} {N : Network D P (fun _ => 1)}
    {physical : PublicPort R r w link ≃ P} (h : BlockHosts N physical g)
    (hg : 0 < g) (small : g ≤ link) (room : r*(2*w+R*link) ≤ V*g)

private theorem originKey_iff (c : Bool × Cables R r w link g) (a : FreeBlock R V) :
    originKey hg room c = a ↔ fieldBlock w (2*w+R*link) link g c.2 c.1 = (a.1,a.2.val) := by
  constructor
  · rintro rfl
    rfl
  · intro he
    have ht : (fieldBlock w (2*w+R*link) link g c.2 c.1).1 = a.1 := congrArg Prod.fst he
    have hs : (fieldBlock w (2*w+R*link) link g c.2 c.1).2 = a.2.val := congrArg Prod.snd he
    exact Prod.ext ht (Fin.ext hs)

include small in
private theorem perBlock (a : FreeBlock R V) (expanded : Bool) :
    (∑ c : {x : Bool × Cables R r w link g // originKey hg room x = a},
      recordCost expanded (cableWidth c.val.2)) ≤ 4 + if expanded then g else 0 := by
  let pred := fun c : Bool × Cables R r w link g =>
    fieldBlock w (2*w+R*link) link g c.2 c.1 = (a.1,a.2.val)
  let eqv := Equiv.subtypeEquivRight (fun c => originKey_iff hg room c a)
  have reorder :
      (∑ c : {x : Bool × Cables R r w link g // originKey hg room x = a},
        recordCost expanded (cableWidth c.val.2)) =
      ∑ c : {x // pred x}, recordCost expanded (cableWidth c.val.2) :=
    Fintype.sum_equiv eqv _ _ (fun _ => rfl)
  have hc : Fintype.card {x // pred x} ≤ 4 := by
    simpa only [Fintype.card_subtype] using
      physical_ends_per_block (r := r) w (2*w+R*link) link g (by omega) hg small a.1 a.2.val
  have hw := physical_width_per_block (r := r) w (2*w+R*link) link g (by omega) hg a.1 a.2.val
  rw [reorder]
  cases expanded
  · change (∑ _ : {x // pred x}, (1 : ℕ)) ≤ 4+0
    simpa using hc
  · change (∑ c : {x // pred x}, (1+cableWidth c.val.2)) ≤ 4+g
    rw [sum_add_distrib,sum_const,card_univ,nsmul_one,Nat.cast_id]
    exact Nat.add_le_add hc hw

include hg small room in
/-- At an arbitrary set of final host vertices, charge the exterior
incidences to the original team and block of each end. -/
theorem BlockHosts.endRecords_cell (expanded : Bool) (test : N.Site → Prop) :
    h.bundle.endRecords expanded test ≤
      testedWidth (fun _ : FreeBlock R V => 4 + if expanded then g else 0)
        (fun a => test (h.groupOwner a)) := by
  let A := Bool × Cables R r w link g
  let key := originKey (R := R) (r := r) (w := w) (link := link) hg room
  let val := fun c : A => if test (h.bundle.endpoint c.2 c.1) then recordCost expanded (cableWidth c.2) else 0
  have atKey (c : A) : h.bundle.endpoint c.2 c.1 = h.groupOwner (key c) := rfl
  change (∑ c : A, val c) ≤ ∑ a : FreeBlock R V, if test (h.groupOwner a) then _ else 0
  rw [← Fintype.sum_fiberwise key val]
  apply Finset.sum_le_sum
  intro a _
  have same (x : {x : A // key x = a}) : h.bundle.endpoint x.val.2 x.val.1 = h.groupOwner a :=
    (atKey x.val).trans (congrArg h.groupOwner x.property)
  by_cases ha : test (h.groupOwner a)
  · simp only [val,same,ite_eq_left ha]
    exact perBlock hg small room a expanded
  · simp only [val,same,ite_eq_right ha,sum_const_zero,le_refl]

include hg small room in
/-- The true compact network costs the unchanged boxes and internal cables,
plus at most five public records and two blocks of bits for each retained
team and original site in the cell. -/
theorem BlockHosts.grouped_cell (expanded : Bool) (prior payload : N.Site → ℕ) (test : N.Site → Prop) :
    localRecords (h.bundle.freeGroups h.groupOwner : Network D (FreeBlock R V) (fun _ => g))
        expanded prior payload test ≤
      boxCableRecords N expanded prior payload test +
        testedWidth (fun _ : FreeBlock R V => 5 + if expanded then 2*g else 0)
          (fun a => test (h.groupOwner a)) := by
  have before := h.bundle.localRecords_layout expanded prior payload test
  let free := testedWidth (fun _ : FreePort R r w => recordCost expanded 1)
    (fun f => test (N.attach (h.bundle.ports (.inl f))))
  change boxCableRecords h.bundle.layout expanded prior payload test + free =
    boxCableRecords N expanded prior payload test + free + h.bundle.endRecords expanded test at before
  have boxes : boxCableRecords h.bundle.layout expanded prior payload test =
      boxCableRecords N expanded prior payload test + h.bundle.endRecords expanded test := by omega
  change boxCableRecords h.bundle.layout expanded prior payload test +
    testedWidth (fun _ : FreeBlock R V => recordCost expanded g) (fun a => test (h.groupOwner a)) ≤ _
  rw [boxes, Nat.add_assoc]
  apply Nat.add_le_add_left
  refine (Nat.add_le_add_right (h.endRecords_cell hg small room expanded test) _).trans ?_
  unfold testedWidth
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a _
  by_cases ha : test (h.groupOwner a) <;> cases expanded <;> simp [ha,recordCost]
  omega

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedGridWidthBudget
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridPlacement

open CoverScale TeamScales
open scoped Classical

private theorem block_product_le (n V : ℕ) :
    V * blockWidth n V ≤ n + V := by
  unfold blockWidth
  rw [Nat.ceilDiv_eq_add_pred_div]
  exact (Nat.mul_div_le _ _).trans (by omega)

/-- The depth of a stable product deck with at most the physical slot
budget is bounded by the actual machine address width. -/
theorem depth_le_logWidth (I : Type) [Fintype I] [Nonempty I] {d r n : ℕ}
    (hv : sites I (d+1) ≤ r*n) : d ≤ logWidth r n := by
  have hpow : 2^d ≤ sites I (d+1) := by
    rw [sites_stable]
    have hv1 : 0 < sites I 1 := Fintype.card_pos
    exact (Nat.pow_le_pow_left (one_lt_factor I) _).trans (Nat.le_mul_of_pos_right _ hv1)
  rw [Shortening.PublicCapacity.public_logWidth]
  exact (Nat.le_log_of_pow_le (by decide) hpow).trans ((Nat.log_le_clog 2 _).trans
    (Nat.clog_mono_right _ (hv.trans (by nlinarith))))

/-- Every site and uniform Cayley channel, with the rounded block widths and
the actual integral congestion bound used by the public routing. The bound
is independent of the private routing choices and of the team size. -/
theorem grid_width_budget_with_factor (I : Type) [Fintype I] [Nonempty I] {q d r n s : ℕ} {τ C : ℝ} (hC : 1 ≤ C)
    (hn : 1 ≤ n) (hr : 1 ≤ r) (hτ : 0 ≤ τ)
    (hsite : (sites I (d+1) : ℝ) ≤ r * (n : ℝ) ^ (9/10 : ℝ)) (hs : (s : ℝ) ≤ C * volume τ r n) :
    let V := sites I (d+1)
    let H := cableWidth (I → Cover.Deck (d+2)) (endpointBudget (r*n) s V) (q*(1+3*d^3))
    (V : ℝ) * H ≤ (96 * (4*q+1) + 1 : ℝ) * (C * volume τ r n) * (logWidth r n : ℝ)^3 := by
  let V := sites I (d+1)
  let L := logWidth r n
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hL : 1 ≤ L := by
    rw [show L = Nat.clog 2 (2*n*r) from Shortening.PublicCapacity.public_logWidth ..]
    have h := Nat.clog_mono_right 2 (show 2 ≤ 2*n*r by nlinarith)
    exact (show 1 = Nat.clog 2 2 by decide).le.trans h
  have hV : V ≤ r*n := by
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_mul]
    apply hsite.trans
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    simpa using (Real.rpow_le_rpow_of_exponent_le hn' (by norm_num : (9/10:ℝ) ≤ 1))
  have hslots : ((r*n : ℕ) : ℝ) ≤ volume τ r n := by
    rw [Nat.cast_mul]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    simpa using (Real.rpow_le_rpow_of_exponent_le hn' (by linarith : 1 ≤ 1+τ/20))
  have hbudget : volume τ r n ≤ C * volume τ r n :=
    le_mul_of_one_le_left ((Nat.cast_nonneg (r*n)).trans hslots) hC
  have hd : d ≤ L := depth_le_logWidth I hV
  have hc : Nat.clog 2 V ≤ L := by
    rw [show L = Nat.clog 2 (2*n*r) from Shortening.PublicCapacity.public_logWidth ..]
    exact Nat.clog_mono_right 2 (hV.trans (by nlinarith))
  have hh : q*(1+3*d^3)+1 ≤ (4*q+1)*L^3 := by
    have hp := Nat.pow_le_pow_left hd 3
    have hp' : 1 ≤ L^3 := Nat.one_le_pow _ _ hL
    nlinarith [Nat.mul_le_mul_left q hp,Nat.mul_le_mul_left q hp']
  have endp : V * endpointBudget (r*n) s V ≤ 3*(r*n+s+2*V) := by
    unfold endpointBudget
    have h1 := block_product_le (r*n) V
    have h2 := block_product_le s V
    nlinarith
  have hlog : L ≤ L^3 := by nlinarith [Nat.one_le_pow 2 L hL,Nat.mul_le_mul_left L (Nat.one_le_pow 2 L hL)]
  have hcount : Fintype.card (I → Cover.Deck (d+2)) = V := by
    unfold V sites
    simp only [← Nat.card_eq_fintype_card]
  let H := cableWidth (I → Cover.Deck (d+2)) (endpointBudget (r*n) s V) (q*(1+3*d^3))
  have hraw : V*H ≤ (24*(r*n+s+2*V)*(4*q+1)+V)*L^3 := by
    unfold H cableWidth
    rw [hcount]
    calc
      _ = 8*(V*endpointBudget (r*n) s V)*(q*(1+3*d^3)+1) + V*Nat.clog 2 V := by ring
      _ ≤ 8*(3*(r*n+s+2*V))*((4*q+1)*L^3) + V*L^3 := by
        gcongr; exact hc.trans hlog
      _ = _ := by ring
  have hv' : (V : ℝ) ≤ volume τ r n := (Nat.cast_le.mpr hV).trans hslots
  have hraw' : (V : ℝ)*H ≤ (24*((r*n : ℕ)+s+2*(V : ℝ))*(4*q+1)+V)*(L : ℝ)^3 := by
    exact_mod_cast hraw
  let B := C * volume τ r n
  have hvB : (V : ℝ) ≤ B := hv'.trans hbudget
  apply hraw'.trans
  calc
    _ ≤ (24*(B+B+2*B)*(4*q+1)+B)*(L : ℝ)^3 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply add_le_add _ hvB
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact add_le_add (add_le_add (hslots.trans hbudget) hs) (mul_le_mul_of_nonneg_left hvB (by norm_num))
    _ = _ := by dsimp only [B]; ring

/-- The unit-volume specialization of the uniform grid bound. -/
theorem grid_width_budget (I : Type) [Fintype I] [Nonempty I] {q d r n s : ℕ} {τ : ℝ}
    (hn : 1 ≤ n) (hr : 1 ≤ r) (hτ : 0 ≤ τ)
    (hsite : (sites I (d+1) : ℝ) ≤ r * (n : ℝ) ^ (9/10 : ℝ)) (hs : (s : ℝ) ≤ volume τ r n) :
    let V := sites I (d+1)
    let H := cableWidth (I → Cover.Deck (d+2)) (endpointBudget (r*n) s V) (q*(1+3*d^3))
    (V : ℝ) * H ≤ (96 * (4*q+1) + 1 : ℝ) * volume τ r n * (logWidth r n : ℝ)^3 := by
  simpa only [one_mul] using
    (grid_width_budget_with_factor I (q := q) (s := s) (C := 1) le_rfl hn hr hτ hsite (by simpa only [one_mul] using hs))

end Packing.GridPlacement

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

private theorem site_count (q depth : ℕ) : sites (Fin q) (depth+1) = GridHosts.tileCount q depth := by
  unfold sites GridHosts.tileCount
  simp only [← Nat.card_eq_fintype_card]

set_option maxHeartbeats 1500000 in
/-- The actual fixed channel width on the chosen initial cover. The level and
both rounding operations are preserved. The constant is uniform in n and r. -/
theorem seedChannelWidth_le {q n r depth : ℕ} [NeZero q] {τ : ℝ}
    (hn : 1 ≤ n) (hr : 1 ≤ r) (ht : 0 ≤ τ)
    (small : (GridHosts.tileCount q depth : ℝ) ≤ r*(n : ℝ)^(9/10:ℝ))
    (large : (r : ℝ)*(n : ℝ)^(9/10:ℝ)/factor (Fin q) < GridHosts.tileCount q depth)
    (volumeBound : (batchVolume n r : ℝ) ≤ volume τ r n) :
    (seedChannelWidth n r q depth : ℝ) ≤
      ((96*(4*q+1)+1 : ℝ)*factor (Fin q)) * (n:ℝ)^(1/10+τ/20) * (logWidth r n : ℝ)^3 := by
  let V := GridHosts.tileCount q depth
  let H := seedChannelWidth n r q depth
  let L := (logWidth r n : ℝ)
  let A := (96*(4*q+1)+1 : ℝ)
  let B := (factor (Fin q) : ℝ)
  have hV : (sites (Fin q) (depth+1) : ℝ) ≤ r*(n:ℝ)^(9/10:ℝ) := by rw [site_count]; exact small
  have hraw := grid_width_budget (Fin q) (q := q) (d := depth) hn hr ht hV volumeBound
  dsimp only at hraw
  rw [site_count] at hraw
  have hraw' : (V:ℝ)*H ≤ A*volume τ r n*L^3 := by
    simpa only [V,H,A,L,seedChannelWidth,GridPlacement.cableWidth,← Nat.card_eq_fintype_card] using hraw
  have hB : 0 < B := by
    change 0 < (factor (Fin q) : ℝ)
    exact_mod_cast (Nat.zero_lt_of_lt (one_lt_factor (Fin q)))
  have hv : (r:ℝ)*(n:ℝ)^(9/10:ℝ) ≤ V*B := (div_lt_iff₀ hB).mp large |>.le
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hr' : 0 < (r:ℝ) := by exact_mod_cast (show 0<r by omega)
  have hp : 0 < (r:ℝ)*(n:ℝ)^(9/10:ℝ) := mul_pos hr' (Real.rpow_pos_of_pos hn' _)
  apply (le_of_mul_le_mul_left _ hp)
  calc
    (r:ℝ)*(n:ℝ)^(9/10:ℝ)*H ≤ (V*B)*H := mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg _)
    _ = B*((V:ℝ)*H) := by ring
    _ ≤ B*(A*volume τ r n*L^3) := mul_le_mul_of_nonneg_left hraw' hB.le
    _ = (r:ℝ)*(n:ℝ)^(9/10:ℝ)*(A*B*(n:ℝ)^(1/10+τ/20)*L^3) := by
      rw [volume,show (1:ℝ)+τ/20 = 9/10+(1/10+τ/20) by ring,Real.rpow_add hn']; ring

end Packing.DeckGrid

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

-- OAI.Computability.BorderVNP.PackedHistoryRectangleRange
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Crossing Shortening.PublicCapacity Shortening.PublicPopulation Cover Packing TeamScales Filter
open scoped Classical

/-- The true maximal rectangle volume (including the final rounded boundary)
lies within the processor address range uniformly in r. -/
theorem eventually_rectangle_range {α τ : ℝ} {g : ℕ} (hα : α<1/1000) (hτ : 0≤τ)
    (hg : 1≤g) (hsmall : τ*Real.logb 2 g ≤ α/10) (A : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ (r initial : ℕ), (initial:ℝ) ≤ A*(r*(n:ℝ)^(9/10:ℝ)) →
      g^(epochs τ n)*initial ≤ r*n := by
  filter_upwards [eventually_ge_atTop 1,
    ((tendsto_rpow_atTop (by norm_num : 0<(1/20:ℝ))).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop A]
    with n hn hA
  intro r initial hi
  change A ≤ (n:ℝ)^(1/20:ℝ) at hA
  have hn' : 1≤(n:ℝ) := by exact_mod_cast hn
  have h := epoch_growth_le (by exact_mod_cast hg : 1≤(g:ℝ)) hn hτ hsmall
  have hpow := h.trans (Real.rpow_le_rpow_of_exponent_le hn' (show α/10≤1/20 by linarith))
  have hc : ((g:ℝ)^epochs τ n)*(initial:ℝ) ≤ (r:ℝ)*n := by
    calc
      _ ≤ (n:ℝ)^(1/20:ℝ)*(A*(r*(n:ℝ)^(9/10:ℝ))) := mul_le_mul hpow hi (by positivity) (by positivity)
      _ ≤ (n:ℝ)^(1/20:ℝ)*((n:ℝ)^(1/20:ℝ)*(r*(n:ℝ)^(9/10:ℝ))) := by gcongr
      _ = r*((n:ℝ)^(1/20:ℝ)*(n:ℝ)^(1/20:ℝ)*(n:ℝ)^(9/10:ℝ)) := by ring
      _ = _ := by
        rw [← Real.rpow_add (zero_lt_one.trans_le hn'),← Real.rpow_add (zero_lt_one.trans_le hn')]
        norm_num
  exact_mod_cast hc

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

-- OAI.Computability.BorderVNP.DiagonalExternalSewGroupedBudget
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.GridHosts

open Cover Crossing Shortening Packing Packing.DeckGrid TeamContraction
open scoped Classical BigOperators

variable {R r t pins link inner n D : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (q depth : ℕ) (order : Fin (tileCount q depth) ≃ (Fin q → Deck (depth+2)))
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (groups copies : ℕ) (count : groups*copies = R+1)
    (L : Network D (Fin groups × Fin (tileCount q depth)) (fun _ => copies*inputBlockWidth r n q depth))
    (ret : Retains (groupedBottom G q depth order position groups copies) L)

/-- The repeated teams in one bottom bundle use the original grouped
port of that bundle and tile at the true compressed vertex. -/
theorem groupOwner_eq (a : FreeBlock R (tileCount q depth)) :
    (blockHosts G q depth order position groups copies count L ret).groupOwner a =
      L.attach ((teamBlocks groups copies count a.1).1,a.2) := by
  rw [ret.attach]
  change ret.site ⟨_,baseHost (S := Fin q → Deck (depth+2)) order a.2.val⟩ = ret.site ⟨_,order a.2⟩
  rw [baseHost_val]

variable (h : BlockHosts (R := R) (r := r) (w := G.program.length+t) (link := link)
    (FineView.layout L (groupedLane G (tileCount q depth) Fintype.card_pos groups copies count))
    (Equiv.refl (PublicPort R r (G.program.length+t) link)) (inputBlockWidth r n q depth))
    (owner : ∀ a : FreeBlock R (tileCount q depth),
      h.groupOwner a = L.attach ((teamBlocks groups copies count a.1).1,a.2))

include owner in
private theorem sum_owners (k : ℕ) (test : L.Site → Prop) :
    testedWidth (fun _ : FreeBlock R (tileCount q depth) => k)
      (fun a => test (h.groupOwner a)) =
      testedWidth (fun _ : Fin groups × Fin (tileCount q depth) => copies*k) (fun a => test (L.attach a)) := by
  let Y := Fin groups × Fin (tileCount q depth)
  let pair := (teamBlocks groups copies count).trans (Equiv.prodComm _ _)
  let eqv : FreeBlock R (tileCount q depth) ≃ Fin copies × Y :=
    (pair.prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)
  let f := fun a : Y => if test (L.attach a) then k else 0
  unfold testedWidth
  calc
    _ = ∑ z : Fin copies × Y, f z.2 := by
      apply Fintype.sum_equiv eqv
      intro a
      change (if test (h.groupOwner a) then k else 0) = f (eqv a).2
      rw [owner a]
      rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      change (∑ _ : Fin copies, ∑ a : Y, f a) = _
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      by_cases hp : test (L.attach a) <;> simp [f,hp]

include owner in
/-- On a chosen final cell, charge all exterior cable ends and all literal
and pin groups against the true grouped input ports retained in that cell.
No counted address represents a different original team. -/
theorem grouped_records_of_owner (hg : 0 < inputBlockWidth r n q depth) (small : inputBlockWidth r n q depth ≤ link)
    (expanded : Bool) (prior payload : L.Site → ℕ) (test : L.Site → Prop) :
    localRecords (h.bundle.freeGroups h.groupOwner : Network D (FreeBlock R (tileCount q depth))
      (fun _ => inputBlockWidth r n q depth)) expanded prior payload test ≤
      (if expanded then 7 else 5*copies) * localRecords L expanded prior payload test := by
  let g := inputBlockWidth r n q depth
  let room := gridRoom G (V := tileCount q depth) Fintype.card_pos
  have hbound := h.grouped_cell hg small room expanded prior payload test
  refine hbound.trans ?_
  rw [sum_owners G q depth groups copies count L h owner]
  let factor := if expanded then 7 else 5*copies
  have hc : 0 < copies := by
    by_contra! hx
    have : copies = 0 := by omega
    simp [this] at count
  have hf : 1 ≤ factor := by
    cases expanded <;> simp [factor]
    omega
  have hbox : boxCableRecords L expanded prior payload test ≤ factor * boxCableRecords L expanded prior payload test :=
    Nat.le_mul_of_pos_left _ hf
  change boxCableRecords L expanded prior payload test + _ ≤ factor *
    (boxCableRecords L expanded prior payload test +
      testedWidth (fun _ : Fin groups × Fin (tileCount q depth) => recordCost expanded (copies*g))
        (fun a => test (L.attach a)))
  rw [Nat.mul_add factor (boxCableRecords L expanded prior payload test) _]
  apply Nat.add_le_add hbox
  unfold testedWidth
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  by_cases ha : test (L.attach a)
  · simp only [ite_eq_left ha]
    cases expanded
    · simp [factor,recordCost]
      omega
    · change copies * (5+2*g) ≤ 7*(1+copies*g)
      have hn : copies ≤ copies*g := Nat.le_mul_of_pos_right _ hg
      nlinarith
  · simp [ha]

/-- Specialization to the block hosts retained from the original repeated bottom grids. -/
theorem grouped_records (hg : 0 < inputBlockWidth r n q depth) (small : inputBlockWidth r n q depth ≤ link)
    (expanded : Bool) (prior payload : L.Site → ℕ) (test : L.Site → Prop) :
    let h := blockHosts G q depth order position groups copies count L ret
    localRecords (h.bundle.freeGroups h.groupOwner : Network D (FreeBlock R (tileCount q depth))
      (fun _ => inputBlockWidth r n q depth)) expanded prior payload test ≤
      (if expanded then 7 else 5*copies) * localRecords L expanded prior payload test :=
  grouped_records_of_owner G q depth groups copies count L _ (groupOwner_eq G q depth order position groups copies count L ret)
    hg small expanded prior payload test

end Diagonal.ExternalSew.GridHosts

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSeedTapeRate
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open Cover CoverScale TeamScales Filter Diagonal.ExternalSew

private theorem seedTape_le (n r q depth H bodyCap A L D : ℕ) (head : H ≤ A*L^D)
    (body : bodyCap ≤ A*(seedChannelWidth n r q depth+1)*L^D) :
    seedDescriptionWidth n r q depth H bodyCap ≤ 9*A*(seedChannelWidth n r q depth+1)*L^D := by
  let C := seedChannelWidth n r q depth
  have cap := (seed_capacity_le n r q depth).2
  change seedSiteCapacity n r q depth ≤ 2*C at cap
  change bodyCap ≤ A*(C+1)*L^D at body
  change H+bodyCap+H*(1+3*seedSiteCapacity n r q depth) ≤ 9*A*(C+1)*L^D
  nlinarith only [head,body,Nat.mul_le_mul_left H (Nat.mul_le_mul_left 3 cap),
    Nat.mul_le_mul_right (6*C) head,Nat.zero_le (A*L^D),Nat.zero_le (A*L^D*C)]

end Packing.DeckGrid

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSeedBoxRate
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open Cover CoverScale TeamScales Filter Diagonal.ExternalSew

/-- The actual padded route budget controls all relative indices in the one-copy body. -/
theorem seedBoxCapacity_le (n r q depth degree : ℕ) :
    seedBoxCapacity n r q depth degree ≤ (11+2*degree)*seedChannelWidth n r q depth := by
  have h := seed_capacity_le n r q depth
  unfold seedBoxCapacity
  nlinarith only [Nat.mul_le_mul_left 5 h.2,h.1]

private theorem box_bounds {n r q depth degree : ℕ} (hn : 8 ≤ n) (hr : 1 ≤ r)
    (cap : seedBoxCapacity n r q depth degree ≤ n) :
    BottomGridBank.bodyBudget (seedBoxCapacity n r q depth degree) ≤
      (4*(1+19*(11+2*degree)))*(seedChannelWidth n r q depth+1)*logWidth r n := by
  let C := seedChannelWidth n r q depth
  let K := seedBoxCapacity n r q depth degree
  let L := logWidth r n
  have bits := (Nat.size_le_size (max_le hn cap)).trans (CellMacro.Generator.size_le_logWidth n r hr)
  have length : 1 ≤ L := by
    rw [show L = Nat.clog 2 (2*n*r) from Shortening.PublicCapacity.public_logWidth ..]
    exact (show 1 = Nat.clog 2 2 by decide).le.trans (Nat.clog_mono_right 2 (by nlinarith))
  have hcap := seedBoxCapacity_le n r q depth degree
  change K ≤ (11+2*degree)*C at hcap
  have hbase : 1+19*K ≤ (1+19*(11+2*degree))*(C+1) := by nlinarith only [hcap]
  have hbits : 2*(max 8 K).size+2 ≤ 4*L := by change (max 8 K).size ≤ L at bits; omega
  exact (Nat.mul_le_mul hbase hbits).trans_eq (by ring)

end Packing.DeckGrid

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedEnrichedHistoryRecords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter

open Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Packing Adaptive PublicCapacity PhysicalEpochs
open scoped Classical BorderVNP.Epoch.Cube

attribute [local instance] portFintype

universe u

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
variable {start T : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {shape : ℕ → Shape} {W : ℕ → Type}
variable [∀ t, Fintype (W t)] {deep : S.floor+1+S.drop*T ≤ start}
variable {good : ∀ t, State S start P bits shape W t → Prop}

namespace Epoch

variable {t : ℕ} {ht : t<T} {V : ℕ → Type} [∀ j, Fintype (V j)] {w : ℕ → ℕ}
    (E : Epoch.{u} deep ht good V w) (c : Fin (fan S) → Admissible good t)

end Epoch

namespace Machine

variable {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)] {w : ℕ → ℕ → ℕ}
variable (M : Machine.{_,u} deep good V w)

variable (bottom : Admissible good 0) (base : RecordData bottom.val.pack.layout)

/-- Both record modes at all selected terminal sites obey the iterated
factor times the initial tile cap. -/
theorem historyFields_bound (ex : Bool) (B : ℕ) (hbase : SiteCap bottom.val.route base ex B)
    (t : ℕ) (q : (packHistory bottom M.epoch t).Index) :
    SiteCap ((packHistory bottom M.epoch t).term q).val.route (M.historyFields bottom base t q) ex (S.recordFactor^t*B) := by
  induction t with
  | zero =>
    change SiteCap bottom.val.route base ex (S.recordFactor^0*B)
    simpa only [pow_zero,one_mul] using hbase
  | succ t ih =>
    rw [pow_succ',Nat.mul_assoc]
    unfold historyFields
    exact (M.nodeRecords t _ _).bound ex (S.recordFactor^t*B) (fun i => ih (q.1 i)) q.2

end Machine
end PackedHistoryCircuit.Normalized.EnrichedOuter

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalExternalSewEnrichedLayout
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Cover Adaptive Packing Packing.DeckGrid
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter
open PublicCapacity CellEntries TeamContraction ParseBatch
open BorderVNP.Epoch.Round Packing.PhysicalEpochs
open scoped BigOperators Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u

variable {D m start T : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {W : ℕ → Type} [∀ t, Fintype (W t)]
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {w : ℕ → ℕ → ℕ}
    {R r t pins link inner n copies : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (axes gridDepth : ℕ) (order : Fin (GridHosts.tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2)))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {deep : S.floor+1+S.drop*T ≤ start} (count : (fan S)^T*copies = R+1)
    {good : ∀ j, EnrichedOuter.State S start (Fin (GridHosts.tileCount axes gridDepth))
      (fun _ => copies*GridHosts.inputBlockWidth r n axes gridDepth) shape W j → Prop}
    (M : EnrichedOuter.Machine.{0,u} deep good V w) (bottom : Admissible good 0)
    (installed : bottom.val.pack.layout = (wiredGrid G axes gridDepth order position).groupedRepeat
      (fun _ : Fin (GridHosts.tileCount axes gridDepth) => GridHosts.inputBlockWidth r n axes gridDepth)
      order copies)

/-- Record counts on the actual final hosts pay for all the new physical
exterior endpoints and grouped free words in either counting mode. -/
theorem enrichedSewn_records (hg : 0 < GridHosts.inputBlockWidth r n axes gridDepth)
    (small : GridHosts.inputBlockWidth r n axes gridDepth ≤ link)
    (q : (packHistory bottom M.epoch T).Index) (expanded : Bool)
    (fields : Epoch.Round.RecordData ((packHistory bottom M.epoch T).term q).val.pack.layout)
    (test : ((packHistory bottom M.epoch T).term q).val.pack.layout.Site → Prop) :
    localRecords (enrichedSewnLayout G axes gridDepth order position count M bottom installed q)
      expanded fields.prior fields.payload test ≤
      (if expanded then 7 else 5*copies) *
        localRecords (flattenPack T ((packHistory bottom M.epoch T).term q).val.pack).layout
          expanded fields.prior fields.payload test := by
  let retained := (Retains.parallel fun _ : Fin ((fan S)^T) => Retains.ofEq installed.symm).trans
    (enrichedOuterHosts M bottom q)
  exact GridHosts.grouped_records G axes gridDepth order position ((fan S)^T) copies count _ retained
    hg small expanded fields.prior fields.payload test

/-- Every final routed tile pays for its actual post-sew records from the
initial cap, with the measured schedule factor at each complete epoch. -/
theorem enrichedSewn_historyRecords (base : RecordData bottom.val.pack.layout) (expanded : Bool) (B : ℕ)
    (hbase : SiteCap bottom.val.route base expanded B) (hg : 0 < GridHosts.inputBlockWidth r n axes gridDepth)
    (small : GridHosts.inputBlockWidth r n axes gridDepth ≤ link) (q : (packHistory bottom M.epoch T).Index)
    (tile : Epoch.Cube D → Deck (depth S start T+1)) :
    let state := ((packHistory bottom M.epoch T).term q).val
    let fields := M.historyFields bottom base T q
    localRecords (enrichedSewnLayout G axes gridDepth order position count M bottom installed q)
      expanded fields.prior fields.payload (fun v => reduceMove (depth S start T) (state.route.origin v) = tile) ≤
        (if expanded then 7 else 5*copies)*(S.recordFactor^T*B) := by
  let state := ((packHistory bottom M.epoch T).term q).val
  let fields := M.historyFields bottom base T q
  let test (v : state.pack.layout.Site) := reduceMove (depth S start T) (state.route.origin v) = tile
  have sew := enrichedSewn_records G axes gridDepth order position count M bottom installed hg small q expanded fields test
  have flat := SiteRoutes.flatten_records state.pack expanded fields.prior fields.payload test
  have cap := M.historyFields_bound bottom base expanded B hbase T q tile
  change 1+localRecords state.pack.layout expanded fields.prior fields.payload test ≤ S.recordFactor^T*B at cap
  exact sew.trans (Nat.mul_le_mul_left _ (flat.le.trans ((Nat.le_add_left _ 1).trans cap)))

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSeedBaseCaps
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open Cover GridPlacement TeamScales Diagonal.ExternalSew

/-- The fixed geometric direction catalog determines one coefficient for both
initial caps, independently of the amount of private verifier data. -/
theorem baseMass_scale (n r q depth degree copies dB : ℕ) (hc : 0 < copies) :
    let A := seedPublicBase degree + 12 + 810489*(11+2*degree) + (2*degree+1) + 1
    let H := seedChannelWidth n r q depth
    seedPublicBase degree ≤ A*copies ∧
    baseMass degree (seedBoxCapacity n r q depth degree) H copies dB ≤ A*copies*(1+H+dB) := by
  intro A H
  have hk : seedBoxCapacity n r q depth degree ≤ (11+2*degree)*H := seedBoxCapacity_le ..
  let B := seedPublicBase degree+12
  have hB : B ≤ B*copies := Nat.le_mul_of_pos_right _ hc
  have hK : 810487*seedBoxCapacity n r q depth degree ≤ copies*(810487*((11+2*degree)*H)) :=
    (Nat.mul_le_mul_left 810487 hk).trans (Nat.le_mul_of_pos_left _ hc)
  have hw := Nat.mul_le_mul_left copies (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hk) dB) ((2*degree+1)*H))
  have hA : seedPublicBase degree ≤ A := by dsimp only [A]; omega
  refine ⟨hA.trans (Nat.le_mul_of_pos_right _ hc),?_⟩
  change B+810487*seedBoxCapacity n r q depth degree+copies*(2*seedBoxCapacity n r q depth degree+dB+(2*degree+1)*H) ≤ _
  apply (Nat.add_le_add (Nat.add_le_add hB hK) hw).trans
  let D := 810489*(11+2*degree)+(2*degree+1)
  have hBD : B ≤ A := by dsimp only [A,B]; omega
  have hDA : D ≤ A := by dsimp only [D,A]; omega
  have h1 : 1 ≤ A := by dsimp only [A]; omega
  calc
    _ = copies*(B+D*H+1*dB) := by dsimp only [D]; ring
    _ ≤ copies*(A+A*H+A*dB) := Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add hBD
      (Nat.mul_le_mul_right _ hDA)) (Nat.mul_le_mul_right _ h1))
    _ = A*copies*(1+H+dB) := by ring

end Packing.DeckGrid

namespace Packing.DeckGrid.WiredWitness

open Cover Crossing Diagonal.CellEntries TeamContraction GridPlacement Shortening Shortening.Adaptive
open Diagonal.ExternalSew GridBoxes BottomReports BottomGridBank Inherited Epoch Epoch.Round PhysicalEpochs
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped Classical

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (GridHosts.tileCount q depth) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

attribute [local instance] seedBaseDeckEq









variable (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {ns ne np qe qa : ℕ} (siteID : (W.routedFine position).Site ↪ Fin ns)
    (edgeID : (W.routedFine position).Edge ↪ Fin ne) (portID : (Fin r × Fin (publicWidth G)) ↪ Fin np)
    (channelID : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groupID : Fin (GridHosts.tileCount q depth) ↪ Fin qa)



variable (copies dB : ℕ)




end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSeedInstalledCaps
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Cover Crossing Diagonal.CellEntries TeamContraction GridPlacement Shortening Shortening.Adaptive
open Diagonal.ExternalSew GridBoxes BottomReports BottomGridBank Inherited Epoch Epoch.Round PhysicalEpochs
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped Classical

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (GridHosts.tileCount q depth) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

attribute [local instance] seedInstallDeckEq
local notation "H₀" => seedChannelWidth n r q depth
local notation "deg" => Fintype.card (Direction q)
local notation "K₀" => seedBoxCapacity n r q depth deg

variable (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {ns ne np qe qa : ℕ} (siteID : (W.routedFine position).Site ↪ Fin ns)
    (edgeID : (W.routedFine position).Edge ↪ Fin ne) (portID : (Fin r × Fin (publicWidth G)) ↪ Fin np)
    (channelID : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groupID : Fin (GridHosts.tileCount q depth) ↪ Fin qa)

variable (copies dB : ℕ)
local notation "N₀" => seedBundle G q depth order position copies

local notation "fields" => W.seedFields position code siteID edgeID portID channelID groupID copies dB

variable {K : Type*} {p : Pack D (Fin (GridHosts.tileCount q depth)) (fun _ => copies*GridHosts.inputBlockWidth r n q depth) K}

/-- A stored input may use any equivalent numbering of the chosen deck
coordinates. Transport the real private birth fields to this physical
layout before propagating the geometric caps. -/
theorem installedSeed_cap {I : Type} [Fintype I] {lev : ℕ} {L : ℝ}
    (installed : p.layout = N₀) (route : SiteRoutes p I lev L)
    (coord : (Fin q → Deck (depth+2)) ≃ (I → Deck (lev+1)))
    (origins : ∀ v, reduceMove lev (route.origin v) = coord (cast (congrArg Crossing.Network.Site installed) v)) :
    SiteCap route (W.installedSeedFields position code siteID edgeID portID channelID groupID copies dB installed false)
      false (seedPublicBase deg) ∧
    SiteCap route (W.installedSeedFields position code siteID edgeID portID channelID groupID copies dB installed true)
      true (baseMass deg K₀ H₀ copies dB) := by
  cases p with
  | mk layout table =>
    change layout = N₀ at installed
    subst layout
    have test (c : I → Deck (lev+1)) :
        (fun v => reduceMove lev (route.origin v) = c) = (fun v => v=coord.symm c) := by
      funext v; rw [origins]; exact propext coord.eq_symm_apply.symm
    constructor
    · intro c; rw [test c]
      exact (W.seedFields_cell position code siteID edgeID portID channelID groupID copies dB _).1
    · intro c; rw [test c]
      exact (W.seedFields_cell position code siteID edgeID portID channelID groupID copies dB _).2

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedGridSeedWordsFit
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open VPVNP VPVNP.ParseGrammar TeamScales
open scoped Classical

end Packing.DeckGrid

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse GridBoxes GridPlacement BottomGridBank BottomReports Inherited Cover TeamContraction
open Diagonal.CellEntries Diagonal.ExternalSew ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar TeamScales
open scoped Classical
variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {s m p qe qa : ℕ} (siteID : (W.routedFine position).Site ↪ Fin s) (edgeID : (W.routedFine position).Edge ↪ Fin m)
    (portID : (Fin r × Fin (publicWidth G)) ↪ Fin p) (channelID : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groupID : Fin (GridHosts.tileCount q depth) ↪ Fin qa) (c : Fin q → Deck (depth+2))





private theorem n_header {factor : ℕ} (hr : 1 ≤ r) (hf : 8 ≤ factor) : n < 2^(factor*logWidth r n) := by
  apply (Nat.size_le.mp (CellMacro.Generator.size_le_logWidth n r hr)).trans_le
  apply Nat.pow_le_pow_right (by decide)
  simpa only [Nat.one_mul] using Nat.mul_le_mul_right (logWidth r n) (show 1 ≤ factor by omega)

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

-- OAI.Computability.BorderVNP.DiagonalEpochScales
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing PackedHistoryCircuit.Normalized Packing Cover Epoch
open scoped Classical

variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}

/-- The enlarged private descriptors carried by the dense bank construction
use the same saving as the original public records. -/
theorem EpochScales.bank_rate {S : SiteSchedule e} {a extra : ℕ} (s : EpochScales S a extra) :
    (s.τ:ℝ)*Real.logb 2 (S.bankRecordFactor+1 : ℕ) ≤ (s.α:ℝ)/10 := by
  apply s.rate (by omega)
  exact (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))

end Diagonal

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

-- OAI.Computability.BorderVNP.PackedHistoryScheduleBudget
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover Epoch Packing Shortening PublicCapacity Diagonal TeamScales Filter VPVNP.VerifierNetwork
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- Both boundaries and every input subdivision fit the processor address range. -/
theorem eventually_boundaries {a x : ℕ} (s : EpochScales S a x) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r →
      let start := CoverScale.initialDepth (Cube D) r n
      let V := CoverScale.sites (Cube D) start
      let T := epochs s.τ n
      (∀ t ≤ T, (boundary S start t).volume V ≤ r*n) ∧
      ∀ t < T, ((boundary S start t).subdivide (interiors S)).volume V ≤ r*n := by
  let dirs := Fintype.card (DeckGrid.Direction (Fintype.card (Cube D)))
  let g := PublicCapacity.epochFactor e S.fanIn S.rounds (interiors S) (bins S)
  have hg : 1 ≤ g := epochFactor_pos e S.positiveFanIn _ _ _
  have hτ : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have gr : (s.τ:ℝ)*Real.logb 2 g ≤ (s.α:ℝ)/10 := s.rate hg (epochGrowth_bounds S x).2.2.2.2.1
  have all := eventually_rectangle_range s.alpha_small hτ.le hg gr (dirs+3)
  filter_upwards [all, eventually_grid_volume (Cube D) dirs, eventually_ranges S s (fun _ => 0) (fun _ => 0)]
    with n hmax hbottom hrange
  intro r hr start V T
  have hs := (hrange r hr).1
  have cap : g^T*(bottom (D := D) start).volume V ≤ r*n := hmax r _ (hbottom r hr)
  constructor
  · intro t ht
    exact (epochRows_le e S.positiveFanIn _ _ V _ _ hs (bottom (D := D) start) t).trans
      ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hg ht)).trans cap)
  · intro t ht
    let sub := (boundary S start t).subdivide (interiors S)
    have bound : (sub.parallel S.fanIn).volume V ≤ g^T*(bottom (D:=D) start).volume V :=
      joinedRows_le e S.positiveFanIn _ _ V _ _ hs _ ht S.rounds_pos
    have hsite := Nat.le_mul_of_pos_left sub.sites S.positiveFanIn
    have hedge := Nat.le_mul_of_pos_left sub.edges S.positiveFanIn
    have mono : sub.volume V ≤ (sub.parallel S.fanIn).volume V := by
      dsimp only [Shape.volume,Shape.parallel]
      omega
    exact mono.trans (bound.trans cap)

end PackedHistoryCircuit.Normalized.SelectedSchedule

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
      ∀ C ≤ tiles, (routingRows (OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.SelectedSchedule.boundary S start T) C (fan^T*tiles) live : ℝ) ≤ r*(n:ℝ)^(91/100:ℝ) := by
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
  have raw := routingRows_le (OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.SelectedSchedule.boundary S start T) hC count
  have bc : ((OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.SelectedSchedule.boundary S start T).volume tiles:ℝ) ≤ ((g^T:ℕ):ℝ)*bot.volume tiles := by exact_mod_cast hrow
  calc
    _ ≤ 3*((OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.SelectedSchedule.boundary S start T).volume tiles:ℝ)+15*(live:ℝ) := by exact_mod_cast raw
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

-- OAI.Computability.BorderVNP.PackedBankSelectedWordRoom
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover Epoch Shortening Packing Packing.CoverScale Packing.DeckGrid Diagonal TeamScales Filter
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- The complete per-epoch stored-program multiplier obeys the selected
growth bound, including the subdivision surcharge. -/
theorem calibrated_program_rate {a x : ℕ} (s : EpochScales S a x) :
    (s.τ : ℝ)*Real.logb 2 S.publicProgramFactor ≤ 3*(s.α : ℝ)/10 := by
  have hτ : 0 < (s.τ : ℝ) := by exact_mod_cast s.tau_pos
  have hb : 0 < S.bankRecordFactor := by unfold SiteSchedule.bankRecordFactor Epoch.Round.epochRecordFactor; positivity
  have bankLe := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (show (0 : ℝ) < S.bankRecordFactor by exact_mod_cast hb)
    (show (S.bankRecordFactor : ℝ) ≤ (S.bankRecordFactor+1 : ℕ) by exact_mod_cast Nat.le_succ S.bankRecordFactor)
  have bank := (mul_le_mul_of_nonneg_left bankLe hτ.le).trans s.bank_rate
  have c : Real.logb 2 1040 ≤ 11 := calc
    _ ≤ Real.logb 2 ((2 : ℝ)^11) := Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
    _ = 11 := by rw [Real.logb_pow]; norm_num
  calc
    (s.τ : ℝ)*Real.logb 2 S.publicProgramFactor =
        (s.τ : ℝ)*(Real.logb 2 1040+Real.logb 2 S.bankRecordFactor) := by
      rw [SiteSchedule.publicProgramFactor,Nat.cast_mul,Real.logb_mul (by norm_num) (by exact_mod_cast hb.ne')]
      norm_num
    _ ≤ (s.τ : ℝ)*11+(s.α : ℝ)/10 := by rw [mul_add]; exact add_le_add (mul_le_mul_of_nonneg_left c hτ.le) bank
    _ ≤ 3*(s.α : ℝ)/10 := by linarith [s.tau_small]

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalExternalSewSeedBounds
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Cover Adaptive Packing Packing.DeckGrid
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter
open PublicCapacity CellEntries TeamContraction ParseBatch
open BorderVNP.Epoch.Round Packing.PhysicalEpochs
open scoped BigOperators Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u

variable {D m start T : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {W : ℕ → Type} [∀ t, Fintype (W t)]
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {w : ℕ → ℕ → ℕ}
    {R r t pins link inner n copies : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring R r t pins link inner n Edge)
    (axes gridDepth : ℕ) (order : Fin (GridHosts.tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2)))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {deep : S.floor+1+S.drop*T ≤ start} (count : (fan S)^T*copies = R+1)
    {good : ∀ j, EnrichedOuter.State S start (Fin (GridHosts.tileCount axes gridDepth))
      (fun _ => copies*GridHosts.inputBlockWidth r n axes gridDepth) shape W j → Prop}
    (M : EnrichedOuter.Machine.{0,u} deep good V w) (bottom : Admissible good 0)
    (installed : bottom.val.pack.layout = (wiredGrid G axes gridDepth order position).groupedRepeat
      (fun _ : Fin (GridHosts.tileCount axes gridDepth) => GridHosts.inputBlockWidth r n axes gridDepth)
      order copies)

variable {grammarStates : ℕ} {parseRoot : Fin n} {parseState : Fin grammarStates}
    (witness : WiredWitness G parseRoot D axes gridDepth order parseState)
    (code : VPVNP.GrammarLabel (Fin n × Bool) (Fin grammarStates) n ↪ ℕ)
    {ns ne np qe qa : ℕ} (siteID : (witness.routedFine position).Site ↪ Fin ns)
    (edgeID : (witness.routedFine position).Edge ↪ Fin ne)
    (portID : (Fin r × Fin (Prewire.publicWidth G)) ↪ Fin np)
    (channelID : ((Fin axes → Deck (gridDepth+2)) × Direction axes) ↪ Fin qe)
    (groupID : Fin (GridHosts.tileCount axes gridDepth) ↪ Fin qa)
    (dB : ℕ)
    (coord : (Fin axes → Deck (gridDepth+2)) ≃ (Epoch.Cube D → Deck (depth S start 0+1)))
    (origins : ∀ v, reduceMove (depth S start 0) (bottom.val.route.origin v) =
      coord (cast (congrArg Network.Site installed) v))

local notation "seedData" => witness.installedSeedFields position code siteID edgeID portID channelID groupID copies dB installed
local notation "degree₀" => Fintype.card (Direction axes)
local notation "expanded₀" => baseMass degree₀ (seedBoxCapacity n r axes gridDepth degree₀)
  (seedChannelWidth n r axes gridDepth) copies dB

include origins in
set_option maxHeartbeats 1600000 in
/-- Exact bounds for every reachable enriched output histogram after adding
all physical exterior wires. Both modes track fields of the same real
birth boxes and of the same chosen sequence of shortening terms. -/
theorem enrichedSewn_seedBounds (hg : 0 < GridHosts.inputBlockWidth r n axes gridDepth)
    (small : GridHosts.inputBlockWidth r n axes gridDepth ≤ link) (i : (packHistory bottom M.epoch T).Index)
    (tile : Epoch.Cube D → Deck (depth S start T+1)) :
    let state := ((packHistory bottom M.epoch T).term i).val
    let records := fun ex => M.historyFields bottom (seedData ex) T i
    let load :=  fun ex => localRecords (enrichedSewnLayout G axes gridDepth order position count M bottom installed i)
      ex (records ex).prior (records ex).payload (fun v => reduceMove (depth S start T) (state.route.origin v) = tile)
    load false ≤ 5*copies*(S.recordFactor^T*seedPublicBase degree₀) ∧
      load true ≤ 7*(S.recordFactor^T*expanded₀) := by
  intro state records cost
  obtain ⟨hpub,hex⟩ := witness.installedSeed_cap position code siteID edgeID portID channelID groupID copies dB
    installed bottom.val.route coord origins
  let original := Fin (GridHosts.tileCount axes gridDepth)
  let localCap (ex : Bool) (B : ℕ) (f : Fintype original) :=
    @SiteCap D K original (Epoch.Cube D) f _ _ _ _ bottom.val.pack bottom.val.route (seedData ex) ex B
  have transfer (ex : Bool) (B : ℕ) (h : localCap ex B (Fin.fintype _)) :
      localCap ex B (portFintype (P := original) (k := fan S) (b := 0)) :=
    (congrArg (localCap ex B) (Subsingleton.elim _ _)).mpr h
  exact ⟨enrichedSewn_historyRecords G axes gridDepth order position count M bottom installed (seedData false) false
    (seedPublicBase degree₀) (transfer _ _ hpub) hg small i tile,
    enrichedSewn_historyRecords G axes gridDepth order position count M bottom installed (seedData true) true
      expanded₀ (transfer _ _ hex) hg small i tile⟩

include origins in
/-- The integral per-cell thresholds of Proposition 7.2 on this very same
sewn pack. The two numerical premises are supplied simultaneously by
`DeckGrid.eventually_seed_actual_caps` at the schedule's selected depth. -/
theorem enrichedSewn_seedThresholds (hg : 0 < GridHosts.inputBlockWidth r n axes gridDepth)
    (small : GridHosts.inputBlockWidth r n axes gridDepth ≤ link)
    (sparse : 5*copies*(S.recordFactor^T*seedPublicBase degree₀) ≤ TeamScales.width n (1/100))
    (expanded : 7*(S.recordFactor^T*expanded₀) ≤ TeamScales.width n (1/5))
    (i : (packHistory bottom M.epoch T).Index) (tile : Epoch.Cube D → Deck (depth S start T+1)) :
    let state := ((packHistory bottom M.epoch T).term i).val
    let records := fun ex => M.historyFields bottom (seedData ex) T i
    let load :=  fun ex => localRecords (enrichedSewnLayout G axes gridDepth order position count M bottom installed i)
      ex (records ex).prior (records ex).payload (fun v => reduceMove (depth S start T) (state.route.origin v) = tile)
    load false ≤ TeamScales.width n (1/100) ∧ load true ≤ TeamScales.width n (1/5) := by
  intro state records cost
  obtain ⟨hp,hm⟩ := enrichedSewn_seedBounds G axes gridDepth order position count M bottom installed witness
    code siteID edgeID portID channelID groupID dB coord origins hg small i tile
  exact ⟨hp.trans sparse,hm.trans expanded⟩

end Diagonal.ExternalSew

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

-- OAI.Computability.BorderVNP.CellTeamOperandClock
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open RoutingISA DiagonalTallyMaterialize DiagonalTallyOperandArray Cube.TeamRowClock

/-- Exact common constants for the ordinary global control and task-row producers.
Both scan the global cell array once. -/
theorem header_task_charge (cells : ℕ) :
    CellControlRows.setup.slots+cells*(CellControlRows.body.slots+1)+1+CellControlRows.finish.slots+
      (TypedTaskBuilder.setup.slots+cells*(TypedTaskBuilder.body.slots+1)+2) ≤ 512*(cells+1) := by
  have a : CellControlRows.setup.slots+1+CellControlRows.finish.slots+TypedTaskBuilder.setup.slots+2 ≤ 512 := by decide
  have b : CellControlRows.body.slots+1+(TypedTaskBuilder.body.slots+1) ≤ 512 := by decide
  have h := Nat.mul_le_mul_left cells b
  rw [Nat.mul_add] at h
  omega

end DiagonalTallyCellReports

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
      let old := OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.SelectedSchedule.boundary S start T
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

-- OAI.Computability.BorderVNP.PackedSignedSeedDecay
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Cover Crossing BorderVNP.Epoch Shortening Packing PhysicalEpochs DeckGrid GridPlacement
open Diagonal.ExternalSew TeamContraction PreparedBins TeamScales Filter
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
    {R r t pins link inner n d : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (pos : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (copies : ℕ)



private theorem log_cube_le {τ : ℝ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    (parse : (batchVolume n r:ℝ) ≤ volume τ r n) : (logWidth r n:ℝ)^3 ≤ (n:ℝ)^(τ/20) := by
  have npos : 0 < (n:ℝ) := by exact_mod_cast hn
  have rpos : 0 < (r:ℝ) := by exact_mod_cast hr
  apply le_of_mul_le_mul_left _ (mul_pos rpos npos)
  calc
    (r:ℝ)*n*(logWidth r n:ℝ)^3 ≤ (batchVolume n r:ℝ) := by
      have budget : r*n*logWidth r n^3 ≤ batchVolume n r := by
        rw [PublicCapacity.public_logWidth]
        unfold batchVolume
        rw [Nat.mul_comm r n]
        exact Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (by decide)) (Nat.pow_le_pow_left (Nat.le_add_right _ _) _)
      exact_mod_cast budget
    _ ≤ (r:ℝ)*n*(n:ℝ)^(τ/20) := by simpa only [volume,Real.rpow_add npos,Real.rpow_one,mul_assoc] using parse

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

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

-- OAI.Computability.BorderVNP.RoutingISAScheduleClock
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open BorderVNP.Cube Filter TeamScales

/-- The entire descriptor charge is bounded at the original grid size. The
argument only needs the total number of reserved source rows, even when many
final cells are empty. -/
theorem descriptorTicks_le_envelope (l : LabelIndex.Layout) (m : ℕ → ℕ) (z a B V M : ℕ)
    (g : GroupWeights.Layout) (t : TeamNative.Layout) (hz : l.labels=z+1)
    (cells : g.cells=l.cells) (groups : t.groups=g.groups) (teams : t.r+1 ≤ g.groups)
    (alphabet : g.groups ≤ l.labels) (rows : 1+l.cells+l.cableCount+l.deliveryCount ≤ B*(V+1)*(M+1)) :
    descriptorTicks l m z a g t ≤ MeanChoice.scanEnvelope (2048*(a+1)*B) V M l.labels := by
  let N := 1+l.cells+l.cableCount+l.deliveryCount
  let P := (l.labels+1)^6
  let H := (a+1)*N*P
  have np : 1 ≤ N := by dsimp [N]; omega
  have pp : 1 ≤ P := pow_pos (Nat.zero_lt_succ _) _
  have base : N*P ≤ H := by dsimp [H]; rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ _)
  have nH : N ≤ H := (Nat.le_mul_of_pos_right _ pp).trans base
  have pH : P ≤ H := (Nat.le_mul_of_pos_left _ np).trans base
  have sq : (l.labels+1)^2 ≤ P := Nat.pow_le_pow_right (Nat.zero_lt_succ _) (by decide)
  have cube : (l.labels+1)^3 ≤ P := Nat.pow_le_pow_right (Nat.zero_lt_succ _) (by decide)
  have lsq : l.labels*l.labels ≤ P := (Nat.mul_self_le_mul_self (Nat.le_succ _)).trans (by simpa only [pow_two] using sq)
  have gsq : g.groups*g.groups ≤ H := (Nat.mul_self_le_mul_self alphabet).trans (lsq.trans pH)
  have gteam : g.groups*(t.r+1) ≤ H := (Nat.mul_le_mul_left _ teams).trans gsq
  have gd : g.groups ≤ H := (Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ _)).trans gteam
  have td := teams.trans gd
  have one := np.trans nH
  have ap : (a+1)*P ≤ H := by
    dsimp only [H]
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ np)
  have aH : a ≤ H := (Nat.le_succ _).trans ((Nat.le_mul_of_pos_right _ pp).trans ap)
  have pA : l.labels*l.labels*a ≤ H := by
    rw [Nat.mul_comm _ a]
    exact (Nat.mul_le_mul (Nat.le_succ _) lsq).trans ap
  have label := (LabelIndex.directoryTicks_le l m z hz).trans
    ((Nat.mul_le_mul_right _ (Nat.le_refl (600*N))).trans (Nat.mul_le_mul_left (600*N) cube))
  have labH : LabelIndex.directoryTicks l z m ≤ 600*H := by
    rw [Nat.mul_assoc] at label
    exact label.trans (Nat.mul_le_mul_left 600 base)
  have sh := SharedRows.budget_le g.groups
  change SharedRows.budget g.groups ≤ 91*(g.groups+1)^2 at sh
  have shH := sh.trans (Nat.mul_le_mul_left 91 ((Nat.pow_le_pow_left (Nat.succ_le_succ alphabet) 2).trans (sq.trans pH)))
  have lc : l.cells ≤ H := (show _ ≤ N by dsimp [N]; omega).trans nH
  have le : l.cableCount ≤ H := (show _ ≤ N by dsimp [N]; omega).trans nH
  have ld : l.deliveryCount ≤ H := (show _ ≤ N by dsimp [N]; omega).trans nH
  have ls := lsq.trans pH
  unfold descriptorTicks
  rw [GroupWeights.checkedTicks_eq _ _ groups,cells,pow_two]
  change LabelIndex.directoryTicks l z m + (28+(4*(l.labels*l.labels)+2)+(2+l.cableCount*23)) +
    (16+5*a)+(24+2+a*11+2)+
    (124+13*g.groups+21*(g.groups*g.groups)+13*l.cells+13*(t.r+1)+12*(g.groups*(t.r+1)))+
    (52+l.cells*15+1)+(30+(l.labels*l.labels)*(24+27*a))+(41+l.deliveryCount*43+5)+
    SharedRows.budget g.groups ≤ _
  have expand : (l.labels*l.labels)*(24+27*a) = 24*(l.labels*l.labels)+27*(l.labels*l.labels*a) := by ring
  rw [expand]
  calc
    _ ≤ 2048*H := by omega
    _ ≤ MeanChoice.scanEnvelope (2048*(a+1)*B) V M l.labels := by
      unfold H MeanChoice.scanEnvelope
      have h := Nat.mul_le_mul_left (2048*(a+1)) (Nat.mul_le_mul_right P rows)
      dsimp only [N,P]
      simpa only [Nat.mul_assoc] using h

/-- Binary work is linear in the installed field width and quadratic in the
symbol alphabet, including every lower-triangle padding cell. -/
theorem declarationTicks_le (p : HeaderDecode.Layout) (n bits w : ℕ) (hn : n ≤ p.a)
    (cw : p.cw ≤ w) (rw : p.rw ≤ w) :
    declarationTicks p n bits ≤ 256*(p.a+bits+1)*(p.d+1)^2*(w+1) := by
  change 95+n+bits+4*p.cw+4*p.rw+
    (77+(4+p.cw*12+1+3+(4+((p.d*p.d*p.a)*(3+(4+p.rw*12+1+3+1+1)+3+1)+1)))+
      (3+p.a*(7*(p.d*p.d)+7))) ≤ _
  calc
    _ ≤ 95+p.a+bits+4*w+4*w+
      (77+(4+w*12+1+3+(4+((p.d*p.d*p.a)*(3+(4+w*12+1+3+1+1)+3+1)+1)))+
        (3+p.a*(7*(p.d*p.d)+7))) := by gcongr
    _ ≤ _ := by
      simp only [pow_two]
      ring_nf
      omega

/-- Simultaneous public and word-dependent bounds. Each term is the sum of
actual native pass allowances. The public part uses the original tile and
reserved-row counts and the local part uses the width of the machine word. -/
theorem eventually_scheduleTicks {α ξ : ℝ} (hα : 0 < α) (a bits B C D : ℕ) (small : α*a < 1/10^6) :
    ∀ᶠ n : ℕ in atTop, ∀ (r R V M z w : ℕ) (l : LabelIndex.Layout) (m : ℕ → ℕ)
      (g : GroupWeights.Layout) (t : TeamNative.Layout) (p : HeaderDecode.Layout),
      1 ≤ r → 1 ≤ R → (V:ℝ) ≤ C*r*(n:ℝ)^(9/10:ℝ) → (M:ℝ) ≤ (n:ℝ)^(1/100:ℝ) →
      1+l.cells+l.cableCount+l.deliveryCount ≤ B*(V+1)*(M+1) →
      l.labels=Routing.labelCount a α n → l.labels=z+1 → g.cells=l.cells → t.groups=g.groups →
      t.r+1 ≤ g.groups → g.groups ≤ l.labels → p.d=g.groups → p.a=a →
      p.cw ≤ w → p.rw ≤ w → w ≤ logWidth r n ^ D →
      (descriptorTicks l m z a g t:ℝ) ≤ publicWork a α r n R ∧
      (declarationTicks p (a-1) bits:ℝ) ≤ (512*(a+bits+1):ℕ)*localWork a D α ξ r n R := by
  filter_upwards [MeanChoice.eventually_scanEnvelope hα a small (2048*(a+1)*B) C,eventually_ge_atTop 1] with n bound hn
  intro r R V M z w l m g t p hr hR Vcap Mcap rows Z hz cells groups teams alph d axes cw rw width
  constructor
  · have h := descriptorTicks_le_envelope l m z a B V M g t hz cells groups teams alph rows
    rw [Z] at h
    have cap := (Nat.cast_le (α:=ℝ)).mpr h |>.trans (bound r V M hr Vcap Mcap).le
    unfold publicWork
    norm_num1 at cap ⊢
    linarith [show 0 ≤ ((Routing.labelCount a α n:ℝ)+R)^10 by positivity]
  · have cap := declarationTicks_le p (a-1) bits w (by omega) cw rw
    let L := logWidth r n^D
    have lp : 1 ≤ L := Nat.one_le_pow _ _ (GeometryAdviceRate.indexWidths hr hn).1
    have wp : w+1 ≤ 2*L := by change w ≤ L at width; omega
    have dz : p.d+1 ≤ Routing.labelCount a α n+R := by omega
    have pos : 1 ≤ Routing.labelCount a α n+R := by omega
    have top := (Nat.pow_le_pow_left dz 2).trans (Nat.pow_le_pow_right pos (by decide : 2≤10))
    have b := cap.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ top) wp)
    rw [axes] at b
    have cast := (Nat.cast_le (α:=ℝ)).mpr b
    push_cast at cast ⊢
    unfold localWork
    dsimp only [L] at cast
    push_cast at cast
    nlinarith only [cast,show 0 ≤ ((512:ℝ)*(a+bits+1))*(exterior ξ r n:ℝ)*(logWidth r n:ℝ)^D by positivity]

end RoutingISA.Evaluator.ScheduleClock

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

-- OAI.Computability.BorderVNP.FiniteEvaluatorSignedCubeAllocation
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally BorderVNP.Cube.Padding.Banks
open FiniteEvaluator VPVNP.BurstRAM DiagonalTallyAllocation DiagonalTallyPacketEmit

variable (l : Layout)

private theorem lookup_order : l.cube.header.header ≤ l.cube.header.packetBase ∧
    l.cube.header.packetBase ≤ l.cube.packetEnd ∧ l.cube.packetEnd ≤ l.cube.vertexBase ∧
    l.cube.publicBase ≤ l.cube.stop ∧ l.cube.stop ≤ CubeConstants.arenaEnd l.cube.stop l.id ∧
    CubeConstants.arenaEnd l.cube.stop l.id ≤ l.before.limit ∧ l.before.limit ≤ l.after.start := by
  have parts := l.cube.separated
  have before : l.before.start ≤ l.before.limit := by rw [BeforeTasks.footprint]; omega
  refine ⟨?_,Nat.le_add_right ..,?_,parts.2.2.2.1.trans ((Nat.le_add_right ..).trans parts.2.2.2.2.2),
    ?_,l.constants_le_before.trans before,?_⟩
  · unfold CubeHeaderInstall.Inputs.packetBase; omega
  · apply le_trans _ parts.2.1
    unfold CubeArena.Layout.singleBank
    omega
  · unfold CubeConstants.arenaEnd CubeConstants.idBase; omega
  · dsimp only [Layout.after,TypedTaskBuilder.Layout.windowsEnd]; omega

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

/-- A single selected logarithmic-power word pays the address field width
and the full squared logarithm of the native label arithmetic. -/
theorem JointSchedule.eventually_directory_word (b : JointSchedule.{u} s (E+1) dlog Q A B j) :
    ∀ᶠ n : ℕ in atTop, let L := logWidth (stretch b.ρ n) n
      16*(L+2) ≤ b.physical.word n ∧ L^2 ≤ b.physical.word n := by
  filter_upwards [eventually_ge_atTop (2^32),eventually_ge_atTop 1] with n large hn
  intro L
  let r := stretch b.ρ n
  have hr := stretch_one b.ρ n
  have lo : 32 ≤ L := by
    rw [show L = Nat.clog 2 (2*n*r) from Shortening.PublicCapacity.public_logWidth n r,
      ← Nat.clog_pow 2 32 (by decide)]
    exact Nat.clog_mono_right _ (large.trans ((show n ≤ 2*n by omega).trans (Nat.le_mul_of_pos_right _ hr)))
  have lower : 16*(L+2) ≤ L^2 := by
    have k := Nat.mul_le_mul_right L lo
    rw [pow_two]
    omega
  have square : L^2 ≤ b.physical.word n :=
    Nat.pow_le_pow_right (by omega : 0 < L) (by omega : 2 ≤ (E+1)+1)
  exact ⟨lower.trans square,square⟩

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

-- OAI.Computability.BorderVNP.FiniteEvaluatorSignedLookupPointers
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open DiagonalTallyPacketEmit

end TeamContraction

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally DiagonalTallyPacketEmit
open DiagonalTallyAllocation TeamContraction

variable {w : ℕ} (l : Layout)

local notation "digits" => argumentWidth l.cube.n l.cube.b l.cube.h l.cube.K l.cube.s
local notation "idBase" => CubeConstants.idBase l.cube.stop l.cube.n l.cube.b l.cube.h l.cube.K
  l.cube.s

private theorem deck_room (room : l.after.packed ≤ 2 ^ w) :
    idBase + 2 ^ digits < 2 ^ w := by
  obtain ⟨_, _, _, _, _, before, after⟩ := OAI.Computability.BorderVNP.RoutingISA.SignedTaskArena.lookup_order l
  have h : l.after.lookupRows < l.after.packed := by
    dsimp only [AfterTasks.packed, AfterTasks.ids, AfterTasks.lookupRefs]
    omega
  have deck := (before.trans after).trans_lt (h.trans_le room)
  simpa only [CubeConstants.arenaEnd, CubeConstants.ids, List.length_ofFn] using deck

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISAScheduleClockRate
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open BorderVNP.Cube TeamScales Filter VPVNP.BurstRAM

/-- A host-side cable sweep uses at most four times the descriptor charge
because the directed interval pass already spends 23 ticks on each cable. -/
theorem cableSweep_le (l : LabelIndex.Layout) (m : ℕ → ℕ) (z a : ℕ)
    (g : GroupWeights.Layout) (t : TeamNative.Layout) :
    82*l.cableCount ≤ 4*descriptorTicks l m z a g t := by
  have h : 23*l.cableCount ≤ descriptorTicks l m z a g t := by
    unfold descriptorTicks
    change 23*l.cableCount ≤ LabelIndex.directoryTicks l z m+(28+(4*l.labels^2+2)+(2+l.cableCount*23))+_
      +_+_+_+_+_+_
    omega
  omega

/-- The concrete square-label and exterior volume allowance is absorbed by
the local-work scale. The final one covers an empty assignment to a team. -/
theorem cubeUnits_le_localWork {a D n r R : ℕ} {α ξ : ℝ}
    (hn : 1 ≤ n) (hr : 1 ≤ r) (hR : 1 ≤ R) :
    ((Routing.labelCount a α n:ℝ)^2+(exterior ξ r n:ℝ)+1) ≤ 2*localWork a D α ξ r n R := by
  let Z : ℝ := Routing.labelCount a α n
  let X : ℝ := exterior ξ r n
  let L : ℝ := (logWidth r n:ℝ)^D
  have zp : 0 ≤ Z := by dsimp [Z]; positivity
  have xp : 0 ≤ X := by dsimp [X]; positivity
  have rp : 1 ≤ (R:ℝ) := by exact_mod_cast hR
  have p : 1 ≤ Z+R := by linarith
  have ps := (pow_le_pow_left₀ zp (show Z ≤ Z+R by linarith) 2).trans
    (pow_le_pow_right₀ p (by decide : 2 ≤ 10))
  have q : 1 ≤ (Z+R)^10 := one_le_pow₀ p
  have lp : 1 ≤ L := one_le_pow₀ (by exact_mod_cast (GeometryAdviceRate.indexWidths hr hn).1)
  have b : X+(Z+R)^10 ≤ (X+(Z+R)^10)*L := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left lp (show 0 ≤ X+(Z+R)^10 by positivity)
  change Z^2+X+1 ≤ 2*((X+(Z+R)^10)*L)
  linarith only [ps,q,b,xp]

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISAScheduleClockTotal
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open BorderVNP.Cube TeamScales Filter VPVNP CellPacketGeometry

/-- Only the reserved site/team rectangle and the actual geometry outputs
are scanned, including empty cells. -/
theorem directoryWork_le {R V entries cells bundles output : ℕ} (privateRows : entries ≤ R*V)
    (cellFit : cells ≤ output) (bundleFit : bundles ≤ output) :
    directoryWork R V entries cells bundles ≤ 1024*(R*V+output+1) := by
  have task := DiagonalTallyCellReports.header_task_charge cells
  unfold directoryWork
  change 37+entries*15+1+(67+(69+19)*(8*(R*V))+8)+(32+16*cells+30*bundles+1)+_ ≤ _
  omega

/-- The typed source rectangle and the bottom-bundle outputs are subarrays
of the true joint geometry emission. These charges come directly from its
stripe-read loop, regardless of the later contents of the words. -/
theorem geometrySubarrays_le {p d k u o b w : ℕ} (hw : 1 ≤ w) (hb : 1 ≤ b)
    (cells : Total p d ≤ o) :
    (w+1)*(2^p+2^d) ≤ GeometryAdviceRate.ticks k u o b w ∧ o ≤ GeometryAdviceRate.ticks k u o b w := by
  let words := GeometryAdviceRate.packetWords k u o b
  have out : o ≤ words := (Nat.le_mul_of_pos_right o hb).trans (by dsimp [words,GeometryAdviceRate.packetWords]; omega)
  have stripe : words*w ≤ GeometryAdviceRate.ticks k u o b w := by
    unfold GeometryAdviceRate.ticks
    change words*w ≤ GeometryAdvice.beginStripe.slots+words*w*(GeometryAdvice.copyStripeBit.slots+1)+1+_+_
    have factor : words*w ≤ words*w*(GeometryAdvice.copyStripeBit.slots+1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have rect : 2*(2^p+2^d) ≤ o := by
    have shape : Total p d=2*(2^p+2^d) := by dsimp [CellPacketGeometry.Total]; ring
    rwa [←shape]
  have rw := Nat.mul_le_mul_right w (rect.trans out)
  have rpos := Nat.le_mul_of_pos_right (2^p+2^d) hw
  have left : (w+1)*(2^p+2^d) ≤ 2*(2^p+2^d)*w := by nlinarith only [rpos]
  exact ⟨left.trans (rw.trans stripe),out.trans ((Nat.le_mul_of_pos_right _ hw).trans stripe)⟩

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSeedParseTapes
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open Cover CoverScale TeamScales Filter Diagonal.ExternalSew

/-- Pay both the routed channel and its complete fixed-width private tape
on the real cover at every batch with the stated verifier-volume bound. -/
theorem eventually_seed_stored_of_parse {τ : ℝ} (ht : 0 < τ) (hs : τ < 1/100)
    (q degree head : ℕ) [NeZero q] :
    ∀ᶠ n : ℕ in atTop, ∀ (r d : ℕ), 1 ≤ r →
      (GridHosts.tileCount q d:ℝ) ≤ r*(n:ℝ)^(9/10:ℝ) →
      (r:ℝ)*(n:ℝ)^(9/10:ℝ)/factor (Fin q) < GridHosts.tileCount q d →
      (batchVolume n r:ℝ) ≤ volume τ r n →
      let H := seedChannelWidth n r q d
      let cap := seedBoxCapacity n r q d degree
      let dB := seedDescriptionWidth n r q d (head*logWidth r n) (BottomGridBank.bodyBudget cap)
      cap ≤ n ∧ (1+H+dB:ℝ) ≤ (n:ℝ)^(1/10+τ/5) := by
  let A : ℝ := (96*(4*q+1)+1:ℝ)*factor (Fin q)
  let B := max head (4*(1+19*(11+2*degree)))
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have capRoom := eventually_rpow_gap (by linarith : 1/10+τ/10 < 1) ((11+2*degree:ℝ)*A)
  have pay := eventually_rpow_gap (by linarith : 1/10+τ/10+τ/20 < 1/10+τ/5) ((1+9*B:ℝ)*(A+1))
  filter_upwards [capRoom,pay,eventually_ge_atTop 8] with n hc hp hn
  intro r d hr small large parse H cap dB
  have hn1 : 1 ≤ n := by omega
  have realn : 1 ≤ (n:ℝ) := by exact_mod_cast hn1
  have pos := zero_lt_one.trans_le realn
  let L := logWidth r n
  have hlog : (L:ℝ)^3 ≤ (n:ℝ)^(τ/20) := OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary.log_cube_le hn1 hr parse
  have hL : (L:ℝ) ≤ (n:ℝ)^(τ/20) := by
    have one : 1 ≤ L := by
      dsimp only [L]; rw [Shortening.PublicCapacity.public_logWidth]
      exact (show 1=Nat.clog 2 2 by decide).le.trans (Nat.clog_mono_right 2 (by nlinarith))
    have cmp : (L:ℝ) ≤ (L:ℝ)^3 := by
      simpa only [pow_one] using pow_le_pow_right₀ (by exact_mod_cast one : 1 ≤ (L:ℝ)) (by decide : 1 ≤ 3)
    exact cmp.trans hlog
  have hH : (H:ℝ) ≤ A*(n:ℝ)^(1/10+τ/10) := by
    have g := seedChannelWidth_le (q := q) hn1 hr ht.le small large parse
    calc
      _ ≤ A*(n:ℝ)^(1/10+τ/20)*(L:ℝ)^3 := g
      _ ≤ A*(n:ℝ)^(1/10+τ/20)*(n:ℝ)^(τ/20) := by gcongr
      _ = _ := by rw [mul_assoc,←Real.rpow_add pos]; congr 2; ring
  have capN : cap ≤ n := by
    have capH : (cap:ℝ) ≤ (11+2*degree:ℝ)*H := by exact_mod_cast seedBoxCapacity_le n r q d degree
    have h := capH.trans (mul_le_mul_of_nonneg_left hH (by positivity))
    rw [Real.rpow_one] at hc
    have bound : (cap:ℝ) ≤ n := h.trans (by simpa only [mul_assoc] using hc)
    exact_mod_cast bound
  have body : BottomGridBank.bodyBudget cap ≤ B*(H+1)*L^1 := by
    rw [pow_one]
    exact (OAI.Computability.BorderVNP.Packing.DeckGrid.box_bounds hn hr capN).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_right ..)))
  have hhead : head*L ≤ B*L^1 := by rw [pow_one]; exact Nat.mul_le_mul_right _ (le_max_left ..)
  have tape : (dB:ℝ) ≤ 9*B*(H+1)*(L:ℝ) := by
    have h := OAI.Computability.BorderVNP.Packing.DeckGrid.seedTape_le n r q d (head*L) (BottomGridBank.bodyBudget cap) B L 1 hhead body
    rw [pow_one] at h
    exact_mod_cast h
  have h1 := Real.one_le_rpow realn (show 0 ≤ 1/10+τ/10 by linarith)
  have L1 := Real.one_le_rpow realn (show 0 ≤ τ/20 by linarith)
  have hplus : (H:ℝ)+1 ≤ (A+1)*(n:ℝ)^(1/10+τ/10) := by linarith only [hH,h1]
  have exactSum : 1+H+dB ≤ (1+9*B:ℝ)*((A+1)*(n:ℝ)^(1/10+τ/10))*(n:ℝ)^(τ/20) := by
    have t := tape.trans (mul_le_mul (mul_le_mul_of_nonneg_left hplus (by positivity)) hL (by positivity) (by positivity))
    have u := hplus.trans (le_mul_of_one_le_right (by positivity) L1)
    linarith only [t,u]
  refine ⟨capN,exactSum.trans ?_⟩
  calc
    _ = ((1+9*B:ℝ)*(A+1))*(n:ℝ)^(1/10+τ/10+τ/20) := by rw [Real.rpow_add pos (1/10+τ/10) (τ/20)]; ring
    _ ≤ _ := hp

end Packing.DeckGrid

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSeedParseCaps
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open Cover CoverScale TeamScales Filter Diagonal.ExternalSew

set_option maxHeartbeats 1500000 in
/-- All original metadata and every chosen terminal charge fit at the same
batch as the prewired verifier, using its true cover bounds and input volume. -/
theorem eventually_seed_actual_caps_of_parse {α τ : ℝ} (ha : 0<α) (small : α<1/1000)
    (ht : 0<τ) (tiny : τ<α/100) {C : ℕ} (factorPos : 1≤C) (growth : τ*Real.logb 2 C ≤ 2*α)
    (q degree headerFactor : ℕ) [NeZero q] :
    ∀ᶠ n : ℕ in atTop, ∀ r depth : ℕ, 1≤r →
      let V := GridHosts.tileCount q depth
      (V:ℝ) ≤ r*(n:ℝ)^(9/10:ℝ) → (r:ℝ)*(n:ℝ)^(9/10:ℝ)/factor (Fin q)<V →
      (batchVolume n r:ℝ) ≤ volume τ r n →
      let H := seedChannelWidth n r q depth
      let cap := seedBoxCapacity n r q depth degree
      let dB := seedDescriptionWidth n r q depth (headerFactor*logWidth r n) (BottomGridBank.bodyBudget cap)
      let b := width n α
      let T := epochs τ n
      let M := C^T*baseMass degree cap H b dB
      5*b*(C^T*seedPublicBase degree) ≤ TeamScales.width n (1/100) ∧ 7*M ≤ TeamScales.width n (1/5) ∧
        dB ≤ literal α n/2 ∧ ∀ fan, fan^T*V*dB ≤ teams α τ fan n*r*(literal α n/2) := by
  let β := 1/10+τ/5
  let A := seedPublicBase degree+12+810489*(11+2*degree)+(2*degree+1)+1
  have sizes := eventually_seed_stored_of_parse ht (by linarith) q degree headerFactor
  have pub := eventually_le_rounded_width (show α+2*α < 1/100 by linarith) (by norm_num)
    (by norm_num : (0:ℝ)<1) (5*seedPublicBase degree:ℝ)
  have mass := eventually_le_rounded_width (show 2*α+α+β < 1/5 by dsimp [β]; linarith)
    (by norm_num) (by norm_num : (0:ℝ)<1) (7*A:ℝ)
  have lit : 0<1-α/3 := by linarith
  have single := eventually_le_rounded_width (show β<1-α/3 by dsimp [β]; linarith) lit
    (by norm_num : (0:ℝ)<1/2) 1
  have copies := eventually_le_rounded_width (show α/2<α by linarith) ha (by norm_num : (0:ℝ)<1) 1
  have half := eventually_le_rounded_width (show 9/10+β-α/2<1-α/3 by dsimp [β]; linarith) lit
    (by norm_num : (0:ℝ)<1/4) 1
  have two := eventually_le_rounded_width (show 0<1-α/3 by linarith) lit (by norm_num : (0:ℝ)<1) 2
  filter_upwards [sizes,pub,mass,single,copies,half,two,eventually_ge_atTop 1] with n nsize np nm ns nb nh nt hn
  intro r d hr V hv large parse H cap dB b T M
  have hn' : 1≤(n:ℝ) := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans_le hn'
  have hC : 1≤(C:ℝ) := by exact_mod_cast factorPos
  have hfactor : ((C^T:ℕ):ℝ) ≤ (n:ℝ)^(2*α) := by exact_mod_cast epoch_growth_le hC hn ht.le growth
  have hb : (b:ℝ)≤(n:ℝ)^α := Nat.floor_le (by positivity)
  have one : 0<b := Nat.le_floor (by simpa using Real.one_le_rpow hn' ha.le)
  have store : 1+H+dB ≤ (n:ℝ)^β := (nsize r d hr hv large parse).2
  have tape : (dB:ℝ)≤(n:ℝ)^β := by linarith only [store,Nat.cast_nonneg (α:=ℝ) H]
  have raw := (baseMass_scale n r q d degree b dB one).2
  have data : (baseMass degree cap H b dB:ℝ) ≤ A*b*(1+H+dB) := by exact_mod_cast raw
  have htwoR : (2:ℝ)≤literal α n := by simpa only [literal,Real.rpow_zero,mul_one,one_mul] using nt
  have htwo : 2≤literal α n := by exact_mod_cast htwoR
  have hhalf : (literal α n:ℝ)/4 ≤ ((literal α n/2:ℕ):ℝ) := by
    apply (div_le_iff₀ (by norm_num)).mpr
    exact_mod_cast (show literal α n ≤ literal α n/2*4 by omega)
  have factor' : (C:ℝ)^T ≤ (n:ℝ)^(2*α) := by exact_mod_cast hfactor
  refine ⟨?_,?_,?_,?_⟩
  · apply (Nat.cast_le (α:=ℝ)).mp
    push_cast
    calc
      _ ≤ 5*(n:ℝ)^α*((n:ℝ)^(2*α)*seedPublicBase degree) := by gcongr
      _ = (5*seedPublicBase degree:ℝ)*(n:ℝ)^(α+2*α) := by rw [Real.rpow_add hn0]; ring
      _ ≤ _ := by simpa only [one_mul] using np
  · apply (Nat.cast_le (α:=ℝ)).mp
    dsimp only [M]
    push_cast
    calc
      _ ≤ 7*((n:ℝ)^(2*α)*((A:ℝ)*(n:ℝ)^α*(n:ℝ)^β)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul factor' (data.trans (mul_le_mul (mul_le_mul_of_nonneg_left hb (by positivity)) store (by positivity) (by positivity))) (by positivity) (by positivity)
      _ = (7*A:ℝ)*(n:ℝ)^(2*α+α+β) := by rw [Real.rpow_add hn0 (2*α+α) β,Real.rpow_add hn0 (2*α) α]; ring
      _ ≤ _ := by simpa only [one_mul] using nm
  · apply (Nat.le_div_iff_mul_le (by decide : 0<2)).mpr
    have fit : (n:ℝ)^β ≤ (1/2:ℝ)*literal α n := by simpa only [literal,one_mul] using ns
    exact_mod_cast (show (dB:ℝ)*2 ≤ literal α n by linarith only [tape,fit])
  · intro fan
    have ncopy : (n:ℝ)^(α/2) ≤ b := by simpa only [one_mul] using nb
    have ntail : (n:ℝ)^(9/10+β-α/2) ≤ ((literal α n/2:ℕ):ℝ) :=
      (show (n:ℝ)^(9/10+β-α/2) ≤ (literal α n:ℝ)/4 by unfold literal; linarith only [nh]).trans hhalf
    have bound : V*dB ≤ r*(b*(literal α n/2)) := by
      apply (Nat.cast_le (α:=ℝ)).mp
      push_cast
      calc
        _ ≤ ((r:ℝ)*(n:ℝ)^(9/10:ℝ))*(n:ℝ)^β := by gcongr
        _ = (r:ℝ)*((n:ℝ)^(α/2)*(n:ℝ)^(9/10+β-α/2)) := by
          rw [←Real.rpow_add hn0 (α/2) (9/10+β-α/2),show α/2+(9/10+β-α/2)=9/10+β by ring,Real.rpow_add hn0 (9/10) β]; ring
        _ ≤ _ := by gcongr
    simpa only [teams,mul_comm,mul_left_comm,mul_assoc] using Nat.mul_le_mul_left (fan^T) bound

end Packing.DeckGrid

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalJointSeedStorage
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Cover BorderVNP.Epoch Packing DeckGrid Filter TeamScales ExternalSew
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {a extra E deg Q A B j : ℕ} {s : EpochScales S a extra}

/-- This works on the common chosen stretched sequence itself. The threshold
does not request a further restriction on the stretch exponent. -/
theorem JointSchedule.eventually_seedStorage (b : JointSchedule.{u} s E deg Q A B j) (factor header : ℕ)
    (positive : 1 ≤ factor) (rate : (s.τ:ℝ)*Real.logb 2 factor ≤ 2*(s.α:ℝ)) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let d := CoverScale.initialDepth (Cube D) r n-1
      SeedStorage (Fintype.card (Cube D)) n r d (TeamScales.width n s.α) (epochs s.τ n) (S.fanIn^S.rounds) factor header s.α := by
  let q := Fintype.card (Cube D)
  let _ : NeZero q := ⟨Fintype.card_pos.ne'⟩
  have α0 : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have τ0 : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have caps := eventually_seed_actual_caps_of_parse α0 s.alpha_small τ0 s.tau_small positive rate
    q (Fintype.card (Direction q)) header
  filter_upwards [b.eventually_lengths 0,caps,eventually_ge_atTop 1] with n h room hn
  intro r d
  have hr : 1 ≤ r := stretch_one ..
  let start := CoverScale.initialDepth (Cube D) r n
  have hstart : 1 ≤ start := Nat.succ_pos _
  have hd : d+1=start := by dsimp only [d,start] at *; omega
  have tile : GridHosts.tileCount q d = CoverScale.sites (Cube D) start := by
    rw [←hd]
    simp only [q,GridHosts.tileCount,CoverScale.sites,Fintype.card_fun,Fintype.card_fin]
  have fac : CoverScale.factor (Fin q) = CoverScale.factor (Cube D) := by
    simp only [q,CoverScale.factor,Fintype.card_fun,Fintype.card_fin]
  have raw := room r d hr
  obtain ⟨sparse,expanded,individual,total⟩ := raw (tile ▸ h.cover.2.2.2.1)
    (by rw [fac,tile]; exact h.cover.2.2.1) h.parse
  have small : TeamScales.width n (1/5) ≤ n := Nat.floor_le_of_le
    ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : 1 ≤ (n:ℝ)) (by norm_num : (1/5:ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
  have bits := Nat.size_le.mp (CellMacro.Generator.size_le_logWidth n r hr)
  refine ⟨sparse,expanded,expanded.trans_lt (small.trans_lt (bits.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))),
    individual,total _⟩

/-- The geometric record propagation in every genuine terminal of the chosen plan. -/
theorem JointSchedule.eventually_geometricSeedStorage (b : JointSchedule.{u} s E deg Q A B j) (header : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let d := CoverScale.initialDepth (Cube D) r n-1
      SeedStorage (Fintype.card (Cube D)) n r d (TeamScales.width n s.α) (epochs s.τ n) (S.fanIn^S.rounds) S.recordFactor header s.α := by
  have pos := OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.SelectedSchedule.record_pos S
  have h : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  exact b.eventually_seedStorage _ _ pos ((s.rate pos (epochGrowth_bounds S extra).2.2.2.1).trans (by linarith))

/-- The genuine propagated stored-program mass fits the physical selector
and final cell addressing width on that very same processor sequence. -/
theorem JointSchedule.eventually_programSeedStorage {K : Type} [Field K]
    {e : PaidIdentity K D m} {S : SiteSchedule e} {s : EpochScales S a extra}
    (b : JointSchedule.{u} s E deg Q A B j) (header : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let d := CoverScale.initialDepth (Cube D) r n-1
      SeedStorage (Fintype.card (Cube D)) n r d (TeamScales.width n s.α) (epochs s.τ n) (S.fanIn^S.rounds) S.publicProgramFactor header s.α := by
  have pos : 0 < S.publicProgramFactor := by
    unfold SiteSchedule.publicProgramFactor SiteSchedule.bankRecordFactor Epoch.Round.epochRecordFactor
    positivity
  have alpha : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  exact b.eventually_seedStorage _ _ pos ((calibrated_program_rate S s).trans (by linarith))

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenSeedExecute
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.DeckGrid Packing.Inherited Packing.Inherited.FrozenTape Diagonal.ExternalSew
open TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar EnrichedOuter TeamScales
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2400000
set_option maxRecDepth 7500

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {n r d T copies headerFactor Q : ℕ} (plan : SeedPlan S n r d T copies headerFactor Q)
    {teams time pins link inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring teams r time pins link inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (σ : Type) [Fintype σ]

local notation "axes" => Fintype.card (Cube D)


local notation "mass" => initialMass (D:=D) n r d copies headerFactor
local notation "cap" => seedBoxCapacity n r axes d (Fintype.card (Direction axes))
local notation "dB" => seedDescriptionWidth n r axes d (headerFactor*logWidth r n) (BottomGridBank.bodyBudget cap)



omit [NeZero D] in
/-- Every scalar printed in the literal seed rows fits the same initial mass
used by the actual execution, including copies when a work range is empty. -/
theorem seedScalar_le_mass :
    FrozenTape.Seed.scalarCap n r axes d copies ≤ mass := by
  have body : 0 < BottomGridBank.bodyBudget cap := by unfold BottomGridBank.bodyBudget; positivity
  have desc : 0 < dB := by unfold seedDescriptionWidth; omega
  let H := seedChannelWidth n r axes d
  let degree := Fintype.card (Direction axes)
  have one : 1 ≤ 2*cap+dB+(2*degree+1)*H := by omega
  have b := Nat.mul_le_mul_left copies one
  rw [Nat.mul_one] at b
  have twos := Nat.mul_le_mul_left copies (show 2*cap ≤ 2*cap+dB+(2*degree+1)*H by omega)
  unfold FrozenTape.Seed.scalarCap initialMass baseMass
  change max 2 (max copies (max cap (2*copies*cap))) ≤
    seedPublicBase degree+12+810487*cap+copies*(2*cap+dB+(2*degree+1)*H)
  rw [show 2*copies*cap = copies*(2*cap) by ring]
  omega

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalFrozenSignedOperandRoom
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.FinalReports.Spare

end Packing.FinalReports.Spare

namespace Diagonal

open Filter Cover Crossing Epoch TeamScales Packing Inherited DeckGrid InheritedBank Shortening.PublicCapacity
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped Classical BorderVNP.Epoch.Cube

set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

private theorem relocated_room {n r sites mass birth coefficient : ℕ} (hn : 15 ≤ n) (hr : 1 ≤ r)
    (hs : sites ≤ r*n) (hm : mass ≤ n) (hb : birth ≤ n) (hc : coefficient ≤ n) :
    max (15*mass) sites + max (max birth (coefficient*(mass+1))) (max 1 (15*mass))+1 < 2^(60*logWidth r n) := by
  let h := 2^(logWidth r n)
  have two : 2*n*r ≤ h := by
    dsimp only [h]
    rw [public_logWidth]
    exact Nat.le_pow_clog (by decide) _
  have rn : r*n ≤ h := (show r*n≤2*n*r by nlinarith only).trans two
  have nh : n ≤ h := (Nat.le_mul_of_pos_left n hr).trans rn
  have hh : 2 ≤ h := by omega
  have H1 : 15*mass ≤ h*h := Nat.mul_le_mul (hn.trans nh) (hm.trans nh)
  have H2 : coefficient*(mass+1) ≤ h*h+h := (Nat.mul_le_mul (hc.trans nh) (Nat.add_le_add_right (hm.trans nh) 1)).trans_eq (Nat.mul_succ _ _)
  have H3 : h ≤ h*h := Nat.le_mul_of_pos_left h (by omega)
  have H4 : max (15*mass) sites ≤ h*h := max_le H1 (hs.trans (rn.trans H3))
  have H5 : max (max birth (coefficient*(mass+1))) (max 1 (15*mass)) ≤ h*h+h :=
    max_le (max_le ((hb.trans nh).trans (Nat.le_add_left _ _)) H2)
      (max_le (by omega) (H1.trans (Nat.le_add_right _ _)))
  have square : 2*h ≤ h*h := Nat.mul_le_mul_right h hh
  have cube : 2*(h*h) ≤ h*h*h := by calc
    _ ≤ h*(h*h) := Nat.mul_le_mul_right _ hh
    _ = _ := by ring
  have fourth : 2*(h*h*h) ≤ h^4 := by calc
    _ ≤ h*(h*h*h) := Nat.mul_le_mul_right _ hh
    _ = _ := by ring
  calc
    _ < h^4 := by omega
    _ = 2^(logWidth r n*4) := (pow_mul ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {a extra E deg Q A B j : ℕ} {s : EpochScales S a extra}

/-- The complete rebased address plus scalar extent fits before a particular
history, word, or team is selected. The same estimate works for every larger
serialization word used by the hardware. -/
theorem JointSchedule.eventually_frozen_operand_room (b : JointSchedule s E deg Q A B j)
    (header : ℕ) (number : e.Entry → ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let T := epochs s.τ n
      let d := CoverScale.initialDepth (Cube D) r n-1
      let copies := width n s.α
      let mass := S.publicProgramFactor^T*initialMass (D:=D) n r d copies header
      let grid := Fintype.card (Cube D)
      let birth := max 2 (max copies (seedBoxCapacity n r grid d (Fintype.card (Direction grid))))
      let coeff := (birthWordCoefficient e+8)*(BankCharges.bound e+1)*(S.populationFactor+2)
      ∀ w ≥ 60*logWidth r n,
        max (15*mass) (OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.SelectedSchedule.boundary S (d+1) T).sites + max (max birth (coeff*(mass+1))) (max 1 (15*mass))+1 < 2^w ∧
          BoxRoster.paidWordLimit e < 2^w ∧ 3 < 2^w ∧ ∀ t, number t < 2^w := by
  let coeff := (birthWordCoefficient e+8)*(BankCharges.bound e+1)*(S.populationFactor+2)
  let table := Finset.univ.sup number
  filter_upwards [b.eventually_programSeedStorage header,eventually_boundaries S s,
    eventually_ge_atTop (15+coeff+BoxRoster.paidWordLimit e+table)] with n stored rectangles hn
  intro r T d copies mass grid birth cc w hw
  have hr : 1 ≤ r := stretch_one ..
  have h15 : 15 ≤ n := by omega
  have h1 : 1 ≤ n := by omega
  have hd : d+1 = CoverScale.initialDepth (Cube D) r n := by
    have hi : 1≤CoverScale.initialDepth (Cube D) r n := Nat.succ_pos _
    dsimp only [d]; omega
  have hs : (OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.SelectedSchedule.boundary S (d+1) T).sites ≤ r*n := by
    rw [hd]
    exact (show _ ≤ (OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.SelectedSchedule.boundary S (CoverScale.initialDepth (Cube D) r n) T).volume
      (CoverScale.sites (Cube D) (CoverScale.initialDepth (Cube D) r n)) by unfold Shortening.PublicCapacity.Shape.volume; omega).trans
      ((rectangles r hr).1 T le_rfl)
  have small : TeamScales.width n (1/5) ≤ n := Nat.floor_le_of_le
    ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h1 : 1≤(n:ℝ)) (by norm_num : (1/5:ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
  have loaded : 7*mass ≤ TeamScales.width n (1/5) := stored.2.1
  have hm : mass ≤ n := (by omega : mass ≤ TeamScales.width n (1/5)).trans small
  have initial : birth ≤ initialMass (D:=D) n r d copies header := by
    apply le_trans _ (SeedPlan.seedScalar_le_mass (D:=D))
    exact max_le_max le_rfl (max_le_max le_rfl (le_max_left ..))
  have pos : 0 < S.publicProgramFactor := by
    unfold SiteSchedule.publicProgramFactor SiteSchedule.bankRecordFactor Epoch.Round.epochRecordFactor
    positivity
  have low : birth ≤ n := (initial.trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos pos))).trans hm
  have coefficient : coeff ≤ n := by omega
  have raw := relocated_room h15 hr hs hm low coefficient
  have extend := Nat.pow_le_pow_right (by decide : 0<2) hw
  have one : n < 2^w := (Nat.size_le.mp (CellMacro.Generator.size_le_logWidth n r hr)).trans_le
    (Nat.pow_le_pow_right (by decide) (by omega))
  refine ⟨raw.trans_le extend,(by omega),by omega,?_⟩
  intro t
  have bound : number t ≤ table := Finset.le_sup (s:=Finset.univ) (Finset.mem_univ t)
  omega

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalSignedProgramMass
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open Cover CoverScale TeamScales Filter Diagonal.ExternalSew

/-- Any fixed charge per physical node is absorbed by the strict exponent gap of the original parse bound. -/
theorem eventually_scaled_seed_mass {α τ : ℝ} (ha : 0<α) (small : α<1/1000)
    (ht : 0<τ) (tiny : τ<α/100) {C : ℕ} (factorPos : 1≤C) (growth : τ*Real.logb 2 C ≤ 2*α)
    (q degree headerFactor c : ℕ) [NeZero q] :
    ∀ᶠ n : ℕ in atTop, ∀ r depth : ℕ, 1≤r →
      let V := GridHosts.tileCount q depth
      (V:ℝ) ≤ r*(n:ℝ)^(9/10:ℝ) → (r:ℝ)*(n:ℝ)^(9/10:ℝ)/factor (Fin q)<V →
      (batchVolume n r:ℝ) ≤ volume τ r n →
      let H := seedChannelWidth n r q depth
      let cap := seedBoxCapacity n r q depth degree
      let dB := seedDescriptionWidth n r q depth (headerFactor*logWidth r n) (BottomGridBank.bodyBudget cap)
      let b := width n α
      let T := epochs τ n
      let M := C^T*baseMass degree cap H b dB
      c*M ≤ TeamScales.width n (1/5) := by
  let β := 1/10+τ/5
  let A := seedPublicBase degree+12+810489*(11+2*degree)+(2*degree+1)+1
  have sizes := eventually_seed_stored_of_parse ht (by linarith) q degree headerFactor
  have mass := eventually_le_rounded_width (show 2*α+α+β < 1/5 by dsimp [β]; linarith)
    (by norm_num) (by norm_num : (0:ℝ)<1) ((c:ℝ)*A)
  filter_upwards [sizes,mass,eventually_ge_atTop 1] with n nsize nm hn
  intro r d hr V hv large parse H cap dB b T M
  have hn' : 1≤(n:ℝ) := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans_le hn'
  have hC : 1≤(C:ℝ) := by exact_mod_cast factorPos
  have hfactor : ((C^T:ℕ):ℝ) ≤ (n:ℝ)^(2*α) := by exact_mod_cast epoch_growth_le hC hn ht.le growth
  have hb : (b:ℝ)≤(n:ℝ)^α := Nat.floor_le (by positivity)
  have one : 0<b := Nat.le_floor (by simpa using Real.one_le_rpow hn' ha.le)
  have store : 1+H+dB ≤ (n:ℝ)^β := (nsize r d hr hv large parse).2
  have raw := (baseMass_scale n r q d degree b dB one).2
  have data : (baseMass degree cap H b dB:ℝ) ≤ A*b*(1+H+dB) := by exact_mod_cast raw
  have factor' : (C:ℝ)^T ≤ (n:ℝ)^(2*α) := by exact_mod_cast hfactor
  apply (Nat.cast_le (α:=ℝ)).mp
  dsimp only [M]
  push_cast
  calc
    _ ≤ (c:ℝ)*((n:ℝ)^(2*α)*((A:ℝ)*(n:ℝ)^α*(n:ℝ)^β)) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact mul_le_mul factor' (data.trans (mul_le_mul (mul_le_mul_of_nonneg_left hb (by positivity)) store (by positivity) (by positivity))) (by positivity) (by positivity)
    _ = ((c:ℝ)*A:ℝ)*(n:ℝ)^(2*α+α+β) := by rw [Real.rpow_add hn0 (2*α+α) β,Real.rpow_add hn0 (2*α) α]; ring
    _ ≤ _ := by simpa only [one_mul] using nm

end Packing.DeckGrid

namespace Diagonal

open Crossing Cover BorderVNP.Epoch Packing DeckGrid Filter TeamScales ExternalSew
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped Classical BorderVNP.Epoch.Cube
open PackedHistoryCircuit.Normalized.SelectedSchedule

universe u
variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {a extra E deg Q A B j : ℕ} {s : EpochScales S a extra}

/-- One common length threshold pays all staged rows and their guards at the actual
cover level, for the prescribed replication count and true privately stored seed. -/
theorem JointSchedule.eventually_signed_program_mass (b : JointSchedule.{u} s E deg Q A B j) (header c : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let d := CoverScale.initialDepth (Cube D) r n-1
      c*(S.publicProgramFactor^epochs s.τ n*initialMass (D:=D) n r d (TeamScales.width n s.α) header) ≤
        TeamScales.width n (1/5) := by
  let q := Fintype.card (Cube D)
  let _ : NeZero q := ⟨Fintype.card_pos.ne'⟩
  have α0 : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have τ0 : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have positive : 0 < S.publicProgramFactor := by
    unfold SiteSchedule.publicProgramFactor SiteSchedule.bankRecordFactor Epoch.Round.epochRecordFactor
    positivity
  have rate : (s.τ:ℝ)*Real.logb 2 S.publicProgramFactor ≤ 2*(s.α:ℝ) := (calibrated_program_rate S s).trans (by linarith)
  have caps := eventually_scaled_seed_mass α0 s.alpha_small τ0 s.tau_small positive rate q (Fintype.card (Direction q)) header c
  filter_upwards [b.eventually_lengths 0,caps,eventually_ge_atTop 1] with n h room hn
  intro r d
  have hr : 1 ≤ r := stretch_one ..
  let start := CoverScale.initialDepth (Cube D) r n
  have hstart : 1 ≤ start := Nat.succ_pos _
  have hd : d+1=start := by dsimp only [d,start] at *; omega
  have tile : GridHosts.tileCount q d = CoverScale.sites (Cube D) start := by
    rw [←hd]
    simp only [q,GridHosts.tileCount,CoverScale.sites,Fintype.card_fun,Fintype.card_fin]
  have fac : CoverScale.factor (Fin q) = CoverScale.factor (Cube D) := by
    simp only [q,CoverScale.factor,Fintype.card_fun,Fintype.card_fin]
  have raw := room r d hr
  exact raw (tile ▸ h.cover.2.2.2.1)
    (by rw [fac,tile]; exact h.cover.2.2.1) h.parse

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalSignedReportRoom
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Cover BorderVNP.Epoch Packing TeamScales Filter
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {a extra E deg Q A B j : ℕ} {s : EpochScales S a extra}

set_option maxHeartbeats 1000000 in
/-- On the common diagonal schedule the cell uses its whole physical word
for each reported multiplicity. The genuine aggregated local storage and the
wide gadget digits fit together in the quarter-power private input. -/
theorem JointSchedule.eventually_signed_report_room (b : JointSchedule s (E+1) deg Q A B j)
    (gadgets coefficient : ℕ) (degree : E+2 ≤ deg) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let w := b.physical.word n
      let M := TeamScales.width n (1/5)
      let ext := TeamScales.width n (1/4)
      0<w ∧ w≤M ∧ M<2^w ∧ gadgets≤M+1 ∧ 3*M+gadgets*w≤ext ∧
        w≤(logWidth r n+1)^(E+2) ∧
        ∀ mass seed Z : ℕ, mass≤M → seed≤M →
          Z ≤ max seed (max (coefficient*(mass+1)) (max 1 (15*mass))) →
          3*M+Z≤4*(M+ext+1)^3 := by
  have big := eventually_le_rounded_width (show (0:ℝ)<1/5 by norm_num) (by norm_num)
    (by norm_num : (0:ℝ)<1) ((max gadgets (max coefficient 15) : ℕ):ℝ)
  have quarter := eventually_le_rounded_width (show (1:ℝ)/5<1/4 by norm_num) (by norm_num) (by norm_num : (0:ℝ)<1) (3+(gadgets:ℝ))
  filter_upwards [b.eventually_lengths 0,b.eventually_word_capacity 1 1,big,quarter,eventually_ge_atTop 1] with n h space large extent hn
  intro r w M ext
  let L := logWidth r n
  have hr : 1 ≤ r := stretch_one ..
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hL : 1 ≤ L := by
    exact (Nat.size_pos.mpr hn).trans_le (CellMacro.Generator.size_le_logWidth n r hr)
  have total : max gadgets (max coefficient 15) ≤ M := by
    exact_mod_cast (by simpa only [Real.rpow_zero,mul_one,one_mul] using large :
      ((max gadgets (max coefficient 15):ℕ):ℝ) ≤ (TeamScales.width n (1/5):ℝ))
  have formula : w=L^(E+2) := (b.sizes hn).2.2.1
  have power : w≤M := by
    apply Nat.le_floor
    calc
      (w:ℝ) = (L:ℝ)^(E+2) := by exact_mod_cast formula
      _ ≤ (L:ℝ)^deg := pow_le_pow_right₀ (by exact_mod_cast hL) degree
      _ ≤ (n:ℝ)^((s.τ:ℝ)/2000) := h.logs
      _ ≤ (n:ℝ)^(1/5:ℝ) := Real.rpow_le_rpow_of_exponent_le hn' (by linarith [s.tau_small,s.alpha_small])
  have Mle : M ≤ n := Nat.floor_le_of_le ((Real.rpow_le_rpow_of_exponent_le hn'
    (by norm_num : (1/5:ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
  have wide : M < 2^w :=
    (Mle.trans (Nat.le_succ_of_le (Nat.le_mul_of_pos_left n hr))).trans_lt (by simpa only [one_mul,pow_one] using space.2.2.1)
  have positive : 0<w := by rw [formula]; exact Nat.pow_pos hL
  refine ⟨positive,power,wide,by omega,?_,?_,?_⟩
  · have limit : (3+gadgets)*M ≤ ext := by
      exact_mod_cast (calc
        (3+(gadgets:ℝ))*(M:ℝ) ≤ (3+gadgets)*(n:ℝ)^(1/5:ℝ) :=
          mul_le_mul_of_nonneg_left (Nat.floor_le (Real.rpow_nonneg (by positivity) _)) (by positivity)
        _ ≤ (ext:ℝ) := by simpa only [one_mul] using extent)
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left gadgets power) _).trans ((by ring : 3*M+gadgets*M=(3+gadgets)*M).le.trans limit)
  · rw [formula]; exact Nat.pow_le_pow_left (Nat.le_succ L) _
  · intro mass seed Z hm hs hz
    have cf : coefficient ≤ M := by omega
    have above : 15 ≤ M := by omega
    have product := Nat.mul_le_mul cf (Nat.succ_le_succ hm)
    have fifteen := Nat.mul_le_mul above hm
    have one : 1 ≤ M*(M+1) := by nlinarith
    have sum : Z≤M*(M+1) := hz.trans (max_le (by nlinarith) (max_le product (max_le one (by nlinarith))))
    nlinarith [Nat.zero_le ext, Nat.zero_le M, Nat.zero_le (M^2*ext), Nat.zero_le (ext^2*M)]

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalSignedReceivedScale
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Cover BorderVNP.Epoch Packing Packing.DeckGrid Packing.Inherited Packing.PhysicalEpochs TeamScales Filter
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {a extra E deg Q A B j : ℕ} {s : EpochScales S a extra}

set_option maxHeartbeats 1000000 in
/-- The physical word width, private checker, actual tilted grid and shared
subtotal layout work at one length threshold before any chart or wire assignment. -/
theorem JointSchedule.eventually_signed_received_scale (b : JointSchedule s (E+1) deg Q A B j)
    (header gadgets : ℕ) (large : E+2 ≤ deg) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let d := CoverScale.initialDepth (Cube D) r n-1
      let axes := Fintype.card (Cube D)
      let K₀ := seedBoxCapacity n r axes d (Fintype.card (Direction axes))
      let copies := TeamScales.width n s.α
      let mass := S.publicProgramFactor^epochs s.τ n*initialMass (D:=D) n r d copies header
      let C₀ := (birthWordCoefficient e+8)*(BankCharges.bound e+1)*(S.populationFactor+2)
      SignedReceivedScale (TeamScales.width n (1/5)) (TeamScales.width n (1/4)) (b.physical.word n) gadgets
        mass (max (tableLimit e) (max 8 K₀)) (signedMarkedLimit copies K₀ C₀ mass) ((logWidth r n+1)^(E+2)) := by
  let C₀ := (birthWordCoefficient e+8)*(BankCharges.bound e+1)*(S.populationFactor+2)
  let g := max gadgets (max 8 (tableLimit e))
  filter_upwards [b.eventually_signed_program_mass header 1042,b.eventually_signed_report_room g C₀ large] with n charge room
  intro r d axes K₀ copies mass C
  let M := TeamScales.width n (1/5)
  let ext := TeamScales.width n (1/4)
  let w := b.physical.word n
  have hm : mass≤M := (Nat.le_mul_of_pos_left _ (by decide : 0<1042)).trans charge
  have positive : 0 < S.publicProgramFactor := by
    unfold SiteSchedule.publicProgramFactor SiteSchedule.bankRecordFactor Epoch.Round.epochRecordFactor
    positivity
  have init : initialMass (D:=D) n r d copies header ≤ mass := Nat.le_mul_of_pos_left _ (Nat.pow_pos positive)
  have seed := SeedPlan.seedScalar_le_mass (D:=D) (n:=n) (r:=r) (d:=d) (copies:=copies) (headerFactor:=header)
  change max 2 (max copies (max K₀ (2*copies*K₀))) ≤ _ at seed
  have src : max 2 (max copies K₀) ≤ M :=
    (max_le_max_left _ (max_le_max_left _ (le_max_left ..))).trans (seed.trans (init.trans hm))
  obtain ⟨hw,word,digit,fit,space,digits,marked⟩ := room
  have gadgetsFit : gadgets≤g := le_max_left ..
  have columns : max 8 (tableLimit e) ≤ g := le_max_right ..
  refine ⟨charge,hw,word,digit,gadgetsFit.trans fit,?_,digits,?_,?_⟩
  · exact (Nat.add_le_add_left (Nat.mul_le_mul_right w gadgetsFit) _).trans space
  · exact marked mass (max 2 (max copies K₀)) (signedMarkedLimit copies K₀ C mass) hm src le_rfl
  · change max (tableLimit e) (max 8 K₀) ≤ 4*(M+ext+1)^3
    have basis : M+1 ≤ 4*(M+ext+1)^3 := by nlinarith [Nat.zero_le (M^2*ext),Nat.zero_le (M*ext^2)]
    omega

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalSignedDescriptionFits
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse GridBoxes GridPlacement BottomGridBank BottomReports Inherited InheritedBank Cover TeamContraction
open Diagonal.CellEntries Diagonal.ExternalSew ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped BigOperators Classical
variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

open TeamScales

variable (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {s m p qe qa : ℕ} (siteID : (W.routedFine position).Site ↪ Fin s) (edgeID : (W.routedFine position).Edge ↪ Fin m)
    (portID : (Fin r × Fin (publicWidth G)) ↪ Fin p) (channelID : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groupID : Fin (GridHosts.tileCount q depth) ↪ Fin qa) (c : Fin q → Deck (depth+2))

end Packing.DeckGrid.WiredWitness

namespace Diagonal

open Filter Cover Epoch Crossing Packing Inherited DeckGrid TeamScales Shortening.PublicCapacity
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {a extra E deg Q A B j : ℕ} {s : EpochScales S a extra}

/-- The very seed description used in the reserved packet satisfies the
bound needed by the header decoder at every later field and layout. -/
theorem JointSchedule.eventually_signed_description_fit (b : JointSchedule s E deg Q A B j) (factor : ℕ) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      let d := CoverScale.initialDepth (Cube D) r n-1
      let axes := Fintype.card (Cube D)
      seedDescriptionWidth n r axes d (factor*logWidth r n)
        (BottomGridBank.bodyBudget (seedBoxCapacity n r axes d (Fintype.card (Direction axes)))) ≤ n := by
  filter_upwards [b.eventually_programSeedStorage factor,eventually_ge_atTop 1] with n store hn
  have alpha : 0 ≤ (s.α : ℝ) := by exact_mod_cast s.alpha_pos.le
  have fits : literal s.α n ≤ n := Nat.floor_le_of_le
    ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : 1≤(n:ℝ)) (by linarith : 1-(s.α:ℝ)/3≤1)).trans_eq (Real.rpow_one _))
  exact store.2.2.2.1.trans ((Nat.div_le_self _ _).trans fits)

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalSignedOriginalBankCapacity
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Cover Epoch TeamScales Packing DeckGrid Inherited Filter ExternalSew
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {a extra E deg Q A B j : ℕ} {s : EpochScales S a extra}

/-- The actual stride pays for the supplied lanes, the signed report gap and
all one-copy original descriptions. The estimate is uniform over the later
choice of owner map, so also applies to the specific reached cells. -/
theorem JointSchedule.eventually_signed_original_bank (b : JointSchedule s E deg Q A B j) (header : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let d := CoverScale.initialDepth (Cube D) r n-1
      let T := epochs s.τ n
      let axes := Fintype.card (Cube D)
      let tiles := GridHosts.tileCount axes d
      let J := (epochCopies S)^T*tiles
      let B₀ := initialMass (D:=D) n r d (width n s.α) header
      let cap := 15*(S.publicProgramFactor^T*B₀)
      let bytes := seedDescriptionWidth n r axes d (header*logWidth r n)
        (BottomGridBank.bodyBudget (seedBoxCapacity n r axes d (Fintype.card (Direction axes))))
      ∀ {C : ℕ} (owner : Fin J → Fin C) (c : Fin C) (gap supplied : ℕ),
        gap ≤ n^2 → supplied ≤ cap →
          supplied+gap+(∑ j, if owner j=c then bytes else 0) ≤ 3*(r*n)^2+1 := by
  filter_upwards [b.eventually_programSeedStorage header,b.eventually_lengths 0,eventually_ge_atTop 15] with n stored geom hn
  intro r d T axes tiles J B₀ cap bytes C owner c gap supplied hg hsup
  have pos : 1≤n := by omega
  have hr : 1≤r := stretch_one ..
  have rn : n≤r*n := Nat.le_mul_of_pos_left n hr
  have exponent : 2*(s.α:ℝ)≤1 := by linarith [s.alpha_small]
  have num : b.physical.teamsPred n+1 ≤ n := by
    exact_mod_cast geom.teams.2.trans ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast pos) exponent).trans_eq (Real.rpow_one _))
  have teams : width n s.α * (epochCopies S)^T ≤ n := by
    rw [(b.sizes pos).1] at num
    exact num
  have hn1 : 1≤(n:ℝ) := by exact_mod_cast pos
  have one : TeamScales.width n (1/5:ℝ) ≤ n := Nat.floor_le_of_le
    ((Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (1/5:ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
  have alpha : 0≤(s.α:ℝ) := by exact_mod_cast s.alpha_pos.le
  have ls : literal s.α n ≤ n := Nat.floor_le_of_le
    ((Real.rpow_le_rpow_of_exponent_le hn1 (by linarith : 1-(s.α:ℝ)/3 ≤ 1)).trans_eq (Real.rpow_one _))
  have paid : J*bytes ≤ width n s.α*(epochCopies S)^T*r*(literal s.α n/2) := stored.2.2.2.2
  have tot : J*bytes ≤ (r*n)^2 := by
    calc
      _ ≤ n*r*n := paid.trans (Nat.mul_le_mul (Nat.mul_le_mul_right r teams) ((Nat.div_le_self _ _).trans ls))
      _ ≤ _ := by rw [Nat.mul_comm n r,pow_two]; exact Nat.mul_le_mul_left _ rn
  have upto : (∑ j, if owner j=c then bytes else 0) ≤ J*bytes := by
    calc
      _ ≤ ∑ _ : Fin J, bytes := Finset.sum_le_sum fun i _ => by split <;> simp
      _ = J*bytes := by simp
  have measured : 7*(S.publicProgramFactor^T*B₀) ≤ TeamScales.width n (1/5:ℝ) := stored.2.1
  have bb : S.publicProgramFactor^T*B₀ ≤ n := by omega
  have leak : supplied ≤ (r*n)^2 := hsup.trans <| (Nat.mul_le_mul (hn.trans rn) (bb.trans rn)).trans_eq (pow_two _).symm
  exact (Nat.add_le_add (Nat.add_le_add leak (hg.trans (Nat.pow_le_pow_left rn 2))) (upto.trans tot)).trans (by omega)

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalSignedBundleSortRoom
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Cover Epoch TeamScales Packing DeckGrid Inherited Filter ExternalSew
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped Classical BorderVNP.Epoch.Cube
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

private theorem padded_scans {J desc h cells : ℕ} (hh : 64≤h) (volume : J*desc ≤ 3*h^2+1)
    (positive : 1≤desc) (short : desc ≤ h) (small : cells ≤ h) :
    2^Nat.clog 2 J*desc < h^3 ∧ 2^Nat.clog 2 (cells+6*J+cells) ≤ h^3 := by
  have size : J ≤ J*desc := Nat.le_mul_of_pos_right _ positive
  have sq : h ≤ h^2 := (Nat.le_mul_of_pos_left h (by omega)).trans_eq (pow_two _).symm
  have cube : 64*h^2 ≤ h^3 := (Nat.mul_le_mul_right _ hh).trans_eq (by ring)
  have cost := Nat.mul_le_mul_right desc (CellPacketGeometry.LiveWords.pow_clog_le J)
  rw [show 2*(J+1)*desc=2*(J*desc)+2*desc by ring] at cost
  have pad := CellPacketGeometry.LiveWords.pow_clog_le (cells+6*J+cells)
  omega

private theorem birth_le_field {siteMass storage birth other room : ℕ}
    (h : max (15*siteMass) storage + max (max birth other) (max 1 (15*siteMass))+1 < room) :
    birth < room := by omega

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {a extra E deg Q A B j : ℕ} {s : EpochScales S a extra}

/-- Header constituent widths, original-description scan, and the padded
sort of six fields plus two markers for every real cell all fit the very
same native word as the signed packet. -/
theorem JointSchedule.eventually_signed_bundle_sort_room (b : JointSchedule s E deg Q A B j) (header : ℕ) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      let T := epochs s.τ n
      let d := CoverScale.initialDepth (Cube D) r n-1
      let axes := Fintype.card (Cube D)
      let J := (epochCopies S)^T*GridHosts.tileCount axes d
      let copies := width n s.α
      let cap := seedBoxCapacity n r axes d (Fintype.card (Direction axes))
      let desc := seedDescriptionWidth n r axes d (header*logWidth r n) (BottomGridBank.bodyBudget cap)
      ∀ w ≥ 60*logWidth r n, ∀ cells ≤ r*n,
        copies < 2^w ∧ cap < 2^w ∧ desc < 2^w ∧ 2^Nat.clog 2 J*desc < 2^w ∧
          cells < 2^(60*logWidth r n) ∧ 2^Nat.clog 2 (cells+6*J+cells) ≤ 2^w := by
  filter_upwards [b.eventually_signed_original_bank header,b.eventually_signed_description_fit header,
    b.eventually_frozen_operand_room header (fun _ => 0),eventually_ge_atTop 64] with n charges length operands hn
  intro r T d axes J copies cap desc w hw cells hc
  let H := logWidth r n
  let h := 2^H
  have hr := stretch_one b.ρ n
  have rn : r*n ≤ h := by
    have pos : 2*r*n ≤ 2^H := by
      rw [show 2*r*n = 2*n*r by ring]
      dsimp only [H]
      rw [Shortening.PublicCapacity.public_logWidth]
      exact Nat.le_pow_clog (by decide) _
    have le : r*n ≤ 2*r*n := by nlinarith only
    exact le.trans pos
  have nh : n≤h := (Nat.le_mul_of_pos_left _ hr).trans rn
  have digits := operands w hw
  have low : max 2 (max copies cap) < 2^w := birth_le_field digits.1
  have charged := charges (fun _ : Fin J => (0 : Fin 1)) 0 0 0 (Nat.zero_le _) (Nat.zero_le _)
  change 0+0+(∑ _ : Fin J, if (0 : Fin 1)=0 then desc else 0) ≤ 3*(r*n)^2+1 at charged
  have raw : J*desc ≤ 3*(r*n)^2+1 := by
    simpa only [ite_true,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,Nat.zero_add] using charged
  have bigger : 3*(r*n)^2+1 ≤ 3*h^2+1 := Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left rn 2)) 1
  have lib : 0 < BottomGridBank.bodyBudget cap := by
    unfold BottomGridBank.bodyBudget
    exact Nat.mul_pos (by omega) (by omega)
  have positive : 0<desc := lib.trans_le ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
  have fits := padded_scans (hn.trans nh) (raw.trans bigger) positive (length.trans nh) (hc.trans rn)
  have Hpos : 1≤H := (GeometryAdviceRate.indexWidths hr (by omega : 1≤n)).1
  have power : h^3 ≤ 2^(60*H) := (pow_mul 2 H 3).symm.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have farther : 2^(60*H) ≤ 2^w := Nat.pow_le_pow_right (by decide) hw
  have up : h < 2^(60*H) := Nat.pow_lt_pow_right (by decide : 1<2) (by omega)
  exact ⟨by omega,by omega,(length.trans nh).trans_lt (up.trans_le farther),
    fits.1.trans_le (power.trans farther),(hc.trans rn).trans_lt up,fits.2.trans (power.trans farther)⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISAScheduleClockWindows
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open TeamScales Filter

/-- All five finite phase allowances of any one physical layout fit the
same five integer windows. The hypotheses bound the inputs, loops and
physical field counts and apply unchanged on other accepted layouts. -/
theorem phaseCharges_le_uniform {r R X P L K fixed F H : ℕ}
    {core geometry V entries cells bundles output desc decl cables U w words powers rectangle reader : ℕ}
    (publicPos : 1 ≤ P) (coreFit : core ≤ 2048*(X+(R+1)^3+2*P+r+1))
    (geometryFit : geometry ≤ P) (reserve : R*V ≤ P) (privateRows : entries ≤ R*V)
    (cellFit : cells ≤ output) (bundlesFit : bundles ≤ output) (outFit : output ≤ P)
    (descFit : desc ≤ P) (declFit : decl ≤ K*L) (cableFit : 82*cables ≤ 4*P)
    (cubeFit : U ≤ 2*L) (wordFit : (w+1)*words ≤ P) (exteriorFit : (w+1)*X ≤ 2*L)
    (powerFit : powers ≤ L) (rectFit : rectangle ≤ r) (readerFit : reader ≤ r) :
    let c := phaseCharges core geometry fixed R V entries cells bundles desc decl cables U F H w words powers X rectangle reader
    let u := uniformWindows r R X P L K fixed F H
    c.core ≤ u.core ∧ c.before ≤ u.before ∧ c.argumentsCalls ≤ u.argumentsCalls ∧ c.finish ≤ u.finish ∧ c.reader ≤ u.reader := by
  dsimp only [phaseCharges,uniformWindows]
  have h := directoryWork_le privateRows cellFit bundlesFit
  have split : directoryWork R V entries cells bundles =
      beforeDirectory R V entries+argumentDirectory cells bundles := by
    unfold directoryWork beforeDirectory argumentDirectory
    omega
  rw [split] at h
  have dir : beforeDirectory R V entries+argumentDirectory cells bundles ≤ 3072*P := by omega
  have base : words ≤ P := (show words ≤ (w+1)*words from Nat.le_mul_of_pos_left _ (by omega)).trans wordFit
  have const := Nat.le_mul_of_pos_right fixed publicPos
  have f := Nat.mul_le_mul_left F cubeFit
  have h' := Nat.mul_le_mul_left H cubeFit
  have ff : F*(2*L) = 2*F*L := by ring
  have hh : H*(2*L) = 2*H*L := by ring
  rw [ff] at f
  rw [hh] at h'
  unfold cellWork
  simp only [Nat.add_mul,Nat.mul_assoc,one_mul] at wordFit exteriorFit f h' ⊢
  omega

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISAScheduleClockSourceWindows
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open BorderVNP.Cube TeamScales Filter VPVNP CellPacketGeometry

private theorem nat_le_ceiling {j : ℕ} {x : ℝ} (h : (j:ℝ) ≤ x) : j ≤ ⌈x⌉₊ :=
  (Nat.cast_le (α:=ℝ)).mp (h.trans (Nat.le_ceil x))

private theorem nat_le_multiple_ceiling {j K : ℕ} {x : ℝ} (h : (j:ℝ) ≤ K*x) : j ≤ K*⌈x⌉₊ := by
  have b := h.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil x) (Nat.cast_nonneg K))
  exact_mod_cast b

/-- Compare all five actual phase charges with the length-only windows. The
public subtotal words and output rows are measured separately, so this also
covers the signed scanner's sparse report payload. -/
theorem eventually_measuredSourceWindows {α ξ τ : ℝ} (hα : 0 < α) (hτ : 0 ≤ τ) (hξ : ξ ≤ 1)
    (a D bits B C fixed F H : ℕ) (small : α*a < 1/10^6) (alphaCap : α ≤ 1/1000)
    (hD : 1 ≤ D) (G K : ℕ) (hG : 1 ≤ G) (hK : 1 ≤ K)
    (growth : τ*Real.logb 2 G ≤ α/10) (fan : τ*Real.logb 2 K ≤ α) :
    ∀ᶠ n : ℕ in atTop, ∀ (r R V z w words k u o b entries cells bundles core powers rectangle reader : ℕ)
      (l : LabelIndex.Layout) (m : ℕ → ℕ) (g : GroupWeights.Layout) (t : TeamNative.Layout) (header : HeaderDecode.Layout),
      let M := max (G^epochs τ n) (teams α τ K n)
      let Z := Routing.labelCount a α n
      let X := exterior ξ r n
      let P := publicWork a α r n R
      let L := localWork a D α ξ r n R
      let geo := GeometryAdviceRate.ticks k u o b w
      let source := phaseCharges core geo fixed R V entries cells bundles (descriptorTicks l m z a g t)
        (declarationTicks header (a-1) bits) l.cableCount (Z^2+X+1) F H w words powers X rectangle reader
      let windows := uniformWindows r R X ⌈P⌉₊ ⌈L⌉₊ (512*(a+bits+1)) fixed F H
      1 ≤ r → 1 ≤ R → R ≤ M → (V:ℝ) ≤ C*r*(n:ℝ)^(9/10:ℝ) →
      1+l.cells+l.cableCount+l.deliveryCount ≤ B*(V+1)*(M+1) → l.labels=Z → l.labels=z+1 →
      g.cells=l.cells → t.groups=g.groups → t.r+1 ≤ g.groups → g.groups ≤ l.labels →
      header.d=g.groups → header.a=a → header.cw ≤ w → header.rw ≤ w → w ≤ logWidth r n^D →
      (w+1)*words ≤ ⌈P⌉₊ → o ≤ ⌈P⌉₊ → (geo:ℝ) ≤ P →
      entries ≤ R*V → cells ≤ o → bundles ≤ o → powers ≤ r*logWidth r n → rectangle+reader ≤ r →
      core ≤ 2048*(X+(R+1)^3+(l.deliveryCount+g.groups.choose 2)+r+1) →
      source.core ≤ windows.core ∧ source.before ≤ windows.before ∧ source.argumentsCalls ≤ windows.argumentsCalls ∧
        source.finish ≤ windows.finish ∧ source.reader ≤ windows.reader := by
  filter_upwards [eventually_scheduleTicks (ξ:=ξ) hα a bits B C D small,
    MeanChoice.eventually_scanEnvelope hα a small 1 C,eventually_ge_atTop 1] with n rate grid hn
  intro r R V z w words k u o b entries cells bundles core powers rectangle reader l m g t header M Z X P L geo source windows
    hr hR RM Vcap rows ZZ hz cellsN groups team groupCount dEq axes cw rw word wordCharge out geom privateRows cellFit bundlesFit
    slots both coreCap
  have MCap := LabelIndex.multiplicity_le hn hτ alphaCap hG hK growth fan
  obtain ⟨desc,decl⟩ := rate r R V M z w l m g t header hr hR Vcap MCap rows ZZ hz cellsN groups team groupCount dEq axes cw rw word
  have descP := nat_le_ceiling desc
  change descriptorTicks l m z a g t ≤ ⌈P⌉₊ at descP
  have npos : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have rpos : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have Rpos : 1 ≤ (R:ℝ) := by exact_mod_cast hR
  have baseP : (r:ℝ)*(n:ℝ)^(19/20:ℝ) ≤ P := le_add_of_nonneg_right (by positivity)
  have oneP : 1 ≤ ⌈P⌉₊ := by
    apply nat_le_ceiling
    rw [Nat.cast_one]
    exact (one_le_mul_of_one_le_of_one_le rpos (Real.one_le_rpow npos (by norm_num : 0≤(19/20:ℝ)))).trans baseP
  have rv : R*V ≤ MeanChoice.scanEnvelope 1 V M Z := by
    have h := Nat.mul_le_mul (RM.trans (Nat.le_succ M)) (Nat.le_succ V)
    simp only [MeanChoice.scanEnvelope,one_mul]
    rw [Nat.mul_comm (V+1)]
    exact h.trans (Nat.le_mul_of_pos_right _ (pow_pos (Nat.zero_lt_succ _) _))
  have rvP := nat_le_ceiling (((Nat.cast_le (α:=ℝ)).mpr rv).trans ((grid r V M hr Vcap MCap).le.trans
    (by norm_num1; exact baseP)))
  have gP := nat_le_ceiling geom
  have tableP : l.labels^2 ≤ ⌈P⌉₊ := by
    have a₀ : (Z:ℝ) ≤ (Z:ℝ)+R := le_add_of_nonneg_right (Nat.cast_nonneg _)
    have a₁ := (pow_le_pow_left₀ (Nat.cast_nonneg _) a₀ 2).trans
      (pow_le_pow_right₀ (show 1≤(Z:ℝ)+R by linarith [Nat.cast_nonneg (α:=ℝ) Z]) (by decide : 2≤10))
    rw [ZZ]
    apply nat_le_ceiling
    push_cast
    exact a₁.trans (le_add_of_nonneg_left (by positivity))
  have data : l.deliveryCount ≤ descriptorTicks l m z a g t := by
    unfold descriptorTicks; change _ ≤ _+(41+l.deliveryCount*43+5)+_; omega
  have shared : g.groups.choose 2 ≤ l.labels^2 := by
    rw [Nat.choose_two_right,pow_two]
    exact (Nat.div_le_self ..).trans (Nat.mul_le_mul groupCount ((Nat.sub_le ..).trans groupCount))
  have capCore : core ≤ 2048*(X+(R+1)^3+2*⌈P⌉₊+r+1) := by
    have dat := data.trans descP
    have sh := shared.trans tableP
    omega
  have cU : Z^2+X+1 ≤ 2*⌈L⌉₊ := by
    apply nat_le_multiple_ceiling
    push_cast
    exact cubeUnits_le_localWork (a:=a) (D:=D) (α:=α) (ξ:=ξ) hn hr hR
  let Q := logWidth r n^D
  have qw : 1 ≤ Q := Nat.one_le_pow _ _ (GeometryAdviceRate.indexWidths hr hn).1
  have XQ : X*Q ≤ ⌈L⌉₊ := by
    apply nat_le_ceiling
    dsimp only [Q,L,localWork,X]
    push_cast
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  have xword : (w+1)*X ≤ 2*⌈L⌉₊ := by
    have bound : w+1 ≤ 2*Q := by change w ≤ Q at word; omega
    calc
      _ ≤ (2*Q)*X := Nat.mul_le_mul_right _ bound
      _ = 2*(X*Q) := by ring
      _ ≤ _ := Nat.mul_le_mul_left 2 XQ
  have logQ : logWidth r n ≤ Q := by
    simpa only [pow_one] using Nat.pow_le_pow_right (GeometryAdviceRate.indexWidths hr hn).1 hD
  have rX : r ≤ X := Nat.le_mul_of_pos_right _ (Nat.le_floor (by simpa using Real.one_le_rpow npos (sub_nonneg.mpr hξ)))
  exact phaseCharges_le_uniform oneP capCore gP rvP privateRows cellFit bundlesFit out descP
    (nat_le_multiple_ceiling decl) ((cableSweep_le ..).trans (Nat.mul_le_mul_left 4 descP)) cU wordCharge
    xword (slots.trans ((Nat.mul_le_mul rX logQ).trans XQ)) (by omega) (by omega)

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalSignedSewnCellLoads
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch Shortening Shortening.Adaptive Packing PhysicalEpochs DeckGrid
open Diagonal Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace TeamContraction TeamScales EnrichedOuter
open ParseBatch ParseBatchVerifier Prewire VPVNP Shortening.PreparedBins
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : PackedHistoryCircuit.Normalized.SiteSchedule e}
    {n r d T copies headerFactor Q R : ℕ} (plan : SeedPlan S n r d T copies headerFactor Q)

local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d
local notation "g₀" => GridHosts.inputBlockWidth r n axes d



local notation "degree" => Fintype.card (DeckGrid.Direction axes)
local notation "cap" => seedBoxCapacity n r axes d degree
local notation "dB" => seedDescriptionWidth n r axes d (headerFactor*logWidth r n) (BottomGridBank.bodyBudget cap)

/-- The two numerical bounds on the common batch apply to the actual initialized wired
program, its own private descriptors and the terminal obtained from that same word assignment. -/
theorem sewnCellLoads_of_seedStorage {α : ℝ} (count : (fan S)^T*copies = R+1) (ell : ℕ)
    (positive : 0 < g₀) (small : g₀ ≤ ell)
    (storage : SeedStorage axes n r d copies T (fan S) S.recordFactor headerFactor α) :
    plan.SewnCellLoads count ell := by
  intro t pins inner Edge finite G order pos g len state W tag ns ne np sites edges ports table words ready
    bottom M q tile output data records sewn load
  let channels := (groupedGridRows G axes d order pos copies).edge
  let groups := (Equiv.refl (Fin tiles)).toEmbedding
  let coord := GridShape.coordinate (d := d+1) (factorEnum D).symm
  exact enrichedSewn_seedThresholds G axes d order pos count M bottom rfl W tag sites edges ports
    channels groups dB coord (Boundary.seed_origin S G d order pos copies table) positive small
    storage.1 storage.2.1 q tile

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

namespace Diagonal

open Crossing Cover BorderVNP.Epoch Shortening Packing DeckGrid TeamScales Filter ExternalSew
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule EnrichedOuter
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : PackedHistoryCircuit.Normalized.SiteSchedule e}
    {a extra E deg Q A B j : ℕ} {s : EpochScales S a extra}

/-- The row-major team enumeration and the occupied exterior blocks of the
selected grid fit the very same physical link for every later wiring. -/
theorem JointSchedule.eventually_signed_grid (b : JointSchedule.{u} s E deg Q A B j) :
    ∀ᶠ n : ℕ in atTop,
    let r := stretch b.ρ n
    let d := CoverScale.initialDepth (Cube D) r n-1
    let T := epochs s.τ n
    let copies := TeamScales.width n s.α
    let R := b.physical.teamsPred n
    (fan S)^T*copies = R+1 ∧ 0 < GridHosts.inputBlockWidth r n (Fintype.card (Cube D)) d ∧
      GridHosts.inputBlockWidth r n (Fintype.card (Cube D)) d ≤ b.physical.link n := by
  have hα : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have hτ : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have fields := eventually_block_fields (Cube D) hα s.alpha_small hτ.le s.tau_small (epochCopies_pos S) s.copy_rate
  filter_upwards [fields,eventually_ge_atTop 1] with n bounds hn
  intro r d T copies R
  have hr : 1 ≤ r := stretch_one ..
  have count : (fan S)^T*copies = R+1 := (Nat.mul_comm ..).trans (b.sizes hn).1.symm
  have hd : d+1 = CoverScale.initialDepth (Cube D) r n := by
    have pos : 1 ≤ CoverScale.initialDepth (Cube D) r n := Nat.succ_pos _
    dsimp only [d]
    omega
  have tile : GridHosts.tileCount (Fintype.card (Cube D)) d = CoverScale.sites (Cube D) (CoverScale.initialDepth (Cube D) r n) := by
    rw [←hd]
    simp only [GridHosts.tileCount,CoverScale.sites,Fintype.card_fun,Fintype.card_fin]
  have fit := bounds r hr (r*n) (Nat.mul_pos hr hn) le_rfl
  rw [←tile] at fit
  exact ⟨count,fit.1,fit.2.2.2⟩

/-- On the same stretched processor sequence and selected depth, the word-block bounds
and both sewn record thresholds hold before the private witness or branch is chosen. -/
theorem JointSchedule.eventually_signedSewnCellLoads (b : JointSchedule.{u} s E deg Q A B j) (header : ℕ) :
    ∀ᶠ n : ℕ in atTop,
    let r := stretch b.ρ n
    let d := CoverScale.initialDepth (Cube D) r n-1
    let T := epochs s.τ n
    let copies := TeamScales.width n s.α
    let R := b.physical.teamsPred n
    ∀ work : ℕ, ∀ plan : SeedPlan S n r d T copies header work,
      ∃ count : (fan S)^T*copies = R+1, plan.SewnCellLoads count (b.physical.link n) := by
  filter_upwards [b.eventually_geometricSeedStorage header,b.eventually_signed_grid] with n store grid
  intro r d T copies R work plan
  exact ⟨grid.1,plan.sewnCellLoads_of_seedStorage grid.1 _ grid.2.1 grid.2.2 store⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalSupportedPostRate
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing Branch Cover TeamScales PackedHistoryCircuit.Normalized VPVNP
open scoped Classical

variable {F : Type} [Field F] {D m : ℕ} [NeZero D] {G : PaidIdentity F D m}
    {ι : Type} [Fintype ι] {aux : ι → F} {q : ℕ}
    {S : SiteSchedule G} {a extra E d Q A B j : ℕ} {s : EpochScales S a extra}

/-- A single length threshold pays both the allocator's actual rectangular
team/coordinate/word scan and the native residue reader including its guard.
The size bound on the reader precedes all choices of common field and chart. -/
theorem JointSchedule.eventually_signed_post_rectangle (b : JointSchedule s (E+1) d Q A B j)
    (f : ℕ → ℕ) (hf : PolynomiallyBounded f) (c k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ l, n=l+1 →
      let r := stretch b.ρ n
      let teams := b.physical.teamsPred n+1
      let w := b.physical.word n
      let T := f (adviceScale b.σ b.ρ n)
      ∀ {size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
        {common : CommonField G aux q l size ord} (chart : AdvisedBranch common)
        [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
        (reader : ChosenReader chart teams r w w w (T+6)), reader.charge ≤ c*(T+1)^k →
          let dim := pairedTableParameters (l+1) size+Fintype.card (G.Entry ⊕ ι)
          512*(teams+1)*(dim+1)*(w+1)+(7+reader.charge) ≤ r := by
  filter_upwards [b.physical.eventually_nativePackets (G:=G) (aux:=aux) (q:=q) f hf c k 4096,
    b.eventually_word_capacity 1 1] with n packets words
  intro l eqn
  subst n
  intro r teams w T size ord common chart prime alg reader bound dim
  have teamPos : 0<teams := Nat.succ_pos _
  have wordPos : 0<w := by
    have room : 1*(r*(l+1)+1)^1 < 2^w := words.2.2.1
    by_contra! no
    rw [show w=0 by omega] at room
    simp at room
  have pPos : 0 < pairedTableParameters (l+1) size := by
    apply Fintype.card_pos_iff.mpr
    exact ⟨Sum.inl (0,⟨0,by omega⟩)⟩
  have dimPos : 0<dim := pPos.trans_le (Nat.le_add_right ..)
  have paid := packets chart reader bound 0 0 0 0 0 (fun _ => 0)
  change 4096*(_+_+reader.charge+1+teams*(dim*w)) < r at paid
  have scaled : 512*(teams+1)*(dim+1)*(w+1) ≤ 4096*(teams*(dim*w)) := by
    calc
      _ ≤ 512*(2*teams)*(2*dim)*(2*w) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 512 (by omega)) (by omega)) (by omega)
      _ = _ := by ring
  omega

open RoutingISA RoutingISA.SignedTaskArena RoutingISA.CubeArena
open PackedHistoryCircuit.Normalized.SelectedSchedule

/-- Both post-call budgets on the very signed arena used in the chosen startup.
Its exponent digits, parameter entries and gadget axes come from the same
field chart and reader as the real header. -/
theorem JointSchedule.eventually_startup_post_rates {K : Type*} [Field K] (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule s (E+1) d Q A B j)
    (f : ℕ → ℕ) (hf : PolynomiallyBounded f) (c k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ l, n=l+1 →
      let r := stretch b.ρ n
      let teams := b.physical.teamsPred n+1
      let w := b.physical.word n
      let T := f (adviceScale b.σ b.ρ n)
      let expBits := Nat.clog 2 (r*(2*l+1)+1)
      ∀ {size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
        {common : CommonField G aux q l size ord} (chart : AdvisedBranch common)
        [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
        (reader : ChosenReader chart teams r w w w (T+6)), reader.charge ≤ c*(T+1)^k →
        ∀ base traffic cells cables candidates profile bundles marked header body : ℕ,
        let sizes := selectedSizes base (BorderVNP.Cube.alphabet s.α n) traffic cells cables candidates teams r n profile
        let a₀ := sizes.selected cube.pred cube.b cube.h cube.copies cube.width
        ∀ id (geometry : GeometryDirectories),
        let params := physicalParameters a₀ geometry n bundles marked (pairedTableParameters (l+1) size) expBits
          (Fintype.card (G.Entry ⊕ ι)) w header body
        let ar : SignedTaskArena.Layout := ⟨a₀,id,params⟩
        ar.cube.teams*(ar.p.parameters*expBits) ≤ r ∧
          512*(ar.cube.teams+1)*(ar.dim+1)*(w+1)+(7+reader.charge) ≤ r := by
  filter_upwards [b.eventually_signed_post_rectangle (G:=G) (aux:=aux) (q:=q) f hf c k,
    b.eventually_reader_physical_room (G:=G) (aux:=aux) (q:=q) f hf c k] with n rectangle slots
  intro l hn r teams w T expBits size ord common chart fact alg reader charged
    base traffic cells cables candidates profile bundles marked header body sizes a₀ id geometry params ar
  exact ⟨(slots l hn chart reader charged).2.2.le,rectangle l hn chart reader charged⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalSelectedScheduleCounts
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Cover Crossing Packing TeamScales Shortening Shortening.PublicCapacity
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {F : Type} [Field F] {e : PaidIdentity F D m}
    {S : PackedHistoryCircuit.Normalized.SiteSchedule e} {extra a E dlog Q A B j : ℕ} {s : EpochScales S a extra}

/-- Count the real terminal cells, padded internal and external cable slots, and
every emitted seven-word data row, before and after reading private placements.
The growth and multiplicity are exactly those used by the calibrated window. -/
theorem JointSchedule.eventually_signed_schedule_counts (b : JointSchedule s E dlog Q A B j) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let R := b.physical.teamsPred n+1
      let start := CoverScale.initialDepth (Epoch.Cube D) r n
      let V := CoverScale.sites (Epoch.Cube D) start
      let T := epochs s.τ n
      let M := max ((epochGrowth S extra)^T) R
      let cells := CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S start T)
      let cables := (OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.SelectedSchedule.boundary S start T).edges+4*(R*V)
      let J := (epochCopies S)^T*V
      1 ≤ r ∧ 1 ≤ R ∧ R ≤ M ∧ r ≤ V ∧ (V:ℝ) ≤ r*(n:ℝ)^(9/10:ℝ) ∧
      J ≤ R*V ∧ R ≤ Cube.alphabet s.α n ∧ ∀ desc,
        let dir := ExternalSew.freeDirectory (b.physical.teamsPred n) r (literal s.α n) (b.physical.link n)
          V (blockWidth (r*n) V) J desc
        dir.candidates ≤ 8*(R*V) ∧ ∀ pp lp,
        1+cells+cables+(dir.directory pp lp).length ≤ signedRowConstant D*(V+1)*(M+1) := by
  have α0 : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have τ0 : 0 ≤ (s.τ:ℝ) := by exact_mod_cast s.tau_pos.le
  have block := ExternalSew.eventually_block_fields (Epoch.Cube D) α0 s.alpha_small τ0 s.tau_small
    (epochCopies_pos S) s.copy_rate
  filter_upwards [b.eventually_lengths 0,b.eventually_directory_cover,block,
    eventually_compiled_dimensions S s,eventually_ranges S s (fun _ => 0) (fun _ => 0),
    eventually_ge_atTop 1] with n size cover slots dims range hn
  intro r R start V T M cells cables J
  let deg := Fintype.card (DeckGrid.Direction (Fintype.card (Epoch.Cube D)))
  have hr : 1 ≤ r := stretch_one ..
  have hR : 1 ≤ R := Nat.succ_pos _
  have leR : R ≤ M := le_max_right ..
  have vRoom : (V:ℝ) ≤ r*(n:ℝ)^(9/10:ℝ) := size.cover.2.2.2.1
  have original : J ≤ R*V := Nat.mul_le_mul_right V cover.2.2
  have realn : (1:ℝ) ≤ n := by exact_mod_cast hn
  have abc : R ≤ Cube.alphabet s.α n := by
    have grow : (R:ℝ) ≤ (n:ℝ)^(3*(s.α:ℝ)) := size.teams.2.trans
      (Real.rpow_le_rpow_of_exponent_le realn (by linarith))
    exact (Nat.cast_le (α := ℝ)).mp (grow.trans (Nat.le_ceil _))
  refine ⟨hr,hR,leR,cover.1,vRoom,original,abc,?_⟩
  intro desc dir
  have short : literal s.α n ≤ n := Nat.floor_le_of_le (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le realn (show 1-(s.α:ℝ)/3 ≤ 1 by linarith))
  have aligned := slots r hr (r*n) (Nat.mul_pos hr hn) le_rfl
  have count := dir.candidates_le aligned.1 le_rfl ((Nat.mul_le_mul_left r short).trans aligned.2.1) cover.1 original
  refine ⟨count,?_⟩
  intro pp lp
  let old := OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.SelectedSchedule.boundary S start T
  let bot := bottom (D:=D) start
  have rows := epochRows_le e S.positiveFanIn S.rounds (interiors S) V (bins S) (seedCount S start)
    (range r hr).1 bot T
  change old.volume V ≤ (epochRowFactor S)^T*bot.volume V at rows
  have bots : bot.volume V ≤ (deg+3)*(V+1) := by
    change V+V*deg+V+1 ≤ (deg+3)*(V+1)
    nlinarith
  have grow : (epochRowFactor S)^T ≤ M+1 := ((Nat.pow_le_pow_left (epochGrowth_bounds S extra).2.2.2.2.1 T).trans
    (le_max_left _ _)).trans (Nat.le_succ M)
  let sizeBound := (V+1)*(M+1)
  have edges : old.edges ≤ (deg+3)*sizeBound := calc
    old.edges ≤ old.volume V := by unfold Shape.volume; omega
    _ ≤ (epochRowFactor S)^T*bot.volume V := rows
    _ ≤ (M+1)*((deg+3)*(V+1)) := Nat.mul_le_mul grow bots
    _ = (deg+3)*sizeBound := by dsimp only [sizeBound]; ring
  have live : R*V ≤ sizeBound :=
    (Nat.mul_le_mul (Nat.le_succ V) (leR.trans (Nat.le_succ M))).trans' (Nat.mul_comm R V).le
  have atLeast : V+1 ≤ sizeBound := Nat.le_mul_of_pos_right (V+1) (Nat.succ_pos M)
  have cellsLow : cells ≤ V := (dims r hr).1
  have emitted : (dir.directory pp lp).length ≤ 8*(R*V) := (dir.directory_length_le pp lp).trans count
  change 1+cells+(old.edges+4*(R*V))+(dir.directory pp lp).length ≤ (deg+18)*(V+1)*(M+1)
  rw [Nat.mul_assoc (deg+18)]
  change _ ≤ (deg+18)*sizeBound
  nlinarith [Nat.mul_le_mul_left 8 live,Nat.mul_le_mul_left 4 live]

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalSignedDictionaryRoom
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Branch Crossing Cover TeamScales RoutingISA PackedHistoryCircuit.Normalized

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] (G : PaidIdentity F D m)
    (cube : FixedCube K) {S : SiteSchedule G} {a extra E d Q A B j : ℕ}
    {s : EpochScales S a extra} (b : JointSchedule s E d Q A B j)

/-- Every literal of the actual fixed cube table fits a selected RAM word,
uniformly over its later chart, selector, raw exterior and private claims. -/
theorem JointSchedule.eventually_signed_dictionary_values :
    ∀ᶠ n : ℕ in atTop, CubeConstants.valueBound (cube.cubeID G) < 2^(b.physical.word n) := by
  let bound := CubeConstants.valueBound (cube.cubeID G)
  filter_upwards [eventually_ge_atTop (max 1 bound)] with n large
  have hn : 1 ≤ n := (le_max_left ..).trans large
  let r := stretch b.ρ n
  have fitted := Nat.size_le.mp (CellMacro.Generator.size_le_logWidth n r (stretch_one ..))
  have grow : logWidth r n ≤ (logWidth r n)^(E+1) := Nat.le_self_pow (Nat.succ_ne_zero _) _
  rw [(b.sizes hn).2.2.1]
  exact ((le_max_right 1 bound).trans large).trans_lt
    (fitted.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) grow))

end Diagonal

namespace RoutingISA.SignedTaskArena

open DiagonalTallyPacketEmit

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalSignedSourceWindows
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing Cover Epoch Packing PackedHistoryCircuit.Normalized TeamScales
open RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.ScheduleClock BorderVNP.Cube
open scoped Classical

variable {F : Type} [Field F] {D m : ℕ} [NeZero D] {G : PaidIdentity F D m}
    {S : SiteSchedule G} {a extra E d Q A B j : ℕ} {s : EpochScales S a extra}

/-- The genuine source emitter includes the two sorted packet sections after the
routing and control columns. Bounding its interpreter therefore pays their full
word widths, even when most entries are padding. The finish scan may process a
different number of report words on this history. -/
theorem signed_emitted_and_report_words {p d gates pins cables route cells original controls field w reportWords : ℕ}
    {budget : ℝ} (width : 1≤w) (bits : 1≤field)
    (finish : (w+1)*reportWords≤⌈budget⌉₊) :
    let output := cables*3+(route+((cells+(original+cells))+(controls+CellPacketGeometry.Total p d)))
    (GeometryAdviceRate.ticks gates pins output field w : ℝ) ≤ budget →
    (w+1)*max (2^p+2^d) reportWords ≤ ⌈budget⌉₊ ∧ output ≤ ⌈budget⌉₊ := by
  intro output geometry
  have cost : GeometryAdviceRate.ticks gates pins output field w ≤ ⌈budget⌉₊ := by
    exact_mod_cast geometry.trans (Nat.le_ceil budget)
  have columns : CellPacketGeometry.Total p d ≤ output :=
    (Nat.le_add_left _ _).trans ((Nat.le_add_left _ _).trans ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _)))
  obtain ⟨words,out⟩ := geometrySubarrays_le (k:=gates) (u:=pins) width bits columns
  refine ⟨?_,out.trans cost⟩
  rcases le_total (2^p+2^d) reportWords with h | h
  · simpa only [max_eq_right h] using finish
  · simpa only [max_eq_left h] using words.trans cost

/-- At the chosen grid depth, actual team count, physical word width and stretched
batch, the measured source charges fit the very windows used by the positive
continuation. The public report field can have the sparse scanner's actual size.
The threshold precedes the substituted pin, every public receipt and all reader data. -/
theorem JointSchedule.eventually_signed_source_windows (b : JointSchedule s (E+1) d Q A B j)
    (degree bits rowFactor fixed emitted H : ℕ) (exponent : E+2 ≤ degree) :
    ∀ᶠ n : ℕ in atTop,
    let r := stretch b.ρ n
    let R := b.physical.teamsPred n+1
    let w := b.physical.word n
    let ξ := (s.τ:ℝ)/5
    let V := CoverScale.sites (Cube D) (CoverScale.initialDepth (Cube D) r n)
    let M := max ((epochGrowth S extra)^epochs s.τ n) R
    let Z := Routing.labelCount a s.α n
    let X := exterior ξ r n
    let P := RoutingISA.Evaluator.publicWork a s.α r n R
    let windows := s.signedWindows degree (512*(a+bits+1)) fixed emitted H n r
    ∀ (words k pins outputs field entries cells bundles core powers rectangle reader : ℕ)
        (l : LabelIndex.Layout) (mem : ℕ → ℕ) (weights : GroupWeights.Layout) (teams : TeamNative.Layout)
        (header : HeaderDecode.Layout),
      let geo := GeometryAdviceRate.ticks k pins outputs field w
      let costs := phaseCharges core geo fixed R V entries cells bundles
        (descriptorTicks l mem (Z-1) a weights teams) (declarationTicks header (a-1) bits) l.cableCount (Z^2+X+1)
        emitted H w words powers X rectangle reader
      1+l.cells+l.cableCount+l.deliveryCount ≤ rowFactor*(V+1)*(M+1) → l.labels=Z → 1≤Z →
      weights.cells=l.cells → teams.groups=weights.groups → teams.r+1≤weights.groups → weights.groups≤l.labels →
      header.d=weights.groups → header.a=a → header.cw≤w → header.rw≤w →
      (w+1)*words≤⌈P⌉₊ → outputs≤⌈P⌉₊ → (geo:ℝ)≤P → entries≤R*V → cells≤outputs → bundles≤outputs →
      powers≤r*logWidth r n → rectangle+reader≤r →
      core≤2048*(X+(R+1)^3+(l.deliveryCount+weights.groups.choose 2)+r+1) →
      costs.core≤windows.core ∧ costs.before≤windows.before ∧ costs.argumentsCalls≤windows.argumentsCalls ∧
        costs.finish≤windows.finish ∧ costs.reader≤windows.reader := by
  have hα : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have hτ : 0 ≤ (s.τ:ℝ) := by exact_mod_cast s.tau_pos.le
  have phases := eventually_measuredSourceWindows hα hτ (by linarith [s.tau_small,s.alpha_small] : (s.τ:ℝ)/5 ≤ 1)
    a degree bits rowFactor 1 fixed emitted H s.alpha_cube s.alpha_small.le (by omega) (epochGrowth S extra)
    (epochCopies S) (epochGrowth_bounds S extra).1 (epochCopies_pos S) s.growth.le s.copy_rate
  filter_upwards [phases,b.eventually_lengths 0,eventually_ge_atTop 1] with n all lengths pos
  intro r R w ξ V M Z X P windows words k pins outputs field entries cells bundles core powers rectangle reader
    l mem weights teams header geo costs rows labels alphabet cellsEq groups team groupCount dEq axes cw rw wordCharge
    out paid privateRows cellFit bundlesFit powerFit readerFit coreFit
  have same := (b.sizes pos).1
  have rr : 1 ≤ r := stretch_one ..
  have rM : R ≤ max ((epochGrowth S extra)^epochs s.τ n) (TeamScales.teams s.α s.τ (epochCopies S) n) :=
    same.le.trans (le_max_right ..)
  have cap : (V:ℝ) ≤ (1:ℕ)*r*(n:ℝ)^(9/10:ℝ) := by
    simpa only [Nat.cast_one,one_mul] using lengths.cover.2.2.2.1
  have wordFit : w ≤ logWidth r n^degree := Nat.pow_le_pow_right (GeometryAdviceRate.indexWidths rr pos).1 exponent
  have actual := all r R V (Z-1) w words k pins outputs field entries cells bundles core powers rectangle reader
    l mem weights teams header rr (Nat.succ_pos _) rM cap (by simpa only [←same] using rows) labels (by omega)
    cellsEq groups team groupCount dEq axes cw rw wordFit wordCharge out paid privateRows cellFit bundlesFit powerFit readerFit coreFit
  change _ ≤ (uniformWindows r R X _ _ _ fixed emitted H).core ∧ _ at actual
  simpa only [costs,windows,EpochScales.signedWindows,←same] using actual

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalSignedScheduleWords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots RoutingISA.LocalRow
open Packing RoutingOutputs DiagonalResidueRAM GeometryAdvice BorderVNP.Cube

/-- Even the largest raw declaration fits the decoder's two logarithmic width
fields. Both widths are paid by the same cube arena used by the signed route. -/
theorem signed_decoder_widths {w : ℕ} (ar : CubeArena.Layout) (saved : ℕ) (symbols : 2 ≤ ar.header.d)
    (blocks : 0 < ar.header.blocks) (axes : ar.header.a=ar.n+1) (fit : ar.stop < 2^w) :
    (ar.header.decoder saved).cw ≤ w ∧ (ar.header.decoder saved).rw ≤ w := by
  have sym : 0<ar.header.d := by omega
  have product := (bootScalars_of_arena ar w sym blocks fit).2
  have a : ar.header.a ≤ 2^w := by
    rw [axes]
    have pow := Nat.pow_le_pow_left symbols (ar.n+1)
    have base : ar.n+1 < 2^(ar.n+1) := Nat.lt_two_pow_self
    omega
  have c : ar.header.cap+1 ≤ ar.pairStride := by unfold CubeArena.Layout.pairStride; omega
  have positive : 0 < ar.header.d^2 := Nat.pow_pos sym
  have stride : ar.pairStride ≤ ar.header.d^2*ar.pairStride := Nat.le_mul_of_pos_left _ positive
  have room : ar.header.d^2*ar.pairStride ≤ ar.stop := by unfold CubeArena.Layout.stop CubeArena.Layout.cellBank; omega
  exact ⟨Nat.clog_le_of_le_pow a,Nat.clog_le_of_le_pow (c.trans (stride.trans (room.trans fit.le)))⟩

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalPublishedSourceWindows
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing Cover Packing PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open TeamScales RoutingISA RoutingISA.Evaluator RoutingISA.LocalRow ScheduleClock _root_.OAI.Computability.BorderVNP.Cube CubeArena
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {extra E d Q A B j : ℕ} (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra}

set_option maxRecDepth 5000 in
/-- The real four published size words, selected cube address space, and the
physical packet and reader charges put all five signed phases within their
uniform budgets. The history, cell descriptions and actual route image are
chosen only after the length threshold. -/
theorem JointSchedule.eventually_published_source_windows (b : JointSchedule s (E+1) d Q A B j)
    (degree fixed emitted H : ℕ) (exponent : E+2≤degree) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let R := b.physical.teamsPred n+1
      let w := b.physical.word n
      let ξ := (s.τ:ℝ)/5
      let X := exterior ξ r n
      let a := cube.pred+1
      let bitWidth := Tally.selectorWidth cube.pred cube.copies cube.h
      let start := CoverScale.initialDepth (Epoch.Cube D) r n
      let V := CoverScale.sites (Epoch.Cube D) start
      let T := epochs s.τ n
      let cells := CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S start T)
      let cables := (OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.SelectedSchedule.boundary S start T).edges+4*(R*V)
      let J := (epochCopies S)^T*V
      let P := RoutingISA.Evaluator.publicWork a s.α r n R
      let windows := s.signedWindows degree (512*(a+bitWidth+1)) fixed emitted H n r
      ∀ (desc base reserve k outputs field : ℕ),
        let dir := ExternalSew.freeDirectory (b.physical.teamsPred n) r (literal s.α n) (b.physical.link n)
          V (blockWidth (r*n) V) J desc
        let sizes := selectedSizes base (Cube.alphabet s.α n) (R*X) cells cables dir.candidates R r n reserve
        let ar := sizes.selected cube.pred cube.b cube.h cube.copies cube.width
        ∀ pp lp, ∀ (frame saved axis words core powers rectangle reader : ℕ) (after : ℕ → ℕ),
          let rows := dir.directory pp lp
          let l := LabelIndex.layout frame after
          let g := weightLayout ar frame axis
          let t := teamLayout ar (b.physical.teamsPred n)
          let h := ar.header.decoder saved
          let geo := GeometryAdviceRate.ticks k reserve outputs field w
          let costs := phaseCharges core geo fixed R V J cells J (descriptorTicks l after (ar.alphabet-1) a g t)
            (declarationTicks h cube.pred bitWidth) cables (ar.alphabet^2+X+1) emitted H w words powers X rectangle reader
          ar.stop < 2^w → l.cells=ar.cells → l.cableCount=ar.cables → l.deliveryCount=rows.length → l.labels=ar.alphabet →
          (w+1)*words≤⌈P⌉₊ → outputs≤⌈P⌉₊ → (geo:ℝ)≤P → cells≤outputs → J≤outputs →
          powers≤r*logWidth r n → rectangle+reader≤r →
          core≤2048*(X+(R+1)^3+(rows.length+ar.header.d.choose 2)+r+1) →
          costs.core≤windows.core ∧ costs.before≤windows.before ∧ costs.argumentsCalls≤windows.argumentsCalls ∧
            costs.finish≤windows.finish ∧ costs.reader≤windows.reader := by
  let bits := Tally.selectorWidth cube.pred cube.copies cube.h
  have paid := b.eventually_signed_source_windows degree bits (signedRowConstant D) fixed emitted H exponent
  filter_upwards [b.eventually_signed_schedule_counts,b.eventually_cube_primitives cube,b.eventually_lengths 0,paid]
    with n counts primitive sizes₀ run
  intro r R w ξ X a bitWidth start V T cells cables J P windows desc base reserve k outputs field dir sizes ar
    pp lp frame saved axis words core powers rectangle reader after rows l g t h geo costs room
    nativeCells nativeCables nativeDeliveries nativeLabels wordCost outputCost geometry capCells capJ
    paidPowers paidReader paidRoute
  let Z := Routing.labelCount a s.α n
  obtain ⟨_,_,_,_,_,jCap,nTeams,all⟩ := counts
  have labels : l.labels=Z := nativeLabels
  have symbols : 2 ≤ ar.header.d := (show 2 ≤ R from (Nat.le_succ 2).trans sizes₀.teams.1).trans nTeams
  have sys : 1 ≤ Z := Nat.one_le_pow _ _ (show 1 ≤ ar.header.d from by omega)
  have included : g.groups≤l.labels := by
    rw [nativeLabels]
    change ar.header.d ≤ ar.header.d^a
    exact Nat.le_self_pow (by change cube.pred+1≠0; omega) _
  have decoder := PackedHistoryCircuit.signed_decoder_widths ar saved symbols primitive.2.2.2.2.2.1 rfl room
  have total := (all desc).2 pp lp
  have actual := run words k reserve outputs field J cells J core powers rectangle reader l after g t h
    (by rw [nativeCells,nativeCables,nativeDeliveries]; exact total) labels sys nativeCells.symm rfl nTeams included
    rfl rfl decoder.1 decoder.2 wordCost outputCost geometry jCap capCells capJ paidPowers paidReader
    (by rw [nativeDeliveries]; exact paidRoute)
  rw [nativeCables] at actual
  exact actual

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISAScheduleClockFinitePrefix
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM BorderVNP.Cube Cube.Physical LocalRow Transmission TeamScales Filter Finset

/-- The actual decoded cell count, number of product labels, populated demands,
and header coordinate count identify each native loop with its calibrated charge. -/
theorem rawScheduleTicks_eq (a : CubeArena.Layout) (frame saved index R dataCount : ℕ) (before : ℕ → ℕ)
    (cells : before (frame+11)=a.cells) (labels : before (frame+56)=a.alphabet) (rows : before (frame+9)=dataCount)
    (axes : a.header.a=a.n+1) :
    let l := LabelIndex.layout frame before
    rawScheduleTicks a frame saved index R dataCount before =
      descriptorTicks l before (l.labels-1) (a.n+1) (weightLayout a frame index) (teamLayout a R)+
      declarationTicks (a.header.decoder saved) a.n (Tally.selectorWidth a.n a.K a.h) := by
  intro l
  have c : l.cells=a.cells := cells
  have z : l.labels=a.alphabet := labels
  have d : l.deliveryCount=dataCount := rows
  change l.labels=a.header.d^(a.n+1) at z
  simp only [rawScheduleTicks,labelPrefixCost,publicBootCost,minimumCost,directoryTicks,writerTicks,
    descriptorTicks,declarationTicks,GroupWeights.checkedTicks,teamLayout,CubeHeaderInstall.Inputs.cost,
    CubeHeaderInstall.Inputs.decoder,CubeArena.Layout.pairWriter,PairDirectory.Layout.count,PairDirectory.Layout.Z]
  change _=LabelIndex.directoryTicks l (l.labels-1) before+_+_+_+_+(CellBanks.setup.slots+l.cells*15+1)+
    (30+(l.labels*l.labels)*(24+27*(a.n+1)))+(DataWriter.setup.slots+l.deliveryCount*(DataWriter.step.slots+1)+5)+
    SharedRows.budget a.header.d+_
  rw [c,d,z,axes]
  simp only [l,HeaderDecode.cost]
  ring

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalJointRouteCore
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM TeamScales Transmission TeamContraction ProcessorSlots Filter Finset
open scoped BigOperators

/-- On a real native scheduler image, charge the actual active role (including a
co-located row) using the two physical endpoints read at that row. The source bound
uses the sent original bits and the per-team receiving and shared reservation. -/
theorem eventually_core_of_scheduled_endpoints {α ξ : ℝ} (gap : ξ < α/3) :
    ∀ᶠ n : ℕ in atTop, ∀ {w : ℕ} (base count : ℕ) (f : BroadcastFrame) (l : TableLayout) (row : ℕ → TableRow)
      (orig : ℕ → ℕ) (m : Memory w) (self : Word w) (u : Fin l.teams),
      l.Image row orig (readings m) → l.Allocated w → l.recordsMatch row orig →
      (∀ i < l.count, (row i).first<l.teams ∧ (row i).second<l.teams) →
      self.val=u.val → f.Fits w base → f.teams=l.teams → f.link=TeamScales.link ξ f.teams n →
      f.literal ≤ literal α n → w≤count → count≤f.processors →
      (∀ v : Fin l.teams, (∑ i ∈ range l.count, endpointWidth (row i) v.val) ≤
        3*f.processors*literal α n+exterior ξ f.processors n/256) →
      coreTicks count f l row (tableRange l m) self ≤ 2048*(exterior ξ f.processors n+(l.teams+1)^3+l.count+f.processors+1) := by
  filter_upwards [TeamScales.eventually_literals_le gap 768] with n small
  intro w base count f l row orig m self u image al initial labels same fit teams link lit wc cr ends
  let X := exterior ξ f.processors n
  let actual := tableRange l m
  have send : 768*f.processors*literal α n ≤ X := by simpa only [Nat.mul_assoc] using small f.processors
  have traffic (v : Fin l.teams) : ∑ j, Routing.demand (l.widthMatrix row) v j ≤ X/64 := by
    rw [l.demand_sum_eq row labels]
    have cut : (∑ i ∈ range l.count, (row i).exteriorWidth v.val) ≤ ∑ i ∈ range l.count, endpointWidth (row i) v.val := by
      apply sum_le_sum
      intro i _
      unfold TableRow.exteriorWidth endpointWidth
      split_ifs <;> omega
    have cap := ends v
    change _ ≤ 3*f.processors*literal α n+X/256 at cap
    rw [show 768*f.processors*literal α n = 256*(3*f.processors*literal α n) by ring] at send
    omega
  have cost : (∑ i ∈ range l.count, (actual i).teamCost self) ≤ 107*∑ i ∈ range l.count, endpointWidth (row i) u.val := by
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro i hi
    obtain ⟨_,first,second,wd,_⟩ := tableRange_fields image al initial (mem_range.mp hi)
    have charge := (actual i).teamCost_le_roleBits self
    simpa only [actual,←Fin.val_inj,same,first,second,wd,endpointWidth,eq_comm] using charge
  have router := routingCheckTicks_le f l row fit teams ξ n link traffic
  have recv := ends u
  change _ ≤ 3*f.processors*literal α n+X/256 at recv
  have initialWork : 17*(f.processors*f.literal) ≤ 17*(f.processors*literal α n) :=
    Nat.mul_le_mul_left 17 (Nat.mul_le_mul_left _ lit)
  have sumCap : 256*(3*f.processors*literal α n) ≤ X := by
    rw [←show 768*f.processors*literal α n = 256*(3*f.processors*literal α n) by ring]
    exact send
  rw [Nat.mul_assoc] at send sumCap recv
  change routingCheckTicks f l row ≤ 768*(X+(l.teams+1)^3+l.count+1) at router
  unfold coreTicks jointBudget
  change 126+(41+count*10+1)+(19+8*81*(w+1)+8)+2+(44+17*(f.processors*f.literal)+1)+
    routingCheckTicks f l row+(19+24*l.count+(∑ i ∈ range l.count, (actual i).teamCost self)+1) ≤
      2048*(X+(l.teams+1)^3+l.count+f.processors+1)
  omega

end RoutingISA.Evaluator.ScheduleClock

namespace Cube.RouteRecords

open VPVNP.BurstRAM Physical RoutingISA RoutingISA.Evaluator.ScheduleClock TeamScales Finset

variable {l : GroupWeights.Layout} {teams : TeamNative.Layout} {orig : ℕ → ℕ}
    {a blocks b K h : ℕ} {decl : LengthDeclaration a l.groups}
    {A : Type*} [Fintype A] {label : Fin l.cells → Label (a+1) l.groups} {recv : A → Fin l.cells} {width : A → ℕ}

end Cube.RouteRecords

namespace TeamContraction

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.ScheduleClock RoutingISA.Transmission
open Routing TeamScales Filter Finset ProcessorSlots

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
    {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
    {tab : TableLayout} {row : ℕ → TableRow} {pub : Fin (R+1) → Arg → Word w} {before : Fin (R+1) → Memory w}
    {dst ib hb sb : Fin (R+1) → ℕ} {guess : Fin (R+1) → ℕ → Bool}

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalFrozenSuppliedRoom
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Branch Crossing Cover Shortening Shortening.Adaptive Packing PhysicalEpochs Packing.DeckGrid
open Diagonal Diagonal.CellEntries Diagonal.ExternalSew GridHosts TeamContraction TeamScales EnrichedOuter
open ParseBatch ParseBatchVerifier Prewire VPVNP BorderVNP.Epoch BorderVNP.Epoch.Round
open ResidueIndex ResidueBox
open scoped Classical BigOperators BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K]
    {e : PaidIdentity K D m} {S : SiteSchedule e}
    {R r k pins link a regs w ec width s copies T d header Q : ℕ} (plan : SeedPlan S (k+1) r d T copies header Q)
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs w ec width ≤ k+1)



variable {order : Fin (tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D (Fintype.card (Cube D)) d order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : PairedParameters k s ↪ ℕ) {ns ne np : ℕ}
    (siteID : (W.routedFine position).Site ↪ Fin ns) (edgeID : (W.routedFine position).Edge ↪ Fin ne)
    (portID : Fin r × Fin (publicWidth (tapeTemplate p fit pins)) ↪ Fin np)
    (table : (seedBundle (tapeTemplate p fit pins) (Fintype.card (Cube D)) d order position copies).Tables K)
    {σ : Type} [Fintype σ] (x : σ → Bool)
    (free : Fin (R+1) → Fin r → Fin a → Bool) (count : (fan S)^T*copies=R+1)





variable {c : ℕ} (loads : plan.SewnCellLoads count link)
    (q : (packHistory (plan.frozenLeaf (tapeTemplate p fit pins) order position W code siteID edgeID portID table x)
      plan.compiled.machine.epoch T).Index)
    (number : (Cube D → Deck (depth S (d+1) T+1)) ≃ Fin c)




end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

namespace Diagonal

open Crossing Cover Epoch TeamScales Packing DeckGrid Inherited Filter ExternalSew
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {a extra E deg Q A B j : ℕ} {s : EpochScales S a extra}

/-- The actual stride pays for the supplied lanes, the signed report gap and
all original descriptions, even in a scanner that visits the entire original
roster independently of the actual placement. -/
theorem JointSchedule.eventually_frozen_supplied_directory (b : JointSchedule s E deg Q A B j) (header : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let d := CoverScale.initialDepth (Cube D) r n-1
      let T := epochs s.τ n
      let axes := Fintype.card (Cube D)
      let tiles := GridHosts.tileCount axes d
      let J := (epochCopies S)^T*tiles
      let bytes := seedDescriptionWidth n r axes d (header*logWidth r n)
        (BottomGridBank.bodyBudget (seedBoxCapacity n r axes d (Fintype.card (Direction axes))))
      ∀ gap supplied : ℕ, gap ≤ n^2 → supplied ≤ TeamScales.width n (1/5:ℝ) →
        supplied+gap+J*bytes ≤ 3*(r*n)^2+1 := by
  filter_upwards [b.eventually_programSeedStorage header,b.eventually_lengths 0,eventually_ge_atTop 15] with n stored geom hn
  intro r d T axes tiles J bytes gap supplied hg hsup
  have pos : 1≤n := by omega
  have hr : 1≤r := stretch_one ..
  have rn : n≤r*n := Nat.le_mul_of_pos_left n hr
  have exponent : 2*(s.α:ℝ)≤1 := by linarith [s.alpha_small]
  have num : b.physical.teamsPred n+1 ≤ n := by
    exact_mod_cast geom.teams.2.trans ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast pos) exponent).trans_eq (Real.rpow_one _))
  have teams : width n s.α * (epochCopies S)^T ≤ n := by
    rw [(b.sizes pos).1] at num
    exact num
  have hn1 : 1≤(n:ℝ) := by exact_mod_cast pos
  have one : TeamScales.width n (1/5:ℝ) ≤ n := Nat.floor_le_of_le
    ((Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (1/5:ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
  have alpha : 0≤(s.α:ℝ) := by exact_mod_cast s.alpha_pos.le
  have ls : literal s.α n ≤ n := Nat.floor_le_of_le
    ((Real.rpow_le_rpow_of_exponent_le hn1 (by linarith : 1-(s.α:ℝ)/3 ≤ 1)).trans_eq (Real.rpow_one _))
  have paid : J*bytes ≤ width n s.α*(epochCopies S)^T*r*(literal s.α n/2) := stored.2.2.2.2
  have tot : J*bytes ≤ (r*n)^2 := by
    calc
      _ ≤ n*r*n := paid.trans (Nat.mul_le_mul (Nat.mul_le_mul_right r teams) ((Nat.div_le_self _ _).trans ls))
      _ ≤ _ := by rw [Nat.mul_comm n r,pow_two]; exact Nat.mul_le_mul_left _ rn
  have small : supplied ≤ (r*n)^2 := by
    exact (hsup.trans one).trans (rn.trans (by rw [pow_two]; exact Nat.le_mul_of_pos_left _ (Nat.mul_pos hr pos)))
  have reserved := hg.trans (Nat.pow_le_pow_left rn 2)
  omega

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalBootedJointClock
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM TeamScales Transmission TeamContraction ProcessorSlots Filter Finset

/-- The cutoff for the route estimate is chosen before all physical inputs. -/
theorem eventually_core_at {α ξ : ℝ} (gap : ξ < α/3) : ∀ᶠ n in atTop, CoreAt α ξ n :=
  eventually_core_of_scheduled_endpoints gap

end RoutingISA.Evaluator.ScheduleClock

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube Cube.Physical

end RoutingISA.Evaluator

namespace TeamContraction

open VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.ScheduleClock RoutingISA.Transmission
open Routing TeamScales Finset ProcessorSlots

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
    {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
    {tab : TableLayout} {row : ℕ → TableRow} {pub : Fin (R+1) → Arg → Word w} {before : Fin (R+1) → Memory w}
    {dst ib hb sb : Fin (R+1) → ℕ} {guess : Fin (R+1) → ℕ → Bool}

end TeamContraction

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.ScheduleClock RoutingISA.Transmission
open Routing PackedHistoryCircuit TeamScales Packing _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical Finset
open RoutingISA.CompactMachine CellMacro.Generator
open scoped BigOperators Classical
set_option maxRecDepth 5500
set_option maxHeartbeats 1100000

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {wire : WireLayout (R+1) r link}
    {args : Fin (R+1) → UnitAddresses} {pub : Fin (R+1) → Arg → Word w} {reg : Fin (R+1) → Bank w}
    {ar : CubeArena.Layout} (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (B : ∀ u, BootedPinStart SparseExterior.driver G pub reg args pin ext u)
    (a : PinStart.JointPrefix id (fun u => (B u).start))
    (u : Fin (R+1))
local notation3 (prettyPrint := false) "vst(" i ")" => PinStart.visits id (fun k => (B k).start) (a i)





end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalFrozenSignedScalarNumbers
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing Cover Packing ExternalSew PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule TeamScales
open TeamContraction TeamContraction.ProcessorSlots
open RoutingISA RoutingISA.SignedTaskArena _root_.OAI.Computability.BorderVNP.Cube
open scoped Classical BorderVNP.Epoch.Cube

variable {F K : Type} [Field F] [Field K] {D m : ℕ} (G : PaidIdentity F D m)
    (cube : FixedCube K)
local notation "entries" => TableEntry cube.pred cube.b cube.h cube.copies cube.width
local notation "gadgets" => Fintype.card (G.Entry ⊕ entries)

/-- Even when the paid-entry dictionary is empty, the chosen cube has a real
selector and a zero wire label in each basis, hence a real scalar coordinate. -/
theorem FixedCube.scalarDictionary_positive : 0 < gadgets := by
  let selector : Selector cube.pred cube.copies cube.h := (⟨0,cube.copies_pos⟩,fun _ => default)
  let vertex : Vertex (cube.pred+1) := default
  let scalar : entries := ⟨selector,vertex,⟨fun _ _ => 0,fun _ _ => 0⟩,⟨fun _ _ => 0,fun _ _ => 0⟩⟩
  exact Fintype.card_pos_iff.mpr ⟨Sum.inr scalar⟩

/-- The two injections into this shared paid/cube scalar directory use the
same numbering as the emitted task, including its highest legal coordinate. -/
theorem FixedCube.scalarNumber_le_last (z : G.Entry ⊕ entries) : cube.scalarNumber G z ≤ gadgets-1 :=
  Nat.le_pred_of_lt ((Fintype.equivFin _ z).isLt)

variable [NeZero D] {S : SiteSchedule G} {extra E dlog Q A B j : ℕ} {s : EpochScales S (cube.pred+1) extra}

/-- The actual frozen task, for every candidate and all packet allocations, has
a fixed positive report-gadget arity. Its largest legal identifier has constant
bit width on the joint schedule (polynomial logarithmic exponent zero). -/
theorem JointSchedule.frozenSignedTask_scalarNumbers (b : JointSchedule.{0} s (E+1) dlog Q A B j)
    (n l size headerFactor : ℕ) (initial : StartupArena) (dir : Directory.Layout)
    (profile ceiling outputs field : ℕ) (dirs : GeometryDirectories) :
    let task := b.frozenSignedTask cube n l size headerFactor initial dir profile ceiling outputs field dirs
    let breadth := (gadgets-1).size+1
    task.p.report.gadgets=gadgets ∧ 0 < task.p.report.gadgets ∧
      (∀ z : G.Entry, cube.scalarNumber G (.inl z) ≤ task.p.report.gadgets-1) ∧
      (∀ i : entries, cube.cubeID G i ≤ task.p.report.gadgets-1) ∧
      (task.p.report.gadgets-1).size+1 ≤ breadth*(logWidth (stretch b.ρ n) n+1)^0 := by
  exact ⟨rfl,cube.scalarDictionary_positive G,fun z => cube.scalarNumber_le_last G (.inl z),
    fun i => cube.scalarNumber_le_last G (.inr i),by simp only [pow_zero,Nat.mul_one]; rfl⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalFrozenIntervalBudget
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing Cover BorderVNP.Epoch Packing Packing.DeckGrid Packing.Inherited Packing.PhysicalEpochs TeamScales
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open ExternalSew EnrichedOuter RoutingISA RoutingISA.SignedTaskArena TeamContraction.ProcessorSlots
open scoped Classical BigOperators BorderVNP.Epoch.Cube

set_option maxHeartbeats 1100000
set_option maxRecDepth 5500

variable {F K : Type} [Field F] [Field K] {D m : ℕ} [NeZero D] {e : PaidIdentity F D m}
    {S : SiteSchedule e} (cube : FixedCube K)
    {extra E dlog Q A B j : ℕ} {s : EpochScales S (cube.pred+1) extra}

/-- One sufficiently large length pays for the receives of every returned
team and every source selected later. The published task uses the actual
cube-scalar numbering, reserved gap, gadget count and native word.
The sewn-record bound is available on the same threshold and supplies
the scalar premise of `storage` on every attained cell. -/
theorem JointSchedule.eventually_frozen_interval_budget (b : JointSchedule.{0} s (E+1) dlog Q A B j)
    (header : ℕ) (large : E+2 ≤ dlog) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let d := CoverScale.initialDepth (Cube D) r n-1
      let T := epochs s.τ n
      let copies := TeamScales.width n s.α
      let w := b.physical.word n
      let link := b.physical.link n
      (∀ work (plan : SeedPlan S n r d T copies header work)
        (count : (fan S)^T*copies=b.physical.teamsPred n+1), plan.SewnCellLoads count link) ∧
        ∀ l size (initial : StartupArena) (dir : Packing.Directory.Layout)
          (profile ceiling outputs field : ℕ) (dirs : GeometryDirectories),
          let task := b.frozenSignedTask cube n l size header initial dir profile ceiling outputs field dirs
          FrozenIntervalBudget S n r d T copies header link w (E+2) task.p ∧
            (∀ z : e.Entry, cube.scalarNumber e (.inl z) ≤ task.p.report.gadgets-1) ∧
            (∀ z : BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width,
              cube.cubeID e z ≤ task.p.report.gadgets-1) := by
  let g := Fintype.card (e.Entry ⊕ BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width)
  filter_upwards [b.eventually_signed_received_scale header g large,b.eventually_frozen_supplied_directory header,
    b.eventually_signed_grid,b.eventually_signedSewnCellLoads header,b.eventually_directory_word,eventually_ge_atTop (2^60)]
    with n scale bank grid loads wide hn
  intro r d T copies w link
  constructor
  · intro work plan count
    exact (loads work plan).choose_spec
  intro l size initial dir profile ceiling outputs field dirs task
  have numbers := b.frozenSignedTask_scalarNumbers e cube n l size header initial dir profile ceiling outputs field dirs
  have hr : 1≤r := stretch_one ..
  have logLo : 60 ≤ logWidth r n := by
    rw [Shortening.PublicCapacity.public_logWidth,← Nat.clog_pow 2 60 (by decide)]
    exact Nat.clog_mono_right _ (hn.trans ((show n ≤ 2*n by omega).trans (Nat.le_mul_of_pos_right _ hr)))
  have word : 60*logWidth r n ≤ w := by
    apply le_trans _ wide.2
    rw [pow_two]
    exact Nat.mul_le_mul_right _ logLo
  refine ⟨⟨hr,grid.2.2,word,rfl,numbers.2.1,scale,?_⟩,numbers.2.2.1,numbers.2.2.2.1⟩
  intro axes count bytes cells home c gap x hg hx
  have rows : (∑ i : Fin count, if home i=c then bytes else 0) ≤ count*bytes := by
    calc
      _ ≤ ∑ _ : Fin count, bytes := Finset.sum_le_sum fun i _ => by split <;> simp
      _ = _ := by simp
  exact (Nat.add_le_add_left rows _).trans (bank gap x hg hx)

end Diagonal

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Branch Crossing Cover Shortening Shortening.Adaptive Packing PhysicalEpochs Packing.DeckGrid
open Diagonal Diagonal.CellEntries Diagonal.ExternalSew GridHosts TeamContraction TeamScales EnrichedOuter
open ParseBatch ParseBatchVerifier Prewire VPVNP BorderVNP.Epoch BorderVNP.Epoch.Round
open ResidueIndex ResidueBox
open scoped Classical BigOperators BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K]
    {e : PaidIdentity K D m} {S : SiteSchedule e}
    {R r k pins link a regs w ec width s copies T d header Q : ℕ} (plan : SeedPlan S (k+1) r d T copies header Q)
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs w ec width ≤ k+1)





variable {order : Fin (tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D (Fintype.card (Cube D)) d order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : PairedParameters k s ↪ ℕ) {ns ne np : ℕ}
    (siteID : (W.routedFine position).Site ↪ Fin ns) (edgeID : (W.routedFine position).Edge ↪ Fin ne)
    (portID : Fin r × Fin (publicWidth (tapeTemplate p fit pins)) ↪ Fin np)
    (table : (seedBundle (tapeTemplate p fit pins) (Fintype.card (Cube D)) d order position copies).Tables K)
variable (words : Boundary.Pins S (d+1) (OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.SelectedSchedule.boundary S (d+1)) (60*logWidth r (k+1)) 0 → Bool)
    (good : Boundary.Good (boundaryBudget S (initialMass (D:=D) (k+1) r d copies header)) 0 (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words))
    (free : Fin (R+1) → Fin r → Fin a → Bool) (count : (fan S)^T*copies=R+1)







variable {c : ℕ} (loads : plan.SewnCellLoads count link)
    (q : (packHistory (Subtype.mk (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words) good)
      plan.compiled.machine.epoch T).Index)
    (number : (Cube D → Deck (depth S (d+1) T+1)) ≃ Fin c)




end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalFrozenPrivateFunding
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing Cover BorderVNP.Epoch Packing Packing.DeckGrid Packing.Inherited Packing.PhysicalEpochs TeamScales
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open ExternalSew EnrichedOuter RoutingISA RoutingISA.SignedTaskArena TeamContraction.ProcessorSlots
open scoped Classical BigOperators BorderVNP.Epoch.Cube

set_option maxHeartbeats 1100000
set_option maxRecDepth 5500

variable {F K : Type} [Field F] [Field K] {D m : ℕ} [NeZero D] {e : PaidIdentity F D m}
    {S : SiteSchedule e} (cube : FixedCube K)
    {extra E dlog Q A B j : ℕ} {s : EpochScales S (cube.pred+1) extra}

/-- The private report budget holds uniformly before choosing the original grid, reader or pin. -/
theorem JointSchedule.eventually_frozen_private_funding (b : JointSchedule.{0} s (E+1) dlog Q A B j)
    (header : ℕ) (large : E+2 ≤ dlog) : ∀ᶠ n : ℕ in atTop, FrozenPrivateFundingAt cube b header n :=
  b.eventually_frozen_interval_budget cube header large

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalPublishedArgumentWindow
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing Cover Packing PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open TeamScales RoutingISA RoutingISA.Evaluator RoutingISA.LocalRow ScheduleClock _root_.OAI.Computability.BorderVNP.Cube CubeArena
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {extra E d Q A B j : ℕ} (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra}

/-- The threshold precedes all substituted input bytes, public geometry
outputs and received rows. The actual emitter pays the two packet sections
and both control directories; the counted power positions can be any part
of one stretched batch. -/
theorem JointSchedule.eventually_published_argument_window (b : JointSchedule s (E+1) d Q A B j)
    (degree fixed emitted H : ℕ) (exponent : E+2≤degree) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let R := b.physical.teamsPred n+1
      let w := b.physical.word n
      let X := exterior ((s.τ:ℝ)/5) r n
      let a := cube.pred+1
      let bitWidth := Tally.selectorWidth cube.pred cube.copies cube.h
      let start := CoverScale.initialDepth (Epoch.Cube D) r n
      let V := CoverScale.sites (Epoch.Cube D) start
      let T := epochs s.τ n
      let cells := CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S start T)
      let cables := (OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.SelectedSchedule.boundary S start T).edges+4*(R*V)
      let J := (epochCopies S)^T*V
      let P := RoutingISA.Evaluator.publicWork a s.α r n R
      let windows := s.signedWindows degree (512*(a+bitWidth+1)) fixed emitted H n r
      ∀ desc base reserve gates field p q live controls,
        let dir := ExternalSew.freeDirectory (b.physical.teamsPred n) r (literal s.α n) (b.physical.link n)
          V (blockWidth (r*n) V) J desc
        let sizes := selectedSizes base (Cube.alphabet s.α n) (R*X) cells cables dir.candidates R r n reserve
        let ar := sizes.selected cube.pred cube.b cube.h cube.copies cube.width
        let outputs := PackedHistoryCircuit.TerminalCells.signedGridOutputCount cables cells J live controls (CellPacketGeometry.Total p q)
        ∀ pp lp frame axis powers (after : ℕ → ℕ),
          let rows := dir.directory pp lp
          let l := LabelIndex.layout frame after
          let g := weightLayout ar frame axis
          let t := teamLayout ar (b.physical.teamsPred n)
          ar.stop < 2^w → l.cells=ar.cells → l.cableCount=ar.cables → l.deliveryCount=rows.length → l.labels=ar.alphabet →
          1≤field → (GeometryAdviceRate.ticks gates reserve outputs field w : ℝ)≤P → powers≤r →
          fixed+argumentDirectory ar.cells J+32*descriptorTicks l after (ar.alphabet-1) a g t+
            (82*l.cableCount+emitted*(ar.alphabet^2+X+1))+cellWork w (2^p+2^q) powers X ≤ windows.argumentsCalls := by
  filter_upwards [b.eventually_published_source_windows cube degree fixed emitted H exponent,
    b.eventually_word_capacity 1 1,eventually_ge_atTop 1] with n windowsAt word npos
  intro r R w X a bitWidth start V T cells cables J P windows desc base reserve gates field p q live controls
    dir sizes ar outputs pp lp frame axis powers after rows l g t room cellCount cableCount deliveryCount labels
    fieldPos geometry powerCap
  have logPos := OAI.Computability.BorderVNP.CellSparse.logWidth_pos npos (stretch_one b.ρ n)
  have wPos : 1≤w := logPos.trans word.1
  have measured := signed_emitted_and_report_words (reportWords:=0) wPos fieldPos (by simp) geometry
  have words : (w+1)*(2^p+2^q)≤⌈P⌉₊ := by simpa using measured.1
  have cellsOut : cells≤outputs := by unfold outputs PackedHistoryCircuit.TerminalCells.signedGridOutputCount; omega
  have originalsOut : J≤outputs := by unfold outputs PackedHistoryCircuit.TerminalCells.signedGridOutputCount; omega
  have powersFit := powerCap.trans (Nat.le_mul_of_pos_right r logPos)
  have bound := windowsAt desc base reserve gates outputs field pp lp frame 0 axis (2^p+2^q) 0 powers 0 0 after
    room cellCount cableCount deliveryCount labels words measured.2 geometry cellsOut originalsOut powersFit (by omega) (Nat.zero_le _)
  have result := bound.2.2.1
  change fixed+argumentDirectory cells J+32*descriptorTicks l after (ar.alphabet-1) a g t+
    (82*cables+emitted*(ar.alphabet^2+X+1))+cellWork w (2^p+2^q) powers X ≤ windows.argumentsCalls at result
  rw [cableCount]
  exact result

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalPublishedFrontWindows
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing Cover Packing PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open TeamScales RoutingISA RoutingISA.Evaluator RoutingISA.LocalRow ScheduleClock _root_.OAI.Computability.BorderVNP.Cube CubeArena
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {extra E d Q A B j : ℕ} (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra}

set_option maxRecDepth 5000 in
/-- Reading the four actual published header words calibrates the entire native
schedule. Both windows are chosen before all pins, placements, routes and teams
at this length. They can be charged before any private call is made. -/
theorem JointSchedule.eventually_published_front_windows (b : JointSchedule s (E+1) d Q A B j)
    (degree fixed emitted H : ℕ) (exponent : E+2≤degree) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let teams := b.physical.teamsPred n
      let R := teams+1
      let w := b.physical.word n
      let X := exterior ((s.τ:ℝ)/5) r n
      let a := cube.pred+1
      let bitWidth := Tally.selectorWidth cube.pred cube.copies cube.h
      let start := CoverScale.initialDepth (Epoch.Cube D) r n
      let V := CoverScale.sites (Epoch.Cube D) start
      let T := epochs s.τ n
      let cells := CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S start T)
      let cables := (OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.SelectedSchedule.boundary S start T).edges+4*(R*V)
      let J := (epochCopies S)^T*V
      let P := RoutingISA.Evaluator.publicWork a s.α r n R
      let windows := s.signedWindows degree (512*(a+bitWidth+1)) fixed emitted H n r
      ∀ (desc base reserve k outputs field : ℕ),
        let dir := ExternalSew.freeDirectory teams r (literal s.α n) (b.physical.link n) V (blockWidth (r*n) V) J desc
        let sizes := selectedSizes base (Cube.alphabet s.α n) (R*X) cells cables dir.candidates R r n reserve
        let ar := sizes.selected cube.pred cube.b cube.h cube.copies cube.width
        ∀ pp lp, ∀ (frame saved axis : ℕ) (after : ℕ → ℕ),
          let rows := dir.directory pp lp
          let tab := ar.table frame (rows.length+ar.header.d.choose 2)
          let l := LabelIndex.layout frame after
          let geo := GeometryAdviceRate.ticks k reserve outputs field w
          ar.stop < 2^w → l.cells=ar.cells → l.cableCount=ar.cables → l.deliveryCount=rows.length → l.labels=ar.alphabet →
          outputs≤⌈P⌉₊ → (geo:ℝ)≤P → cells≤outputs → J≤outputs →
          2048*(X+(R+1)^3+tab.count+r+1)≤windows.core ∧
            geo+beforeDirectory R V dir.entries+rawScheduleTicks ar frame saved axis teams rows.length after≤windows.before := by
  filter_upwards [b.eventually_published_source_windows cube degree fixed emitted H exponent] with n paid
  intro r teams R w X a bitWidth start V T cells cables J P windows desc base reserve k outputs field dir sizes ar
    pp lp frame saved axis after rows tab l geo room nativeCells nativeCables nativeDeliveries nativeLabels out geometry
    capCells capJ
  let core := 2048*(X+(R+1)^3+tab.count+r+1)
  obtain ⟨coreBound,beforeBound,_⟩ := paid desc base reserve k outputs field pp lp frame saved axis 0 core 0 0 0 after
    room nativeCells nativeCables nativeDeliveries nativeLabels (by simp) out geometry capCells capJ
    (Nat.zero_le _) (Nat.zero_le _) (Nat.le_refl _)
  have scheduled := rawScheduleTicks_eq ar frame saved axis teams rows.length after nativeCells nativeLabels nativeDeliveries rfl
  rw [scheduled]
  refine ⟨coreBound,?_⟩
  change geo+beforeDirectory R V dir.entries+
    (descriptorTicks l after (l.labels-1) a (weightLayout ar frame axis) (teamLayout ar teams)+
      declarationTicks (ar.header.decoder saved) cube.pred bitWidth)≤windows.before
  rw [nativeLabels,←Nat.add_assoc]
  exact beforeBound

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalFrozenReportScannerRoom
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Cover PackedHistoryCircuit.Normalized Filter TeamScales Packing
open TeamContraction TeamContraction.ProcessorSlots RoutingISA RoutingISA.SignedTaskArena

variable {F K : Type} [Field F] [Field K] {D m : ℕ} [NeZero D] {G : PaidIdentity F D m}
    {S : SiteSchedule G} {extra E deg Q A B j : ℕ} (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{0} s (E+1) deg Q A B j)

/-- The actual header of each original opaque report fits one selected word.
The header and body together fit the scanner's source-length operand. These
bounds precede the chart, bundle order, report values and local run. -/
theorem JointSchedule.eventually_frozen_report_scanner_room (headerFactor : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ l size (initial : StartupArena) (dir : Directory.Layout)
        (profile ceiling outputs field : ℕ) (dirs : GeometryDirectories),
      let task := b.frozenSignedTask cube n l size headerFactor initial dir profile ceiling outputs field dirs
      task.p.siteWidth ≤ b.physical.word n ∧ task.p.siteWidth + task.p.bodyCap < 2^b.physical.word n := by
  filter_upwards [b.eventually_signed_description_fit headerFactor,eventually_ge_atTop (2^headerFactor)] with n desc hn
  let r := stretch b.ρ n
  let L := logWidth r n
  have positive : 1≤n := (Nat.one_le_pow _ _ (by decide : 1≤2)).trans hn
  have small : n<2^L := Nat.size_le.mp (CellMacro.Generator.size_le_logWidth n r (stretch_one ..))
  have factor : headerFactor ≤ L := by
    by_contra! less
    exact (hn.trans_lt small).not_ge (Nat.pow_le_pow_right (by decide : 0<2) less.le)
  have Lpos : 1≤L := by
    by_contra! h
    have zero : L=0 := by omega
    rw [zero,pow_zero] at small
    omega
  have words : L ≤ b.physical.word n := Nat.le_self_pow (by omega : E+2 ≠ 0) _
  have wordSquare : L^2 ≤ b.physical.word n :=
    Nat.pow_le_pow_right Lpos (by omega : 2≤E+2)
  intro l size initial dir profile ceiling outputs field dirs task
  constructor
  · exact (Nat.mul_le_mul_right L factor).trans ((pow_two L).symm.le.trans wordSquare)
  · exact ((Nat.le_add_right _ _).trans desc).trans_lt
      (small.trans_le (Nat.pow_le_pow_right (by decide : 0<2) words))

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalFrozenCalendarWitness
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Diagonal.ExternalSew Cover Packing Packing.DeckGrid Crossing Branch Epoch PackedHistoryCircuit
open PackedHistoryCircuit.Normalized SelectedSchedule EnrichedOuter TeamScales TeamContraction ProcessorSlots
open VPVNP ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open FieldProcessor RoutingISA RoutingISA.Evaluator RoutingISA.Transmission
open scoped Classical BorderVNP.Epoch.Cube

set_option maxRecDepth 7000
set_option maxHeartbeats 1900000

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {paid : PaidIdentity F D m}
    {S : SiteSchedule paid} {cube : FixedCube K} {extra E p Q breadth sourcePower : ℕ}
    {scales : EpochScales S (cube.pred+1) extra}
    {b : JointSchedule.{0} scales (E+1) (max (5*(E+2)) p) Q 3076 (breadth+10) (sourcePower+1)}
    {φ : K →+* F} {q : ℕ} {hm : 0 < «m»} {header C A₀ a B₀ b₀ J j coeff addr power cut : ℕ}
    {adv : ℕ → ℕ} {c charge factor l : ℕ}
    (cal : SignedCalendarAt cube b φ q hm header C A₀ a B₀ b₀ J j coeff addr power cut adv c charge factor (l+1))


local notation "r₁" => stretch b.ρ (l+1)
local notation "size₁" => stretch b.σ (l+1)
local notation "R₁" => b.physical.teamsPred (l+1)

local notation "ξ₁" => (scales.τ:ℝ)/5















variable {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField paid (φ ∘ cube.table) q l (stretch b.σ (l+1)) ord}
    (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (b.physical.teamsPred (l+1)+1) (stretch b.ρ (l+1))
      (b.physical.multBits (l+1)) (b.physical.tally (l+1)) (b.physical.word (l+1))
      (adv (adviceScale b.σ b.ρ (l+1))+6))
    (chargeFit : reader.charge ≤ c*(adv (adviceScale b.σ b.ρ (l+1))+1)^charge)

local notation3 (prettyPrint := false) "blank₀" => (cal.blank chart reader chargeFit).choose

/-- Transporting the header to the exact processor link preserves its
length and zero initial traffic. -/
theorem SignedCalendarAt.frozenLayout_fields :
    let L := cal.frozenLayout chart reader chargeFit
    let symbols := _root_.OAI.Computability.BorderVNP.Cube.alphabet scales.α (l+1)
    let traffic := (R₁+1)*TeamScales.exterior (ξ₁) (r₁) (l+1)
    let blocks := _root_.OAI.Computability.BorderVNP.Cube.Physical.blocksFor traffic (cube.h*cube.b) (symbols^(cube.pred+1))
    let cap := _root_.OAI.Computability.BorderVNP.Cube.Physical.declarationCap cube.pred symbols blocks cube.b cube.h cube.width
    let dim := pairedTableParameters (l+1) (size₁)+
      Fintype.card (paid.Entry ⊕ _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width)
    L.header = JointHeader.PositiveFields.width (SeedPlan.profileReserve (r₁) (l+1)) cube.pred symbols cap
      (R₁+1) dim (b.physical.tally (l+1)) ∧ 0<L.header ∧ L.width=(fun _ _ => 0) := by
  have fields := (cal.blank chart reader chargeFit).choose_spec
  dsimp only
  have transport {R r x y : ℕ} (eqn : x=y) (L : Routing.WireLayout R r x) :
      (eqn ▸ L : Routing.WireLayout R r y).header=L.header ∧
      (eqn ▸ L : Routing.WireLayout R r y).width=L.width := by cases eqn; exact ⟨rfl,rfl⟩
  let kept := transport (signed_link_length (b:=b) (l:=l)) (blank₀)
  exact ⟨kept.1.trans fields.1,kept.1.symm ▸ fields.2.1,kept.2.trans fields.2.2.1⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalLocatedTableFront
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Cover Packing PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open TeamContraction.ProcessorSlots RoutingISA RoutingISA.Evaluator ScheduleClock _root_.OAI.Computability.BorderVNP.Cube
open TeamScales GeometryAdvice GeometryAdviceRate Filter
open scoped Classical BorderVNP.Epoch.Cube

variable {F K : Type} [Field F] [Field K] {D m : ℕ} [NeZero D] {G : PaidIdentity F D m}
    {S : SiteSchedule G} {extra E dlog Q A B j : ℕ} (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{0} s (E+1) dlog Q A B j)

set_option maxRecDepth 7000 in
set_option maxHeartbeats 1400000 in
/-- The actual serialized and interpreted full gate packet bounds both its
arity and interpreter on this schedule, including appended projection banks. -/
theorem JointSchedule.eventually_located_table_front (degree fixed emitted H : ℕ) (phase : E+2≤degree) :
    ∀ᶠ n : ℕ in atTop, LocatedTableFrontAt cube b degree fixed emitted H n := by
  filter_upwards [b.eventually_published_front_windows cube degree fixed emitted H phase,
    b.eventually_word_capacity 1 1,eventually_ge_atTop 1] with n cost bits pos
  unfold LocatedTableFrontAt
  intro r teams w start cells reserve windows initial desc ceiling l size headerFactor tiles origins installer t dir task
    cellsOut entriesOut pp lp axis after rows ar table labels room hc he hr hl
  let P := RoutingISA.Evaluator.publicWork (cube.pred+1) s.α r n (teams+1)
  have wordPos : 1≤w := (GeometryAdviceRate.indexWidths (stretch_one b.ρ n) pos).1.trans bits.1
  have out : t.outputs ≤ packetWords ceiling reserve t.outputs w*w := by
    have h : t.outputs≤t.outputs*w := Nat.le_mul_of_pos_right _ wordPos
    have h' : t.outputs*w ≤ packetWords ceiling reserve t.outputs w := by unfold packetWords; omega
    exact (h.trans h').trans (Nat.le_mul_of_pos_right _ wordPos)
  have cap : ((r*width n (95/100:ℝ):ℕ):ℝ) ≤ P := by
    rw [Nat.cast_mul]
    have col : (width n (95/100:ℝ):ℝ) ≤ (n:ℝ)^(19/20:ℝ) := by
      rw [show (95/100:ℝ)=19/20 by norm_num]
      exact Nat.floor_le (by positivity)
    exact (mul_le_mul_of_nonneg_left col (Nat.cast_nonneg _)).trans (le_add_of_nonneg_right (by positivity))
  have geo : (GeometryAdviceRate.ticks ceiling reserve t.outputs w w:ℝ) ≤ P :=
    (Nat.cast_le.mpr ((Nat.le_add_right _ _).trans t.packet_bound)).trans cap
  have outCap : t.outputs≤⌈P⌉₊ := by
    have h := (Nat.cast_le.mpr (out.trans ((Nat.le_add_left _ _).trans t.packet_bound))).trans cap
    exact_mod_cast h.trans (Nat.le_ceil P)
  let base := Allocation.stop (initial.next+7*dir.candidates) reserve ceiling t.outputs w w
  exact cost desc base reserve ceiling t.outputs w pp lp initial.frame initial.broadcastBase axis after room
    hc he hr hl outCap geo cellsOut entriesOut

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalLocatedTableArgument
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Cover Packing PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open TeamContraction.ProcessorSlots RoutingISA RoutingISA.Evaluator ScheduleClock _root_.OAI.Computability.BorderVNP.Cube
open TeamScales GeometryAdvice GeometryAdviceRate Filter
open scoped Classical BorderVNP.Epoch.Cube

variable {F K : Type} [Field F] [Field K] {D m : ℕ} [NeZero D] {G : PaidIdentity F D m}
    {S : SiteSchedule G} {extra E dlog Q A B j : ℕ} (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{0} s (E+1) dlog Q A B j)

open PackedHistoryCircuit.TerminalCells

set_option maxRecDepth 6500 in
set_option maxHeartbeats 1400000 in
/-- Increasing the common length threshold suffices for every published
memory at once. The native cell program and the phase meter use the same
fixed cube installer. -/
theorem JointSchedule.eventually_located_table_argument :
    ∀ᶠ n : ℕ in atTop, LocatedTableArgumentAt cube b n := by
  let fixed := (CubeConstants.install (cube.cubeID G)).slots
  let F₀ := cubeCoefficient cube.pred cube.b cube.h cube.copies cube.width
    (Tally.argumentWidth cube.pred cube.b cube.h cube.copies cube.width)
  let visits := TeamRowClock.physicalCoefficient cube.pred cube.b cube.h cube.copies cube.width
  filter_upwards [b.eventually_published_argument_window cube (E+2) fixed F₀ visits (le_refl _),
    b.eventually_word_capacity 1 1,eventually_ge_atTop 1] with n paid bits positive
  unfold LocatedTableArgumentAt
  intro r teams w reserve ext scale coeff budget initial desc ceiling l size head tiles origins install t dir task ar
    p d live controls powers shape slots pp lp frame axis after labels groups allocation stop hc he hr hl
  let P := RoutingISA.Evaluator.publicWork (cube.pred+1) s.α r n (teams+1)
  have wordPos : 1≤w := (GeometryAdviceRate.indexWidths (stretch_one b.ρ n) positive).1.trans bits.1
  have cap : ((r*width n (95/100:ℝ):ℕ):ℝ) ≤ P := by
    rw [Nat.cast_mul]
    have col : (width n (95/100:ℝ):ℝ) ≤ (n:ℝ)^(19/20:ℝ) := by
      rw [show (95/100:ℝ)=19/20 by norm_num]
      exact Nat.floor_le (by positivity)
    exact (mul_le_mul_of_nonneg_left col (Nat.cast_nonneg _)).trans (le_add_of_nonneg_right (by positivity))
  have geo : (GeometryAdviceRate.ticks ceiling reserve t.outputs w w:ℝ)≤P :=
    (Nat.cast_le.mpr ((Nat.le_add_right _ _).trans t.packet_bound)).trans cap
  let base := Allocation.stop (initial.next+7*dir.candidates) reserve ceiling t.outputs w w
  exact paid desc base reserve ceiling w p d live controls pp lp frame axis powers after
    stop hc he hr hl wordPos (shape ▸ geo) slots

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalCalendarFrontRates
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Branch Epoch Packing Diagonal.ExternalSew PackedHistoryCircuit.Normalized
open Filter TeamScales TeamContraction ProcessorSlots RoutingISA RoutingISA.Evaluator.ScheduleClock
open VPVNP ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar Cover

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {paid : PaidIdentity F D m}
    {S : SiteSchedule paid} (cube : FixedCube K) {extra E p Q breadth sourcePower : ℕ}
    {scales : EpochScales S (cube.pred+1) extra}
    (b : JointSchedule.{0} scales (E+1) (max (5*(E+2)) p) Q 3076 (breadth+10) (sourcePower+1))
    (φ : K →+* F) (q : ℕ) {hm : 0 < m} {adv : ℕ → ℕ}

set_option maxRecDepth 7000 in
set_option maxHeartbeats 500000 in
/-- One cutoff controls the true link header and the route evaluator for all physical
calendar readers at every later length. -/
theorem JointSchedule.eventually_calendar_prefix_rates (poly : PolynomiallyBounded adv) (c charge : ℕ) :
    ∀ᶠ n : ℕ in atTop, CalendarPrefixRatesAt cube b φ q (hm:=hm) (adv:=adv) c charge n := by
  have positive : 0 < (scales.α:ℝ) := by exact_mod_cast scales.alpha_pos
  have route := eventually_core_at (α:=(scales.α:ℝ)) (ξ:=(scales.τ:ℝ)/5) (by linarith [scales.tau_small])
  filter_upwards [route,b.eventually_common_route_header (aux:=φ ∘ cube.table) (q:=q) cube adv poly c charge] with n core fit
  unfold CalendarPrefixRatesAt
  refine ⟨core,?_⟩
  intro l eqn header C A₀ a B₀ b₀ J j coeff addr power cut factor cal ord common chart prime alg reader chargeFit
  subst n
  rw [(cal.frozenLayout_fields chart reader chargeFit).1]
  exact (fit.2 chart reader chargeFit).2.1

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalCalendarPostRate
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing Cover Packing PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open VPVNP TeamScales Filter DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins RoutingISA.SignedTaskArena
open scoped Classical

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {paid : PaidIdentity F D m}
    {S : SiteSchedule paid} (cube : FixedCube K) {extra E dlog Q A B j : ℕ}
    {scales : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{0} scales (E+1) dlog Q A B j)
    (φ : K →+* F) (q : ℕ) (adv : ℕ → ℕ) (c charge : ℕ)

/-- The uniform post-call estimates of the signed scheduler impose a single
length cutoff before the finite-field reader or its positive prefix is chosen. -/
theorem JointSchedule.eventually_calendar_post_rate (growth : PolynomiallyBounded adv) :
    ∀ᶠ n : ℕ in atTop, CalendarPostRateAt cube b φ q adv c charge n := by
  filter_upwards [b.eventually_startup_post_rates (aux:=φ ∘ cube.table) (q:=q) cube adv growth c charge] with n fits
  intro l index r teams w limit size ord common chart _ _ reader charged par scalars
  exact fits l index chart reader charged 0 0 0 0 0 0 0 0 0 0 (cube.cubeID paid) ⟨0,0,0,0,0⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalFrozenExecutionRange
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing Branch Cover ExternalSew PackedHistoryCircuit.Normalized SelectedSchedule VPVNP TeamScales
open Packing.DeckGrid Packing.Inherited
open RoutingISA RoutingISA.Evaluator RoutingISA.SignedTaskArena Packing TeamContraction.ProcessorSlots
open scoped Classical

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {G : PaidIdentity F D m}
    {S : SiteSchedule G} (cube : FixedCube K) {extra E p Q breadth sourcePower : ℕ}
    {scales : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{0} scales (E+1) (max (5*(E+2)) p) Q 3076 (breadth+10) (sourcePower+1))
    (φ : K →+* F) (q : ℕ) (adv : ℕ → ℕ) (c k header : ℕ) {hm : 0 < m}

local notation3 (prettyPrint := false) "slots₁" => (CubeConstants.install (cube.cubeID G)).slots
local notation3 (prettyPrint := false) "arguments₁" =>
  Cube.Tally.argumentWidth cube.pred cube.b cube.h cube.copies cube.width
local notation3 (prettyPrint := false) "finish₁" =>
  ScheduleClock.cubeCoefficient cube.pred cube.b cube.h cube.copies cube.width arguments₁
local notation3 (prettyPrint := false) "reader₁" =>
  Cube.TeamRowClock.physicalCoefficient cube.pred cube.b cube.h cube.copies cube.width

/-- Choose the common threshold before the field chart, team, residue input
or returned history. The phase coefficients are those of the signed calendar. -/
theorem JointSchedule.eventually_frozen_execution_windows (poly : PolynomiallyBounded adv) :
    ∀ᶠ n : ℕ in atTop, FrozenExecutionAt cube b φ q adv c k header (hm:=hm) n := by
  filter_upwards [b.eventually_located_signed_grid cube header,
    b.eventually_located_table_front cube (E+2) slots₁ finish₁ reader₁ le_rfl,
    b.eventually_located_frozen_routing cube φ q adv c k poly,b.eventually_located_table_argument cube,
    b.eventually_calendar_prefix_rates cube φ q (hm:=hm) poly c k,
    b.eventually_calendar_post_rate cube φ q adv c k poly,b.eventually_signed_dictionary_values G cube,
    b.eventually_frozen_private_funding cube header ((show E+2 ≤ 5*(E+2) by omega).trans (le_max_left _ _)),
    b.eventually_frozen_report_scanner_room cube header,b.eventually_signed_bundle_sort_room header]
    with n grid front routing arguments prefixRate postRate dictionary funding scanner bundleSort
  exact ⟨grid,front,routing,arguments,prefixRate,postRate,dictionary,funding,scanner,bundleSort⟩

/-- For one fixed shortening, select the cube, the actual word and gate
budgets, and a single batch before the field reader. After the advice bound
is given, one length threshold provides the numbered source and the measured
execution windows together. -/
theorem reductionHelpere5c0e64c1765 (G : PaidIdentity F D m) (φ : K →+* F) (q : ℕ) [CharP F q]
    (hm : 0 < m) :
    ∃ cube : FixedCube K, 1 ≤ cube.h*cube.b ∧
    ∃ S : SiteSchedule G, (∀ z ≥ S.floor, S.FitsLevels z ∧ S.HasLeaves z ∧ S.RunsEnriched.{1} z) ∧
    ∃ scales : EpochScales S (cube.pred+1) 1, ∃ C p coeff A₀ a B₀ b₀ J j : ℕ,
    let g := Fintype.card (G.Entry ⊕ Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width)
    let breadth := max ((g-1).size+1) 0
    ∃ b : JointSchedule.{0} scales 2 (max (5*3) p) 1 3076 (breadth+10) 1,
      ∀ cut : ℕ, ∀ f : ℕ → ℕ, PolynomiallyBounded f → ∀ c k factor : ℕ,
      ∃ addr pow : ℕ, ∀ᶠ n : ℕ in atTop,
        SignedCalendarAt cube b φ q hm 8 C A₀ a B₀ b₀ J j coeff addr pow cut f c k factor n ∧
        FrozenExecutionAt cube b φ q f c k 8 (hm:=hm) n := by
  obtain ⟨_,cube,dimension,S,source,chooseScale⟩ := exists_chosen_signed_calendar G φ q hm 1
  obtain ⟨scales,C,p,chooseCoefficient⟩ := chooseScale 1
  obtain ⟨coeff,chooseBatch⟩ := chooseCoefficient 1
  obtain ⟨A₀,a,B₀,b₀,J,j,select⟩ := chooseBatch 0 0 0 0
  obtain ⟨b,_,lengths⟩ := select 1 zero_lt_one
  refine ⟨cube,dimension,S,source,scales,C,p,coeff,A₀,a,B₀,b₀,J,j,b,?_⟩
  intro cut f hf c k factor
  obtain ⟨addr,pow,selected⟩ := lengths cut f hf c k factor
  refine ⟨addr,pow,?_⟩
  filter_upwards [selected,b.eventually_frozen_execution_windows cube φ q f c k 8 (hm:=hm) hf]
    with n calendar windows
  exact ⟨calendar,windows⟩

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
open Filter Crossing Branch Cover ExternalSew PackedHistoryCircuit.Normalized SelectedSchedule VPVNP TeamScales
open Packing.DeckGrid Packing.Inherited
open RoutingISA RoutingISA.Evaluator RoutingISA.SignedTaskArena Packing TeamContraction.ProcessorSlots
open scoped Classical
variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {G : PaidIdentity F D m}
    {S : SiteSchedule G} (cube : FixedCube K) {extra E p Q breadth sourcePower : ℕ}
    {scales : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{0} scales (E+1) (max (5*(E+2)) p) Q 3076 (breadth+10) (sourcePower+1))
    (φ : K →+* F) (q : ℕ) (adv : ℕ → ℕ) (c k header : ℕ) {hm : 0 < m}
theorem solution (G : PaidIdentity F D m) (φ : K →+* F) (q : ℕ) [CharP F q]
    (hm : 0 < m) :
    ∃ cube : FixedCube K, 1 ≤ cube.h*cube.b ∧
    ∃ S : SiteSchedule G, (∀ z ≥ S.floor, S.FitsLevels z ∧ S.HasLeaves z ∧ S.RunsEnriched.{1} z) ∧
    ∃ scales : EpochScales S (cube.pred+1) 1, ∃ C p coeff A₀ a B₀ b₀ J j : ℕ,
    let g := Fintype.card (G.Entry ⊕ Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width)
    let breadth := max ((g-1).size+1) 0
    ∃ b : JointSchedule.{0} scales 2 (max (5*3) p) 1 3076 (breadth+10) 1,
      ∀ cut : ℕ, ∀ f : ℕ → ℕ, PolynomiallyBounded f → ∀ c k factor : ℕ,
      ∃ addr pow : ℕ, ∀ᶠ n : ℕ in atTop,
        SignedCalendarAt cube b φ q hm 8 C A₀ a B₀ b₀ J j coeff addr pow cut f c k factor n ∧
        FrozenExecutionAt cube b φ q f c k 8 (hm:=hm) n := by
  first
  | exact @OAI.Computability.BorderVNP.Diagonal.reductionHelpere5c0e64c1765
  | apply OAI.Computability.BorderVNP.Diagonal.reductionHelpere5c0e64c1765 <;> assumption
end
