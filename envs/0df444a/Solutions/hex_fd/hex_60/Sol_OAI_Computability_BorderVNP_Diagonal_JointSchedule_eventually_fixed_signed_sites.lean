-- Prove2me | solution 1 for OAI.Computability.BorderVNP.Diagonal.JointSchedule.eventually_fixed_signed_sites
-- status  : ACCEPTED   (prove)
-- author  : @plainreed
-- created : 2026-12-08T19:12:50.909371+00:00
-- url     : https://prove2.me/submissions/f64ad645-de87-4c5d-a5f4-8dea333b598b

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
import Theorems.hex_c7.hex_21.Thm_OAI_Computability_BorderVNP_TeamSite_TimedProcessor_eventually_sewn_contraction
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

-- OAI.Computability.VPVNP.RAMRecordIndex
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSort

variable {α : Type*}

/-- Look up a slot in the flattened array by its group index and within-group offset. -/
theorem getElem?_flatten_rect {rows : List (List α)} {W : ℕ}
    (hw : ∀ r ∈ rows, r.length = W) {v j : ℕ} (hv : v < rows.length) (hj : j < W) :
    rows.flatten[v * W + j]? = rows[v][j]? := by
  induction rows generalizing v with
  | nil => simp at hv
  | cons r rows ih =>
    have hr : r.length = W := hw r (by simp)
    cases v with
    | zero =>
      simpa only [List.flatten_cons, Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero] using
        (List.getElem?_append_left (l₁ := r) (l₂ := rows.flatten) (i := j) (hr ▸ hj))
    | succ v =>
      have hv' : v < rows.length := by simpa using hv
      simp only [List.flatten_cons, List.getElem_cons_succ, Nat.succ_mul]
      rw [List.getElem?_append_right (by omega), hr]
      rw [show v * W + W + j - W = v * W + j by omega]
      exact ih (fun t ht ↦ hw t (List.mem_cons_of_mem _ ht)) hv'

end RAMSort

end VPVNP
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

-- OAI.Computability.BorderVNP.DiagonalLayout
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.Layout

open VPVNP.UniversalMachine

variable {R r t d link inner n : ℕ} {Edge : Type}

/-- Reading a paired exterior slot at the opposite endpoint uses the same
summation variable. -/
theorem blockOf_swap (u v : Fin (R + 1)) (hne : u ≠ v) :
    blockOf u v hne = blockOf v u hne.symm := by
  rcases lt_or_gt_of_ne hne with h | h <;> simp [blockOf, h, not_lt_of_gt h]

end Diagonal.Layout

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISAAddress
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- The processor and offset are the quotient and remainder in a nonempty block.
The address stays inside the exterior part of this processor's input. -/
theorem physicalBitAddress_bounds {team teams literal link partner pos processors : ℕ}
    (ht : team < teams) (hp : partner < teams) (hd : partner ≠ team) (hl : 0 < link)
    (hpos : pos < processors*link) :
    let stride := 2*literal + (teams-1)*link
    pos/link < processors ∧ pos/link*stride + literal ≤ physicalBitAddress team teams literal link partner pos ∧
    physicalBitAddress team teams literal link partner pos < pos/link*stride + literal + (teams-1)*link := by
  have hrank : (if partner < team then partner else partner-1) < teams-1 := by split <;> omega
  have hr := Nat.mod_lt pos hl
  have hh := Nat.mul_le_mul_right link (Nat.succ_le_of_lt hrank)
  rw [Nat.succ_mul] at hh
  dsimp only [physicalBitAddress]
  exact ⟨(Nat.div_lt_iff_lt_mul hl).mpr hpos, by omega, by omega⟩

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISANatural
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

private theorem readings_update {ι : Type*} [DecidableEq ι] {w : ℕ}
    (s : ι → Word w) (i : ι) (v : Word w) :
    readings (Function.update s i v) = Function.update (readings s) i v.val := by
  funext j
  by_cases h : j = i <;> simp [readings, h]

private theorem eval_addressOp {w : ℕ} {op : BinaryOp} (x y : Word w)
    (h : addressOpFits w op x.val y.val) :
    (op.eval x y).val = addressOp op x.val y.val ∧ ¬ ((op = .div ∨ op = .mod) ∧ y = 0) := by
  cases op <;> simp_all [addressOpFits, addressOp, BinaryOp.eval]
  · exact Nat.mod_eq_of_lt h
  · exact Fin.sub_val_of_le h
  · exact Nat.mod_eq_of_lt h
  · exact ⟨Nat.mod_eq_of_lt ((Nat.div_le_self ..).trans_lt x.isLt), fun he => by simp [he] at h⟩
  · exact ⟨Nat.mod_eq_of_lt ((Nat.mod_lt _ h).trans y.isLt), fun he => by simp [he] at h⟩

/-- The unsigned, read-only straight-line evaluator executes on the physical bank
and true memory with at most one tick per code slot. Its returned word values
are exactly those of the unbounded interpretation. -/
theorem Code.runReadOnly {w : ℕ} (c : Code) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (m : Memory w) (s : Bank w) (safe : c.safeReadOnly w (readings pub) (readings m) (readings s)) :
    ∃ es t, Runs pub macros c s m es t m ∧ traceCost es ≤ c.slots ∧
      readings t = c.evalNat (readings pub) (readings m) (readings s) := by
  induction c generalizing s with
  | nop =>
    exact ⟨_,_,Runs.localStep m rfl rfl,le_rfl,rfl⟩
  | constant d v =>
    refine ⟨_,_,Runs.localStep m rfl rfl,le_rfl,?_⟩
    rw [readings_update]
    simp only [evalNat, Fin.val_ofNat, Nat.mod_eq_of_lt safe]
  | publicWord d i | copy d i =>
    exact ⟨_,_,Runs.localStep m rfl rfl,le_rfl,readings_update ..⟩
  | load d a => exact ⟨_,_,Runs.load pub macros d a s m,le_rfl,readings_update ..⟩
  | binary op d x y =>
    obtain ⟨hv,hn⟩ := eval_addressOp (s x) (s y) safe
    refine ⟨_,Function.update s d (op.eval (s x) (s y)),Runs.localStep m (by rfl) (by simp [Code.atom, hn]),le_rfl,?_⟩
    rw [readings_update, hv]
    rfl
  | seq a b iha ihb =>
    obtain ⟨es,t,r,hc,hr⟩ := iha s safe.1
    obtain ⟨fs,u,r',hc',hu⟩ := ihb t (hr ▸ safe.2)
    refine ⟨_,u,r.seq r',?_,?_⟩
    · exact (VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add hc hc')
    · simpa only [Code.evalNat, ← hr] using hu
  | ifLt x y a b iha ihb =>
    by_cases guard : s x < s y
    · have hg : readings s x < readings s y := guard
      obtain ⟨es,t,r,hc,hr⟩ := iha s (by simpa [safeReadOnly, hg] using safe)
      refine ⟨_,t,Runs.ifLt (by simpa [guard] using r),?_,?_⟩
      · change 1 + traceCost es ≤ 1 + a.slots + b.slots
        omega
      · simpa only [Code.evalNat, hg, ite_true] using hr
    · have hg : ¬ readings s x < readings s y := guard
      obtain ⟨es,t,r,hc,hr⟩ := ihb s (by simpa [safeReadOnly, hg] using safe)
      refine ⟨_,t,Runs.ifLt (by simpa [guard] using r),?_,?_⟩
      · change 1 + traceCost es ≤ 1 + a.slots + b.slots
        omega
      · simpa only [Code.evalNat, hg, ite_false] using hr
  | ifEq x y a b iha ihb =>
    by_cases guard : s x = s y
    · have hg : readings s x = readings s y := congrArg Fin.val guard
      obtain ⟨es,t,r,hc,hr⟩ := iha s (by simpa [safeReadOnly, hg] using safe)
      refine ⟨_,t,Runs.ifEq (by simpa [guard] using r),?_,?_⟩
      · change 1 + traceCost es ≤ 1 + a.slots + b.slots
        omega
      · simpa only [Code.evalNat, hg, ite_true] using hr
    · have hg : readings s x ≠ readings s y := fun he => guard (Fin.ext he)
      obtain ⟨es,t,r,hc,hr⟩ := ihb s (by simpa [safeReadOnly, hg] using safe)
      refine ⟨_,t,Runs.ifEq (by simpa [guard] using r),?_,?_⟩
      · change 1 + traceCost es ≤ 1 + a.slots + b.slots
        omega
      · simpa only [Code.evalNat, hg, ite_false] using hr
  | _ => exact safe.elim

/-- Protected register values survive address evaluation, independently of all
the loaded words and the path of the conditionals. -/
theorem Code.evalNat_protected (c : Code) (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ)
    {lo : ℕ} (hc : c.protects lo = true) (i : Reg) (hi : i.val < lo) :
    c.evalNat pub mem s i = s i := by
  induction c generalizing s with
  | seq a b iha ihb =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hc
    exact (ihb _ hb).trans (iha s ha)
  | ifEq x y a b iha ihb | ifLt x y a b iha ihb =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hc
    simp only [Code.evalNat]
    split
    · exact iha _ ha
    · exact ihb _ hb
  | constant d _ | publicWord d _ | copy d _ | binary _ d _ _ | load d _ =>
    have hd : lo ≤ d.val := of_decide_eq_true hc
    exact Function.update_of_ne (fun he => by subst i; omega) ..
  | _ => rfl

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISAAddressProof
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

private theorem readFrameNat {d a b : Reg} (ha : a ≠ b) (f : Word 8) (pub : Arg → ℕ)
    (mem : ℕ → ℕ) (s : Reg → ℕ) :
    (readFrame d a b f).evalNat pub mem s =
      Function.update (Function.update (Function.update s b f.val) a (pub 0 + f.val)) d
        (frameField pub mem f.val) := by
  simp [readFrame, Code.block, Code.evalNat, addressOp, frameField, Function.update_comm ha,
    ha]

/-- The evaluator scratch registers 62 and 63 hold the frame address and field offset. -/
theorem readFrameFixed (d : Reg) (f : Word 8) (pub : Arg → ℕ)
    (mem : ℕ → ℕ) (s : Reg → ℕ) :
    (readFrame d 62 63 f).evalNat pub mem s =
      Function.update (Function.update (Function.update s 63 f.val) 62 (pub 0 + f.val)) d
        (frameField pub mem f.val) :=
  readFrameNat (by decide) f pub mem s

/-- Symbolic calculation at the output of the physical-address fragment. -/
theorem physicalAddress_evalNat (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ) :
    physicalAddress.evalNat pub mem s 48 =
      physicalBitAddress (frameField pub mem 0) (frameField pub mem 1)
        (frameField pub mem 3) (frameField pub mem 4) (s 30) (s 31) := by
  by_cases side : s 30 < frameField pub mem 0 <;>
    simp (config := { decide := true }) [physicalAddress, Code.block, readFrameFixed, Code.evalNat,
      addressOp, physicalBitAddress, side, Nat.mul_comm, Nat.add_comm]

variable {w : ℕ}

private theorem addressRun_of_eval {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {m : Memory w} {s : Bank w} {c : Code} {result : ℕ}
    (safe : c.safeReadOnly w (readings pub) (readings m) (readings s)) (hc : c.protects 30 = true)
    (value : c.evalNat (readings pub) (readings m) (readings s) 48 = result) :
    AddressRun pub macros m s c result := by
  obtain ⟨es,t,run,cost,agree⟩ := c.runReadOnly pub macros m s safe
  exact ⟨es,t,run,cost,(congrFun agree 48).trans value,
    fun i hi => Fin.ext ((congrFun agree i).trans (c.evalNat_protected _ _ _ hc i hi)),run.execute⟩

/-- Native physical address computation returns the literal–exterior–pin layout address. -/
theorem physicalAddress_run (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (m : Memory w)
    (s : Bank w) (safe : physicalAddress.safeReadOnly w (readings pub) (readings m) (readings s)) :
    let field := frameField (readings pub) (readings m)
    AddressRun pub macros m s physicalAddress
      (physicalBitAddress (field 0) (field 1) (field 3) (field 4) (s 30).val (s 31).val) :=
  addressRun_of_eval safe (by decide) (physicalAddress_evalNat ..)

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISABoot
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

private theorem bootMemory_zero {w : ℕ} (pub : Arg → Word w) (initial : Memory w) :
    bootMemory pub initial 0 = initial := by funext a; simp [bootMemory]

private theorem bootMemory_succ {w : ℕ} (pub : Arg → Word w) (initial : Memory w) (i : Fin 31) :
    Function.update (bootMemory pub initial i.val) ((pub 0).val + i.val)
      (pub ⟨i.val + 1, by omega⟩) = bootMemory pub initial (i.val+1) := by
  funext a
  by_cases ha : a = (pub 0).val+i.val
  · subst a
    simp [bootMemory, i.isLt]
  · rw [Function.update_of_ne ha]
    unfold bootMemory
    split_ifs with h₁ h₂ <;> first | rfl | omega

private theorem bootStep_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (i : Fin 31) (hs : s 60 = pub 0)
    (fits : (pub 0).val+31 ≤ 2^w) :
    ∃ es t, Runs pub macros (bootStep i) s m es t
      (Function.update m ((pub 0).val+i.val) (pub ⟨i.val+1, by omega⟩)) ∧
      t 60 = pub 0 ∧ traceCost es = 4 := by
  let r₁ : Bank w := Function.update s 59 (pub ⟨i.val+1, by omega⟩)
  let imm : Word 8 := Fin.ofNat _ i.val
  let v : Word w := Fin.ofNat _ imm.val
  let r₂ : Bank w := Function.update r₁ 63 v
  let r₃ : Bank w := Function.update r₂ 62 (BinaryOp.add.eval (r₂ 60) (r₂ 63))
  have a : Runs pub macros (.publicWord 59 ⟨i.val+1,by omega⟩) s m [tick w] r₁ m :=
    Runs.localStep m rfl rfl
  have b : Runs pub macros (.constant 63 imm) r₁ m [tick w] r₂ m := Runs.localStep m rfl rfl
  have c : Runs pub macros (.binary .add 62 60 63) r₂ m [tick w] r₃ m := Runs.localStep m rfl rfl
  have d := Runs.store pub macros 62 59 r₃ m
  have addr : (r₃ 62).val = (pub 0).val + i.val := by
    have hi := i.isLt
    simp only [r₃, Function.update_self, BinaryOp.eval, r₂, Function.update_of_ne (by decide : (60:Reg) ≠ 63),
      r₁, Function.update_of_ne (by decide : (60:Reg) ≠ 59), hs, Fin.val_add,
      v, imm, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : i.val < 2^8),
      Nat.mod_eq_of_lt (by omega : i.val < 2^w), Nat.mod_eq_of_lt (by omega : (pub 0).val+i.val < 2^w)]
  have val : r₃ 59 = pub ⟨i.val+1,by omega⟩ := by simp [r₃,r₂,r₁,Function.update]
  have final := a.seq (b.seq (c.seq d))
  rw [addr, val] at final
  refine ⟨_,r₃,final,?_,?_⟩
  · simp [r₃,r₂,r₁,Function.update,hs]
  · rfl

private theorem bootRows_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (hs : s 60 = pub 0) (fits : (pub 0).val+31 ≤ 2^w)
    (n : ℕ) (hn : n ≤ 31) :
    ∃ es t, Runs pub macros (bootRows n hn) s m es t (bootMemory pub m n) ∧
      t 60 = pub 0 ∧ traceCost es = 1+4*n := by
  induction n with
  | zero =>
    rw [bootMemory_zero]
    exact ⟨_,s,Runs.localStep m rfl rfl,hs,rfl⟩
  | succ j ih =>
    obtain ⟨es,t,r,ht,he⟩ := ih (by omega)
    let i : Fin 31 := ⟨j,by omega⟩
    obtain ⟨fs,z,r',hz,hf⟩ := bootStep_run pub macros t (bootMemory pub m j) i ht fits
    rw [bootMemory_succ pub m i] at r'
    refine ⟨_,z,r.seq r',hz,?_⟩
    change VPVNP.RAMBuckets.cost _ (es++fs) = _
    rw [VPVNP.RAMBuckets.cost_append]
    change traceCost es + traceCost fs = _
    omega

/-- On true shared memory the fixed initializer writes exactly the declared
31 words, preserves every outside address, and uses 126 logical ticks. -/
theorem bootFrame_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (fits : (pub 0).val+31 ≤ 2^w) :
    ∃ es t, Runs pub macros bootFrame s m es t (bootMemory pub m 31) ∧ traceCost es = 126 := by
  let t := Function.update s 60 (pub 0)
  have first : Runs pub macros (.publicWord 60 0) s m [tick w] t m := Runs.localStep m rfl rfl
  obtain ⟨es,z,next,_,hcost⟩ := bootRows_run pub macros t m (Function.update_self ..) fits 31 le_rfl
  refine ⟨_,z,first.seq next,?_⟩
  change 1 + traceCost es = 126
  omega

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISATableState
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Every register below the protected boundary survives all conditional paths, including
paths with writes to shared memory. -/
theorem Code.fixedEval_protected (c : Code) (pub : Arg → ℕ) (z : NatState) {lo : ℕ}
    (hc : c.protects lo = true) (j : Reg) (hj : j.val < lo) :
    (c.fixedEval pub z).reg j = z.reg j := by
  induction c generalizing z with
  | seq a b iha ihb =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hc
    exact (ihb _ hb).trans (iha z ha)
  | ifEq x y a b iha ihb | ifLt x y a b iha ihb =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hc
    simp only [Code.fixedEval]
    split
    · exact iha _ ha
    · exact ihb _ hb
  | store => rfl
  | _ => exact Code.evalNat_protected _ pub z.mem z.reg hc j hj

private theorem ofWords_update_mem {w : ℕ} (s : Bank w) (m : Memory w) (a : ℕ) (v : Word w) :
    NatState.ofWords s (Function.update m a v) =
      ⟨readings s, Function.update (readings m) a v.val⟩ := by
  apply congrArg (NatState.mk (readings s))
  funext i
  by_cases h : i = a <;> simp [readings, h]

/-- Every safe straight-line path of the natural evaluator executes at word width
`w` with the exact final register and memory readings. -/
theorem Code.runFixed {w : ℕ} (c : Code) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (safe : c.fixedSafe w (readings pub) (.ofWords s m)) :
    BoundedRun pub macros c s m c.slots (· = c.fixedEval (readings pub) (.ofWords s m)) := by
  induction c generalizing s m with
  | seq a b iha ihb =>
    obtain ⟨es,t,mt,ra,ha,he⟩ := iha s m safe.1
    obtain ⟨fs,u,mu,rb,hb,hf⟩ := ihb t mt (he ▸ safe.2)
    refine ⟨_,u,mu,ra.seq rb,(VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add ha hb),?_⟩
    simpa only [Code.fixedEval, ← he] using hf
  | ifLt x y a b iha ihb =>
    by_cases h : s x < s y
    · have h' : (NatState.ofWords s m).reg x < (NatState.ofWords s m).reg y := h
      obtain ⟨es,t,mt,r,hc,he⟩ := iha s m (by simpa [Code.fixedSafe,h'] using safe)
      refine ⟨_,_,_,Runs.ifLt (by simpa [h] using r),?_,by simpa [fixedEval,h'] using he⟩
      change 1+traceCost es ≤ 1+a.slots+b.slots
      omega
    · have h' : ¬ (NatState.ofWords s m).reg x < (NatState.ofWords s m).reg y := h
      obtain ⟨es,t,mt,r,hc,he⟩ := ihb s m (by simpa [Code.fixedSafe,h'] using safe)
      refine ⟨_,_,_,Runs.ifLt (by simpa [h] using r),?_,by simpa [fixedEval,h'] using he⟩
      change 1+traceCost es ≤ 1+a.slots+b.slots
      omega
  | ifEq x y a b iha ihb =>
    by_cases h : s x = s y
    · have h' : (NatState.ofWords s m).reg x = (NatState.ofWords s m).reg y := congrArg Fin.val h
      obtain ⟨es,t,mt,r,hc,he⟩ := iha s m (by simpa [fixedSafe,h'] using safe)
      refine ⟨_,_,_,Runs.ifEq (by simpa [h] using r),?_,by simpa [fixedEval,h'] using he⟩
      change 1+traceCost es ≤ 1+a.slots+b.slots
      omega
    · have h' : (NatState.ofWords s m).reg x ≠ (NatState.ofWords s m).reg y := fun e => h (Fin.ext e)
      obtain ⟨es,t,mt,r,hc,he⟩ := ihb s m (by simpa [fixedSafe,h'] using safe)
      refine ⟨_,_,_,Runs.ifEq (by simpa [h] using r),?_,by simpa [fixedEval,h'] using he⟩
      change 1+traceCost es ≤ 1+a.slots+b.slots
      omega
  | store a v => exact ⟨_,_,_,Runs.store pub macros a v s m,le_rfl,ofWords_update_mem ..⟩
  | nop | constant | publicWord | copy | binary | load =>
    obtain ⟨es,t,r,hc,he⟩ := Code.runReadOnly _ pub macros m s safe
    exact ⟨es,t,m,r,hc,congrArg (fun z => NatState.mk z (readings m)) he⟩
  | _ => exact safe.elim

/-- Sequencing bounded executions adds the two time allowances. -/
theorem BoundedRun.seq {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {a b : Code} {s : Bank w} {m : Memory w} {v t : ℕ} {P Q : NatState → Prop}
    (first : BoundedRun pub macros a s m v P)
    (next : ∀ u mu, P (.ofWords u mu) → BoundedRun pub macros b u mu t Q) :
    BoundedRun pub macros (.seq a b) s m (v+t) Q := by
  obtain ⟨es,u,mu,r,hr,hp⟩ := first
  obtain ⟨fs,z,mz,r',hr',hq⟩ := next u mu hp
  exact ⟨_,z,mz,r.seq r',(VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add hr hr'),hq⟩

/-- Weaken a postcondition or enlarge the allowed tick budget. -/
theorem BoundedRun.mono {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s : Bank w} {m : Memory w} {v t : ℕ} {P Q : NatState → Prop}
    (run : BoundedRun pub macros c s m v P) (hb : v ≤ t) (hq : ∀ z, P z → Q z) :
    BoundedRun pub macros c s m t Q := by
  obtain ⟨es,u,mu,r,hc,hp⟩ := run
  exact ⟨es,u,mu,r,hc.trans hb,hq _ hp⟩

/-- A native counted loop consumes one guard tick per iteration and one final guard tick.
The supplied invariant includes the actual counter and bound registers at every stage. -/
theorem run_counted_loop {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (x y : Reg) (body : Code) (N cost : ℕ) (P : ℕ → NatState → Prop)
    (regs : ∀ i z, P i z → z.reg x = i ∧ z.reg y = N)
    (step : ∀ i < N, ∀ s m, P i (.ofWords s m) → BoundedRun pub macros body s m cost (P (i+1)))
    (i : ℕ) (hi : i ≤ N) (s : Bank w) (m : Memory w) (hp : P i (.ofWords s m)) :
    BoundedRun pub macros (.whileLt x y body) s m ((N-i)*(cost+1)+1) (P N) := by
  obtain ⟨hx,hy⟩ := regs i _ hp
  change (s x).val = i at hx
  change (s y).val = N at hy
  by_cases h : i = N
  · rw [h] at hp ⊢
    exact ⟨_,s,m,Runs.whileDone (show ¬ (s x).val < (s y).val by omega),by simp [traceCost,tick,
      VPVNP.RAMBuckets.cost,TeamTranscript.Action.extra],hp⟩
  · have hlt : i < N := by omega
    obtain ⟨es,u,mu,r,hc,hq⟩ := step i hlt s m hp
    obtain ⟨fs,z,mz,r',hc',hp'⟩ := run_counted_loop pub macros x y body N cost P regs step
      (i+1) hlt u mu hq
    refine ⟨_,z,mz,Runs.whileStep (show (s x).val < (s y).val by omega) r r',?_,hp'⟩
    change 1 + traceCost (es ++ fs) ≤ _
    rw [show traceCost (es ++ fs) = traceCost es + traceCost fs from VPVNP.RAMBuckets.cost_append ..]
    have he : N-i = (N-(i+1))+1 := by omega
    rw [he, Nat.add_mul, one_mul]
    omega
termination_by N-i

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionBit
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open DiagonalResidueRAM (effect effect_runs)

variable {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)

/-- Chronological trace costs add under sequential composition. -/
theorem cost_append (es fs : List (TeamRAM.Event w)) :
    traceCost (es ++ fs) = traceCost es + traceCost fs := VPVNP.RAMBuckets.cost_append ..

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISALoops
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- Any returned history of a loop preserves every invariant preserved by
successful body executions and leaves its actual guard false. -/
theorem Runs.while_invariant {c : Code} {s m es t mt} (run : Runs pub macros c s m es t mt)
    (cursor bound : Reg) (body : Code) (Inv : Bank w → Memory w → Prop)
    (step : ∀ {s m es t mt}, Inv s m → s cursor < s bound →
      Runs pub macros body s m es t mt → Inv t mt)
    (same : c = .whileLt cursor bound body) (init : Inv s m) :
    Inv t mt ∧ ¬ t cursor < t bound := by
  induction run with
  | atom ha _ _ => subst same; cases ha
  | seq | ifEq | ifLt | choose => contradiction
  | whileDone guard => cases same; exact ⟨init,guard⟩
  | whileStep guard first loop ih₁ ih₂ =>
    cases same
    exact ih₂ rfl (step init guard first)

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallyBits
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyBits
open scoped Fin.CommRing

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA
open DiagonalResidueRAM (word word_val TraceOK effect effect_runs)

/-- Untouched registers are preserved across a sequence of instructions. -/
theorem Preserves.trans {w : ℕ} {d : List Reg} {s t z : Bank w}
    (h : Preserves d s t) (h' : Preserves d t z) : Preserves d s z :=
  fun i hi => (h' i hi).trans (h i hi)

private theorem word_eq {w a : ℕ} (x : Word w) (h : x.val = a) : x = word w a := by
  rw [← h]
  exact Fin.ext (word_val w _ x.isLt).symm

/-- One legal bit consumes seven native ticks. Arithmetic takes place in words,
so the last doubling may wrap without altering the accumulated result. -/
theorem bitBody_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (b : Bool) (hone : (s 63).val = 1)
    (hb : (m (s 50).val).val = b.toNat) :
    ∃ es t, Runs pub mac bitBody s m es t m ∧ TraceOK es [] 7 ∧ Preserves digitScratch s t ∧
      t 50 = s 50+1 ∧ t 55 = s 55+1 ∧ t 56 = s 56 + word w b.toNat * s 57 ∧ t 57 = s 57+s 57 := by
  let u := Function.update s (59 : Reg) (m (s 50).val)
  let e := effect false u m digitUpdate
  have h63 : s 63 = 1 := word_eq _ hone
  have h59 : m (s 50).val = word w b.toNat := word_eq _ hb
  have hle : ¬ u 63 < u 59 := by
    change ¬ (u 63).val < (u 59).val
    cases b <;> simp [u, hone, hb]
  have update := effect_runs pub mac false u m digitUpdate (by decide)
  have hm : e.mem = m := rfl
  change Runs pub mac digitUpdate u m e.trace e.bank e.mem at update
  rw [hm] at update
  have step := Runs.seq (Runs.load pub mac 59 50 s m)
    (Runs.ifLt (a := .reject) (x := 63) (y := 59) (b := digitUpdate)
      (s := u) (by simpa only [ite_eq_right hle] using update))
  refine ⟨_,e.bank,step,?_,?_,?_⟩
  · simp [e, digitUpdate, Code.block, effect, TraceOK, tick]
  · intro i hi
    simp only [digitScratch,List.mem_cons,not_or] at hi
    simp [e,digitUpdate,Code.block,effect,u,Function.update,hi]
  · simp [e,digitUpdate,Code.block,effect,u,Function.update,BinaryOp.eval,h63,h59]

/-- The digit loop at an arbitrary current position adds the natural value of the
remaining little-endian bits times the current place. It performs no writes. -/
theorem bitLoop_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (bs : List Bool) {p j width : ℕ}
    (hp : (s 50).val = p) (hj : (s 55).val = j) (hw : (s 52).val = width) (hone : (s 63).val = 1)
    (hlen : j+bs.length = width) (hfit : p+bs.length < 2^w) (hbits : BitsAt m p bs) :
    ∃ es t, Runs pub mac (.whileLt 55 52 bitBody) s m es t m ∧ TraceOK es [] (8*bs.length+1) ∧
      Preserves digitScratch s t ∧ (t 50).val = p+bs.length ∧
      t 56 = s 56 + s 57 * word w (VPVNP.TapeWord.value bs) := by
  induction bs generalizing s p j with
  | nil =>
    have heq : s 55 = s 52 := Fin.ext (by simp_all)
    refine ⟨_,s,.whileDone (by simp [heq]),?_,(fun _ _ => rfl),by simpa using hp,?_⟩
    · simp [TraceOK,tick]
    · simp [VPVNP.TapeWord.value]
  | cons b bs ih =>
    obtain ⟨hb,hrest⟩ := hbits
    obtain ⟨es,t,run,htrace,hpres,hp',hj',ha',hv'⟩ := bitBody_runs pub mac s m b hone (hp ▸ hb)
    have hval1 : (1 : Word w).val = 1 := by
      rw [← show s 63 = 1 from word_eq _ hone,hone]
    have hp'' : (t 50).val = p+1 := by
      rw [hp', Fin.val_add_eq_of_add_lt (by simp only [hp,hval1]; simp at hfit; omega), hp,hval1]
    have hj'' : (t 55).val = j+1 := by
      have hbound : width < 2^w := hw ▸ (s 52).isLt
      rw [hj', Fin.val_add_eq_of_add_lt (by simp only [hj,hval1]; simp at hlen; omega),hj,hval1]
    have hguard : s 55 < s 52 := by
      change (s 55).val < (s 52).val
      simp only [List.length_cons] at hlen
      omega
    obtain ⟨fs,z,next,hft,hpZ,hptr,hacc⟩ := ih t hp'' hj'' ((congrArg Fin.val (hpres 52 (by decide))).trans hw)
      ((congrArg Fin.val (hpres 63 (by decide))).trans hone) (by simp at hlen; omega)
      (by simp at hfit; omega) hrest
    refine ⟨_,z,.whileStep hguard run next,?_, hpres.trans hpZ, ?_, ?_⟩
    · have he : 7+(8*bs.length+1)+1 = 8*(b::bs).length+1 := by simp; omega
      simpa only [he, List.nil_append] using (htrace.append hft).cons_tick
    · simp only [List.length_cons]; omega
    · rw [hacc,ha',hv']
      rw [VPVNP.TapeWord.value, DiagonalResidueRAM.word_add,
        show word w (2 * VPVNP.TapeWord.value bs) = word w 2 * word w (VPVNP.TapeWord.value bs) from Fin.ext (Nat.mul_mod ..),
        DiagonalResidueRAM.word_two]
      ring

end DiagonalTallyBits

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallyBitsLoop
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyBits

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA
open DiagonalResidueRAM (word word_val TraceOK effect effect_runs)
open VPVNP.TapeWord (value value_lt)

variable {w : ℕ}

private theorem bits_congr (m m' : Memory w) (p : ℕ) (bs : List Bool) (hb : BitsAt m p bs)
    (he : ∀ j, p ≤ j → j < p+bs.length → m' j = m j) : BitsAt m' p bs := by
  induction bs generalizing p with
  | nil => trivial
  | cons b bs ih =>
    have h := he p le_rfl (by simp)
    refine ⟨h ▸ hb.1, ih _ hb.2 (fun j hj hn => he j (by omega) ?_)⟩
    simp at *; omega

/-- The encoded words can be read from any memory agreeing throughout the raw bit interval. -/
theorem words_congr (m m' : Memory w) (p width : ℕ) (xs : List (List Bool))
    (hx : WordsAt m p xs) (hw : ∀ b ∈ xs, b.length = width)
    (he : ∀ j, p ≤ j → j < p+xs.length*width → m' j = m j) : WordsAt m' p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons b xs ih =>
    have h := hw b List.mem_cons_self
    have he' : ∀ j, p ≤ j → j < p+width+xs.length*width → m' j = m j := by
      simpa [Nat.succ_mul, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using he
    refine ⟨bits_congr _ _ _ _ hx.1 (fun j hj hh => he' j hj (by omega)),
      ih (p+b.length) hx.2 (fun l hl => hw _ (.tail _ hl)) ?_⟩
    intro j hj hn; exact he' j (by omega) (by omega)

/-- A complete word consumes three setup instructions, eight instructions per
bit including its loop test, a terminal bit-loop test, and three write instructions. -/
theorem wordBody_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (bs : List Bool) {p d i : ℕ}
    (hp : (s 50).val = p) (hd : (s 53).val = d) (hi : (s 54).val = i)
    (hw : (s 52).val = bs.length) (hone : (s 63).val = 1)
    (hfit : p+bs.length < 2^w) (hdfit : d+1 < 2^w) (hifit : i+1 < 2^w)
    (hb : BitsAt m p bs) :
    ∃ es t, Runs pub mac wordBody s m es t (Function.update m d (word w (value bs))) ∧
      TraceOK es [] (8*bs.length+7) ∧ Preserves scratch s t ∧
      (t 50).val = p+bs.length ∧ (t 53).val = d+1 ∧ (t 54).val = i+1 := by
  let a := effect false s m startWord
  have ha := effect_runs pub mac false s m startWord (by decide)
  change Runs pub mac startWord s m a.trace a.bank m at ha
  have a50 : (a.bank 50).val = p := by simpa [a,startWord,effect,Code.block,Function.update] using hp
  have a55 : (a.bank 55).val = 0 := by simp [a,startWord,effect,Code.block,Function.update]
  have a52 : (a.bank 52).val = 0+bs.length := by simpa [a,startWord,effect,Code.block,Function.update] using hw
  have a63 : (a.bank 63).val = 1 := by simpa [a,startWord,effect,Code.block,Function.update] using hone
  obtain ⟨fs,y,loop,ht,hy,hy50,hy56⟩ := bitLoop_runs pub mac a.bank m bs a50 a55 a52 a63 rfl hfit hb
  have h1 : s 63 = 1 := Fin.ext (by rw [hone, ← DiagonalResidueRAM.word_one]; exact
    (word_val w 1 (hone ▸ (s 63).isLt)).symm)
  have hyacc : y 56 = word w (value bs) := by
    simpa [a,startWord,Code.block,effect,Function.update,h1] using hy56
  have y53 : (y 53).val = d := by
    rw [hy 53 (by decide)]
    simpa [a,startWord,Code.block,effect,Function.update] using hd
  have y54 : (y 54).val = i := by
    rw [hy 54 (by decide)]
    simpa [a,startWord,Code.block,effect,Function.update] using hi
  have y63 : (y 63).val = 1 := (congrArg Fin.val (hy 63 (by decide))).trans a63
  let e := effect false y m finishWord
  have run := effect_runs pub mac false y m finishWord (by decide)
  change Runs pub mac finishWord y m e.trace e.bank e.mem at run
  have hem : e.mem = Function.update m d (word w (value bs)) := by
    simp [e,finishWord,Code.block,effect,y53,hyacc]
  rw [hem] at run
  refine ⟨_,e.bank,.seq ha (.seq loop run),?_,?_,?_,?_,?_⟩
  · have hta : TraceOK a.trace [] 3 := by simp [a,startWord,Code.block,effect,TraceOK,tick]
    have hte : TraceOK e.trace [] 3 := by simp [e,finishWord,Code.block,effect,TraceOK,tick]
    have he : 3 + (8*bs.length+1+3) = 8*bs.length+7 := by omega
    simpa only [List.nil_append, he] using hta.append (ht.append hte)
  · intro j hj
    have hd' : j ∉ digitScratch := fun h => hj (by simpa [scratch,digitScratch] using
      (show j = 50 ∨ j = 53 ∨ j = 54 ∨ j = 55 ∨ j = 56 ∨ j = 57 ∨ j = 59 ∨ j = 60 ∨ j = 61 from by
        simp [digitScratch] at h; tauto))
    have h₁ := hy j hd'
    simp [scratch] at hj
    simpa [e,finishWord,Code.block,effect,a,startWord,Function.update,hj] using h₁
  · simpa [e,finishWord,Code.block,effect,Function.update] using hy50
  · simp only [e,finishWord,Code.block,effect,BinaryOp.eval]
    simp [Function.update,Fin.val_add_eq_of_add_lt (show (y 53).val+(y 63).val < 2^w by omega),y53,y63]
  · simp only [e,finishWord,Code.block,effect,BinaryOp.eval]
    simp [Function.update,Fin.val_add_eq_of_add_lt (show (y 54).val+(y 63).val < 2^w by omega),y54,y63]

/-- All words are packed in sequence, on disjoint bounded input and output intervals.
The destination stores coincide with the mathematical little-endian interpretation. -/
theorem wordsLoop_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (xs : List (List Bool)) {p d i width total : ℕ}
    (hp : (s 50).val = p) (hd : (s 53).val = d) (hi : (s 54).val = i)
    (hc : (s 51).val = total) (hw : (s 52).val = width) (hone : (s 63).val = 1)
    (hlen : i+xs.length = total) (hwidth : ∀ b ∈ xs, b.length = width)
    (hfit : p+xs.length*width < 2^w) (hdfit : d+xs.length < 2^w)
    (hsep : p+xs.length*width ≤ d ∨ d+xs.length ≤ p) (hb : WordsAt m p xs) :
    ∃ es t, Runs pub mac (.whileLt 54 51 wordBody) s m es t (outputMemory m d xs) ∧
      TraceOK es [] (xs.length*(8*width+8)+1) ∧ Preserves scratch s t ∧
      (t 50).val = p+xs.length*width ∧ (t 53).val = d+xs.length := by
  induction xs generalizing s m p d i with
  | nil =>
    have heq : s 54 = s 51 := Fin.ext (by simp_all)
    refine ⟨_,s,.whileDone (by simp [heq]),?_,(fun _ _ => rfl),by simpa using hp,by simpa using hd⟩
    simp [TraceOK,tick]
  | cons b xs ih =>
    obtain ⟨hbits,hrest⟩ := hb
    have hbwidth := hwidth b List.mem_cons_self
    have hn := fun l (h : l ∈ xs) => hwidth l (.tail b h)
    simp only [List.length_cons, Nat.succ_mul] at hlen hfit hdfit hsep
    have htotal : total < 2^w := hc ▸ (s 51).isLt
    have guard : s 54 < s 51 := by change (s 54).val < (s 51).val; omega
    obtain ⟨es,t,run,htrace,hp',ht50,ht53,ht54⟩ := wordBody_runs pub mac s m b hp hd hi
      (hw.trans hbwidth.symm) hone (by omega) (by omega) (by omega) hbits
    let m' := Function.update m d (word w (value b))
    have hr : WordsAt m' (p+b.length) xs :=
      words_congr m m' _ width xs hrest hn (fun j hj hj' => by
        have : j ≠ d := by omega
        simp [m',this])
    obtain ⟨fs,z,loop,hft,hpr,hz50,hz53⟩ := ih t m' ht50 ht53 ht54
      ((congrArg Fin.val (hp' 51 (by decide))).trans hc) ((congrArg Fin.val (hp' 52 (by decide))).trans hw)
      ((congrArg Fin.val (hp' 63 (by decide))).trans hone) (by omega) hn (by omega) (by omega)
      (by omega) hr
    refine ⟨_,z,.whileStep guard run loop,?_,hp'.trans hpr,by simp only [List.length_cons, Nat.succ_mul]; omega,by simp only [List.length_cons]; omega⟩
    have he : 8*b.length+7+(xs.length*(8*width+8)+1)+1 = (b::xs).length*(8*width+8)+1 := by rw [List.length_cons,Nat.succ_mul xs.length (8*width+8)]; omega
    simpa only [he, List.nil_append] using (htrace.append hft).cons_tick

end DiagonalTallyBits

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallyBitsWidth
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyBits

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA
open DiagonalResidueRAM (TraceOK effect effect_runs)

/-- The physical width test accepts every fitting width, preserving every register
other than the two scratch values used for the high-bit calculation. -/
theorem widthGuard_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (hone : (s 63).val = 1) (hfit : (s 52).val ≤ w) :
    ∃ es t, Runs pub mac widthGuard s m es t m ∧ TraceOK es [] (widthTicks (s 52).val) ∧
      Preserves [60,61] s t := by
  let a := Function.update s (60 : Reg) (0 : Word w)
  have init : Runs pub mac (.constant 60 0) s m [tick w] a m := Runs.localStep _ rfl rfl
  by_cases hz : (s 52).val = 0
  · have eq : a 52 = a 60 := by apply Fin.ext; simp [a,hz]
    have tail : Runs pub mac (.ifEq 52 60 .nop (.seq (.binary .sub 61 52 63) (.seq (.binary .shiftLeft 61 63 61)
      (.ifEq 61 60 .reject .nop)))) a m [tick w,tick w] a m :=
      .ifEq (by rw [ite_eq_left eq]; exact Runs.localStep _ rfl rfl)
    refine ⟨_,a,.seq init tail,?_,?_⟩
    · simp [TraceOK,tick,widthTicks,hz]
    · intro j hj
      simp at hj
      simp [a,hj]
  · have neq : a 52 ≠ a 60 := fun he => hz (by simpa [a] using congrArg Fin.val he)
    let y := Function.update a (61 : Reg) (a 52-a 63)
    let z := Function.update y (61 : Reg) (BinaryOp.shiftLeft.eval (y 63) (y 61))
    have sub : Runs pub mac (.binary .sub 61 52 63) a m [tick w] y m := Runs.localStep _ rfl rfl
    have shift : Runs pub mac (.binary .shiftLeft 61 63 61) y m [tick w] z m := Runs.localStep _ rfl rfl
    have hle : s 63 ≤ s 52 := by change (s 63).val ≤ (s 52).val; omega
    have sy : (y 61).val = (s 52).val-1 := by simp [y,a,Fin.sub_val_of_le hle,hone]
    have sy63 : (y 63).val = 1 := by simpa [y,a,Function.update] using hone
    have hk : (s 52).val-1 < w := by omega
    have hpow : 2 ^ ((s 52).val-1) < 2^w := Nat.pow_lt_pow_right Nat.one_lt_two hk
    have high : (z 61).val = 2 ^ ((s 52).val-1) := by
      simp [z,BinaryOp.eval,sy,sy63,hk,Nat.shiftLeft_eq,Nat.mod_eq_of_lt hpow]
    have zero : (z 60).val = 0 := by simp [z,y,a,Function.update]
    have test : z 61 ≠ z 60 := fun he => by rw [he,zero] at high; exact (Nat.ne_of_gt (Nat.two_pow_pos _)) high.symm
    have yes : Runs pub mac (.ifEq 61 60 .reject .nop) z m [tick w,tick w] z m :=
      .ifEq (by rw [ite_eq_right test]; exact Runs.localStep _ rfl rfl)
    have main := Runs.ifEq (s := a) (x := 52) (y := 60) (a := .nop)
      (b := .seq (.binary .sub 61 52 63) (.seq (.binary .shiftLeft 61 63 61) (.ifEq 61 60 .reject .nop)))
      (by simpa only [ite_eq_right neq] using Runs.seq sub (Runs.seq shift yes))
    refine ⟨_,z,.seq init main,?_,?_⟩
    · simp [TraceOK,tick,widthTicks,hz]
    · intro j hj
      simp at hj
      simp [z,y,a,Function.update,hj]

end DiagonalTallyBits

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISABroadcastModel
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- The reference partner differs from the caller and is a real team. -/
theorem BroadcastFrame.partner_spec (f : BroadcastFrame) (h : 2 < f.teams) :
    f.partner ≠ f.team ∧ f.partner < f.teams := by
  unfold partner
  split <;> omega

/-- Every allocated physical block bit precedes the scratch frame. -/
theorem BroadcastFrame.addr_lt_input (f : BroadcastFrame) {w b : ℕ} (fit : f.Fits w b)
    {v j : ℕ} (hv : v < f.teams) (hd : v ≠ f.team) (hj : j < f.capacity) :
    f.addr v j < f.processors*f.stride := by
  have hj' : j < f.processors * f.link := by simpa only [capacity, Nat.mul_comm] using hj
  obtain ⟨hdiv,_,hu⟩ := physicalBitAddress_bounds fit.own hv hd fit.width hj'
  have hh := Nat.mul_le_mul_right f.stride (Nat.succ_le_of_lt hdiv)
  rw [Nat.succ_mul] at hh
  change physicalBitAddress f.team f.teams f.literal f.link v j < _
  change _ < j/f.link*f.stride + f.literal + (f.teams-1)*f.link at hu
  have hls : f.literal + (f.teams-1)*f.link ≤ f.stride := by dsimp [stride]; omega
  omega

private theorem readFrameSafeFixed {w : ℕ} (d : Reg) (f : Word 8) (pub : Arg → ℕ) (mem : ℕ → ℕ)
    (s : Reg → ℕ) :
    (readFrame d 62 63 f).safeReadOnly w pub mem s ↔ pub 0+f.val < 2^w := by
  simp (config := { decide := true }) [readFrame, Code.block, Code.safeReadOnly, Code.evalNat,
    addressOpFits]
  omega

/-- The fixed header setup computes the capacity and the reference partner on
the true shared memory and satisfies all guards. -/
theorem headerSetup_run {w : ℕ} (f : BroadcastFrame) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (image : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val) :
    ∃ es t, Runs pub macros headerSetup s m es t m ∧ traceCost es ≤ headerSetup.slots ∧
      f.Stable (readings t) := by
  obtain ⟨h0,h1,h2,_,h4,h5,h25⟩ := image
  have hframe : (pub 0).val+25 < 2^w := by have := fit.frame; have := fit.out; omega
  have hframe' : readings pub 0+25 < 2^w := hframe
  have hpair : f.link ≤ f.stride := by
    have h := Nat.le_mul_of_pos_left f.link (by have := fit.three; omega : 0 < f.teams-1)
    exact h.trans (Nat.le_add_left ..)
  have hcap : f.link*f.processors < 2^w := by
    calc
      _ = f.processors*f.link := Nat.mul_comm ..
      _ ≤ f.processors*f.stride := Nat.mul_le_mul_left _ hpair
      _ ≤ (pub 0).val := fit.input
      _ < 2^w := by omega
  have hraw := fit.cap
  change f.header ≤ f.link*f.processors at hraw
  have hteamPos : 0 < f.teams := by have := fit.three; omega
  have hw : w ≠ 0 := by rintro rfl; simp at hframe
  have hs : headerSetup.safeReadOnly w (readings pub) (readings m) (readings s) := by
    by_cases ht : f.team = 0 <;>
      simp (config := {decide := true}) [headerSetup, Code.block, Code.safeReadOnly, Code.evalNat,
        readFrameSafeFixed, readFrameFixed, requireLt, addressOpFits, addressOp, h0,h1,h2,h4,h5,h25,
        ht, fit.three, fit.own, hteamPos, fit.procs, fit.width, fit.branch, not_lt.mpr hraw, hcap, hw] <;> omega
  obtain ⟨es,t,run,cost,hr⟩ := headerSetup.runReadOnly pub macros m s hs
  refine ⟨es,t,run,cost,?_⟩
  rw [hr]
  by_cases ht : f.team = 0 <;>
    simp (config := {decide := true}) [headerSetup, Code.block, Code.evalNat, readFrameFixed, requireLt,
      addressOp, BroadcastFrame.Stable, BroadcastFrame.capacity, BroadcastFrame.partner, h0,h1,h2,h4,h5,
      h25, ht, fit.three, fit.own, fit.procs, fit.width, fit.branch, not_lt.mpr hraw]

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISAAddressFit
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

private theorem readFrameSafe {w : ℕ} (d : Reg) (f : Word 8) (pub : Arg → ℕ) (mem : ℕ → ℕ)
    (s : Reg → ℕ) :
    (readFrame d 62 63 f).safeReadOnly w pub mem s ↔ pub 0 + f.val < 2^w := by
  simp (config := { decide := true }) [readFrame, Code.block, Code.safeReadOnly, Code.evalNat,
    addressOpFits]
  omega

/-- Fitting the stride, the frame, and the final physical address suffices for
every intermediate arithmetic operation and the positive link divisor. -/
theorem physicalAddress_safe {w : ℕ} (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ)
    (frameRoom : pub 0 + 4 < 2^w) (teamsPos : 0 < frameField pub mem 1)
    (linkPos : 0 < frameField pub mem 4) (distinct : s 30 ≠ frameField pub mem 0)
    (strideRoom : 2 * frameField pub mem 3 + (frameField pub mem 1 - 1) * frameField pub mem 4 < 2^w)
    (addrRoom : physicalBitAddress (frameField pub mem 0) (frameField pub mem 1) (frameField pub mem 3)
      (frameField pub mem 4) (s 30) (s 31) < 2^w) :
    physicalAddress.safeReadOnly w pub mem s := by
  have nonzero : w ≠ 0 := by rintro rfl; simp at frameRoom
  by_cases side : s 30 < frameField pub mem 0 <;>
    simp (config := { decide := true }) [physicalAddress, Code.block, Code.safeReadOnly, readFrameSafe,
      readFrameFixed, Code.evalNat, addressOp, addressOpFits, side] <;>
    simp only [physicalBitAddress, side, ite_true, ite_false] at addrRoom <;>
    rw [Nat.mul_comm 2, Nat.add_comm (frameField pub mem 3 * 2)] at strideRoom addrRoom <;>
    omega

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISABroadcastRead
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- Every physical read is the actual word in the selected processor input.
The destination is the only low register that changes. -/
theorem readPhysical_run {w : ℕ} (f : BroadcastFrame) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (partner position dst : Reg) (hj : position.val < 30)
    (image : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (realTeam : (s partner).val < f.teams) (other : (s partner).val ≠ f.team)
    (inBlock : (s position).val < f.capacity) :
    ∃ es t, Runs pub macros (readPhysical partner position dst) s m es t m ∧
      traceCost es ≤ (readPhysical partner position dst).slots ∧
      ∀ k : Reg, k.val < 30 → t k = if k = dst then m (f.addr (s partner).val (s position).val) else s k := by
  let a : Bank w := Function.update s 30 (s partner)
  let b : Bank w := Function.update a 31 (a position)
  have hpos : a position = s position := Function.update_of_ne (by
    intro he
    rw [he] at hj
    contradiction) ..
  have bx : (b 30).val = (s partner).val := by simp [b,a,Function.update]
  have bj : (b 31).val = (s position).val := by simp [b,hpos]
  obtain ⟨hteam,hcount,_,hlit,hlink,_,_⟩ := image
  have input := f.addr_lt_input fit realTeam other inBlock
  have hs : physicalAddress.safeReadOnly w (readings pub) (readings m) (readings b) := by
    apply physicalAddress_safe
    · change (pub 0).val+4 < _
      have := fit.frame; have := fit.out; omega
    · rw [hcount]; exact zero_lt_two.trans fit.three
    · rw [hlink]; exact fit.width
    · change (b 30).val ≠ _
      rwa [bx,hteam]
    · rw [hcount,hlink,hlit]
      change f.stride < 2^w
      exact lt_of_le_of_lt ((Nat.le_mul_of_pos_left _ fit.procs).trans fit.input) (pub 0).isLt
    · rw [hteam,hcount,hlit,hlink]
      change f.addr (b 30).val (b 31).val < 2^w
      rw [bx,bj]
      exact input.trans_le (fit.input.trans (pub 0).isLt.le)
  obtain ⟨es,t,run,cost,addr,bank,_⟩ := physicalAddress_run pub macros m b hs
  change (t 48).val = physicalBitAddress _ _ _ _ _ _ at addr
  rw [hteam,hcount,hlit,hlink,bx,bj] at addr
  change (t 48).val = f.addr (s partner).val (s position).val at addr
  have x : Runs pub macros (.copy 30 partner) s m [tick w] a m := Runs.localStep m rfl rfl
  have y : Runs pub macros (.copy 31 position) a m [tick w] b m := Runs.localStep m rfl rfl
  let z := Function.update t dst (m (t 48).val)
  refine ⟨_,z,x.seq (y.seq (run.seq (Runs.load pub macros dst 48 t m))),?_,?_⟩
  · change 1 + (1 + traceCost (es ++ [_])) ≤ 1 + (1 + (physicalAddress.slots+1))
    rw [show traceCost (es++[_]) = traceCost es+1 from VPVNP.RAMBuckets.cost_append ..]
    omega
  · intro k hk
    have h30 : k ≠ 30 := by intro he; rw [he] at hk; contradiction
    have h31 : k ≠ 31 := by intro he; rw [he] at hk; contradiction
    by_cases hd : k = dst
    · simp [z,hd,addr]
    · rw [ite_eq_right hd, show z k = t k from Function.update_of_ne hd .., bank k hk]
      simp [b,a,h30,h31]

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISABroadcastCopy
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

private theorem copied_zero (f : BroadcastFrame) (m : ℕ → ℕ) : f.copied m 0 = m := by
  funext a
  simp [BroadcastFrame.copied]

private theorem copied_next_C130 (f : BroadcastFrame) (m : ℕ → ℕ) (i : ℕ) :
    Function.update (f.copied m i) (f.dst+i) (m (f.addr f.partner i)) = f.copied m (i+1) := by
  funext a
  by_cases h : a = f.dst+i
  · subst a; simp [BroadcastFrame.copied]
  · rw [Function.update_of_ne h]
    unfold BroadcastFrame.copied
    split_ifs with h₁ h₂ <;> first | rfl | omega

/-- Original physical words and frame fields precede the output copy. -/
theorem BroadcastFrame.copied_before (f : BroadcastFrame) (m : ℕ → ℕ) (count addr : ℕ)
    (h : addr < f.dst) : f.copied m count addr = m addr := by
  simp [copied,not_le.mpr h]

/-- Every copied bit equals the reference physical bit at the same offset. -/
theorem BroadcastFrame.copied_at (f : BroadcastFrame) (m : ℕ → ℕ) {i count : ℕ}
    (hi : i < count) : f.copied m count (f.dst+i) = m (f.addr f.partner i) := by
  simp [copied, hi]

/-- Writing the header copy never changes any of the seven header-control fields. -/
theorem BroadcastFrame.copied_image (f : BroadcastFrame) {w : ℕ} {pub : Arg → ℕ} {m : ℕ → ℕ}
    (fit : f.Fits w (pub 0)) (image : f.At pub m) (count : ℕ) : f.At pub (f.copied m count) := by
  have before (j : ℕ) (hj : j ≤ 25) :
      frameField pub (f.copied m count) j = frameField pub m j :=
    f.copied_before m count (pub 0+j) (by have := fit.frame; omega)
  simp only [At, before 0 (by decide), before 1 (by decide), before 2 (by decide), before 3 (by decide), before 4 (by decide), before 5 (by decide), before 25 (by decide)]
  exact image

private theorem copyHeaderBit_run {w : ℕ} (f : BroadcastFrame) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (original : ℕ → ℕ) (bits : f.ReferenceBits original)
    (image : f.At (readings pub) original) (fit : f.Fits w (pub 0).val)
    (i : ℕ) (hi : i < f.header) (s : Bank w) (m : Memory w)
    (inv : CopyAt f original i (.ofWords s m)) :
    BoundedRun pub macros copyHeaderBit s m copyHeaderBit.slots (CopyAt f original (i+1)) := by
  obtain ⟨stable, cursor, memEq⟩ := inv
  change f.Stable (readings s) at stable
  change (s 10).val = i at cursor
  change readings m = f.copied original i at memEq
  have fm : f.At (readings pub) (readings m) := memEq ▸ f.copied_image fit image i
  have partner : (s 8).val = f.partner := stable.2.2.2.2.2.2.2.2.1
  obtain ⟨other,good⟩ := f.partner_spec fit.three
  obtain ⟨es,t,read,cost,hr⟩ := readPhysical_run f pub macros s m 8 10 12 (by decide) fm fit
    (partner ▸ good) (partner ▸ other) (cursor ▸ hi.trans_le fit.cap)
  have before : f.addr f.partner i < f.dst :=
    (f.addr_lt_input fit good other (hi.trans_le fit.cap)).trans_le
      (fit.input.trans (by have := fit.frame; omega))
  have h12 : (t 12).val = original (f.addr f.partner i) := by
    have e := congrArg Fin.val (hr 12 (by decide))
    simpa [readings,partner,cursor,← show readings m (f.addr f.partner i) =
      original (f.addr f.partner i) by rw [memEq, f.copied_before original i _ before]] using e
  have low (k : Reg) (hk : k.val < 30) (hne : k ≠ 12) : readings t k = readings s k :=
    congrArg Fin.val (by simpa [hne] using hr k hk)
  have st : f.Stable (readings t) := by
    simp only [BroadcastFrame.Stable, low 0 (by decide) (by decide), low 1 (by decide) (by decide), low 2 (by decide) (by decide), low 3 (by decide) (by decide), low 4 (by decide) (by decide), low 5 (by decide) (by decide), low 6 (by decide) (by decide), low 7 (by decide) (by decide), low 8 (by decide) (by decide), low 9 (by decide) (by decide), low 14 (by decide) (by decide)]
    exact stable
  have t10 : readings t 10 = i := (low 10 (by decide) (by decide)).trans cursor
  have t12 : readings t 12 = original (f.addr f.partner i) := h12
  have ⟨_,one,_,_,_,_,_,_,_,dest,two⟩ := st
  have inRange := bits i hi
  have hsafe : saveHeaderBit.fixedSafe w (readings pub) (.ofWords t m) := by
    simp (config := {decide:=true}) [saveHeaderBit,requireLt,Code.block,Code.fixedSafe,
      Code.fixedEval,Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,NatState.ofWords,
      one,dest,two,t10,t12,inRange]
    have := fit.out; omega
  obtain ⟨fs,u,mu,save,ct,post⟩ := saveHeaderBit.runFixed pub macros t m hsafe
  refine ⟨_,u,mu,read.seq save,(VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add cost ct),?_⟩
  rw [post]
  constructor
  · simpa (config := {decide:=true}) [saveHeaderBit, requireLt, Code.block, Code.fixedEval, Code.evalNat,
      addressOp,NatState.ofWords,BroadcastFrame.Stable,two,t12,inRange] using st
  · constructor
    · simp (config := {decide:=true}) [saveHeaderBit,requireLt,Code.block,Code.fixedEval,Code.evalNat,
        addressOp,NatState.ofWords,two,t12,inRange,t10,one]
    · simpa (config := {decide:=true}) [saveHeaderBit,requireLt,Code.block,Code.fixedEval,Code.evalNat,
        addressOp,NatState.ofWords,two,t12,inRange,t10,dest,memEq] using copied_next_C130 f original i

/-- The complete prefix copy has the exact memory image and preserves the
stable control registers at a cost linear in its declared width. -/
theorem copyHeader_run {w : ℕ} (f : BroadcastFrame) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (image : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (bits : f.ReferenceBits (readings m)) (stable : f.Stable (readings s)) :
    BoundedRun pub macros copyHeader s m (2+f.header*(copyHeaderBit.slots+1))
      (fun z ↦ f.Stable z.reg ∧ z.mem = f.copied (readings m) f.header) := by
  let t := Function.update s 10 (s 0)
  have reset : Runs pub macros (.copy 10 0) s m [tick w] t m := Runs.localStep m rfl rfl
  have start : CopyAt f (readings m) 0 (.ofWords t m) := by
    refine ⟨?_,?_,(copied_zero ..).symm⟩
    · simpa (config := {decide:=true}) [t,NatState.ofWords,readings,BroadcastFrame.Stable,Function.update]
        using stable
    · simpa [t,NatState.ofWords,readings] using stable.1
  obtain ⟨es,u,mu,run,cost,hpost⟩ := run_counted_loop pub macros 10 6 copyHeaderBit
    f.header copyHeaderBit.slots (CopyAt f (readings m))
    (fun _ _ h ↦ ⟨h.2.1,h.1.2.2.2.2.2.2.1⟩)
    (fun i hi s' m' inv ↦ copyHeaderBit_run f pub macros (readings m) bits image fit i hi s' m' inv)
    0 (Nat.zero_le _) t m start
  refine ⟨_,u,mu,reset.seq run,?_,hpost.1,hpost.2.2⟩
  change 1+traceCost es ≤ _
  simp only [Nat.sub_zero] at cost
  omega

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISAPartnerLoop
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

variable {w : ℕ}

/-- Recover the actual branch of a register equality test. -/
theorem Runs.splitEq {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {x y : Reg} {a b : Code} {s m es t mt} (r : Runs pub macros (.ifEq x y a b) s m es t mt) :
    ∃ fs, es = tick w :: fs ∧ Runs pub macros (if s x = s y then a else b) s m fs t mt := by
  cases r with
  | atom ha _ _ => cases ha
  | ifEq h => exact ⟨_,rfl,h⟩

variable {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8} {m : Memory w}
  {R u cost : ℕ} {Inv : Bank w → Prop} {ok : ℕ → Prop} {c : Code}

private theorem increment_partner (ctx : PartnerRegs R u Inv) {s : Bank w} (hs : Inv s)
    (hlt : (s 11).val < R) :
    ∃ t, Runs pub macros (.binary .add 11 11 1) s m [tick w] t m ∧ Inv t ∧
      (t 11).val = (s 11).val + 1 := by
  let t := Function.update s 11 (PrivateRAM.BinaryOp.eval .add (s 11) (s 1))
  have hv := ctx.values s hs
  have hR : R < 2^w := hv.2.2 ▸ (s 3).isLt
  refine ⟨t,Runs.localStep m rfl rfl,ctx.counter s hs _,?_⟩
  simp only [t, Function.update_self, PrivateRAM.BinaryOp.eval, Fin.val_add, hv.1]
  exact Nat.mod_eq_of_lt (by omega)

/-- Every valid incident block gives a returning native loop with a linear per-partner budget. -/
theorem partnerLoop_complete (ctx : PartnerRegs R u Inv)
    (check : PartnerCheck pub macros m R u cost c Inv ok)
    (good : ∀ i < R, i ≠ u → ok i) (s : Bank w) (hs : Inv s) (hle : (s 11).val ≤ R) :
    ∃ es t, Runs pub macros (partnerLoop c) s m es t m ∧
      traceCost es ≤ (R-(s 11).val)*(cost+4)+1 ∧ Inv t ∧ (t 11).val = R := by
  have hv := ctx.values s hs
  by_cases hlt : (s 11).val < R
  · have hlt' : s 11 < s 3 := show (s 11).val < (s 3).val by omega
    have branch : ∃ es t, Runs pub macros (.ifEq 11 2 .nop c) s m es t m ∧
        traceCost es ≤ cost+2 ∧ Inv t ∧ t 11 = s 11 := by
      by_cases he : s 11 = s 2
      · have hn : Runs pub macros .nop s m [tick w] s m := Runs.localStep m rfl rfl
        refine ⟨_,s,Runs.ifEq (by simpa [he] using hn),?_,hs,rfl⟩
        change 2 ≤ cost+2
        omega
      · have hu : (s 11).val ≠ u := fun h => he (Fin.ext (h.trans hv.2.1.symm))
        obtain ⟨es,t,r,hb,ht,hc⟩ := check.complete _ hlt hu s hs rfl (good _ hlt hu)
        refine ⟨_,t,Runs.ifEq (by simpa [he] using r),?_,ht,hc⟩
        change 1 + traceCost es ≤ cost+2
        omega
    obtain ⟨bs,v,b,hb,hv',hc⟩ := branch
    obtain ⟨z,r,hz,he⟩ := increment_partner (pub := pub) (macros := macros) (m := m)
      ctx hv' (hc ▸ hlt)
    rw [hc] at he
    obtain ⟨fs,t,rr,hr,ht,ho⟩ := partnerLoop_complete ctx check good z hz (by omega)
    refine ⟨_,t,Runs.whileStep hlt' (b.seq r) rr,?_,ht,ho⟩
    change 1 + traceCost ((bs ++ [tick w]) ++ fs) ≤ _
    simp only [traceCost, VPVNP.RAMBuckets.cost_append] at *
    have hn : R-(s 11).val = R-(z 11).val+1 := by omega
    rw [hn,Nat.add_mul,one_mul]
    change 1 + (_ + 1 + _) ≤ _
    omega
  · exact ⟨_,s,Runs.whileDone (show ¬ (s 11).val < (s 3).val by omega),
      by change 1 ≤ _; omega,hs,by omega⟩
termination_by R-(s 11).val
decreasing_by have := congrArg Fin.val hc; omega

/-- At normal return every incident partner was checked, including the last one. -/
theorem partnerLoop_sound (ctx : PartnerRegs R u Inv)
    (check : PartnerCheck pub macros m R u cost c Inv ok)
    {s : Bank w} (hs : Inv s) (start : (s 11).val = 0) {es t mt}
    (run : Runs pub macros (partnerLoop c) s m es t mt) :
    mt = m ∧ Inv t ∧ (t 11).val = R ∧ ∀ i < R, i ≠ u → ok i := by
  let Acc (z : Bank w) (mz : Memory w) := mz = m ∧ Inv z ∧ (z 11).val ≤ R ∧
    ∀ i < (z 11).val, i ≠ u → ok i
  have step : ∀ {z mz es z' mz'}, Acc z mz → z 11 < z 3 →
      Runs pub macros (.seq (.ifEq 11 2 .nop c) (.binary .add 11 11 1)) z mz es z' mz' →
      Acc z' mz' := by
    rintro z mz bs z' mz' ⟨hm,hi,hmax,hprev⟩ hlt body
    subst mz
    have hv := ctx.values z hi
    have hj : (z 11).val < R := hv.2.2 ▸ hlt
    obtain ⟨v,mv,a,b,_,r₁,r₂⟩ := Runs.seq_iff.mp body
    obtain ⟨fs,_,branch⟩ := r₁.splitEq
    have done : mv = m ∧ Inv v ∧ v 11 = z 11 ∧ ((z 11).val ≠ u → ok (z 11).val) := by
      by_cases he : z 11 = z 2
      · rw [ite_eq_left he] at branch
        have hn : Runs pub macros .nop z m [tick w] z m := Runs.localStep m rfl rfl
        obtain ⟨_,hv₁,hm₁⟩ := branch.unique_of_deterministic rfl hn
        subst v
        subst mv
        exact ⟨rfl,hi,rfl,fun h => (h ((congrArg Fin.val he).trans hv.2.1)).elim⟩
      · rw [ite_eq_right he] at branch
        have hu : (z 11).val ≠ u := fun h => he (Fin.ext (h.trans hv.2.1.symm))
        obtain ⟨hm,ht,hc,hok⟩ := check.sound _ hj hu z hi rfl branch
        exact ⟨hm,ht,hc,fun _ => hok⟩
    obtain ⟨hmv,ht,hc,hok⟩ := done
    subst mv
    obtain ⟨v',inc,hv',hnext⟩ := increment_partner (pub := pub) (macros := macros) (m := m)
      ctx ht (hc ▸ hj)
    obtain ⟨_,hz',hmz'⟩ := r₂.unique_of_deterministic rfl inc
    subst z'
    subst mz'
    rw [hc] at hnext
    refine ⟨rfl,hv',by omega,?_⟩
    intro i hil hu
    by_cases he : i = (z 11).val
    · subst i; exact hok hu
    · exact hprev i (by omega) hu
  obtain ⟨⟨hm,hv,hmax,all⟩,exit⟩ := run.while_invariant 11 3 _ Acc step rfl
    ⟨rfl,hs,by omega,by simp [start]⟩
  have hr := (ctx.values t hv).2.2
  have hn : (t 11).val = R := by change ¬ (t 11).val < (t 3).val at exit; omega
  exact ⟨hm,hv,hn,hn ▸ all⟩

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISABroadcastCompareBit
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

private theorem headerStable_of_low {f : BroadcastFrame} {s t : Bank w}
    (hs : f.Stable (readings s)) (low : ∀ i : Reg, i.val ≤ 9 ∨ i = 14 → t i = s i) :
    f.Stable (readings t) := by
  have h (i : Reg) (hi : i.val ≤ 9 ∨ i = 14) : readings t i = readings s i :=
    congrArg Fin.val (low i hi)
  simp only [BroadcastFrame.Stable, h 0 (by decide), h 1 (by decide), h 2 (by decide),
    h 3 (by decide), h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide),
    h 8 (by decide), h 9 (by decide), h 14 (by decide)]
  exact hs

private theorem eq_from_return {x y : Reg} {s m es t mt}
    (r : Runs pub macros (requireEq x y) s m es t mt) : s x = s y := by
  obtain ⟨_,_,h⟩ := r.splitEq
  by_contra hn
  rw [ite_eq_right hn] at h
  cases h with | atom ha _ _ => cases ha

/-- One returning comparison checks the actual physical word against the word at the
copied-header address. Conversely, equal words cause a return within the slot bound. -/
theorem compareHeaderBit_paths {m : Memory w} (f : BroadcastFrame)
    (image : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    {s : Bank w} (stable : f.Stable (readings s)) (partner : (s 11).val < f.teams)
    (other : (s 11).val ≠ f.team) (more : (s 10).val < f.header) :
    ∃ t, f.Stable (readings t) ∧ t 11 = s 11 ∧ (t 10).val = (s 10).val+1 ∧
      ((m (f.addr (s 11).val (s 10).val) = m (f.dst + (s 10).val)) →
        ∃ es, Runs pub macros compareHeaderBit s m es t m ∧ traceCost es ≤ compareHeaderBit.slots) ∧
      ∀ {es u mu}, Runs pub macros compareHeaderBit s m es u mu → u = t ∧ mu = m ∧
        m (f.addr (s 11).val (s 10).val) = m (f.dst + (s 10).val) := by
  obtain ⟨gs,a,read,cost,low⟩ := readPhysical_run f pub macros s m 11 10 12 (by decide)
    image fit partner other (more.trans_le fit.cap)
  have a12 : a 12 = m (f.addr (s 11).val (s 10).val) := by simpa using low 12 (by decide)
  have keep (i : Reg) (hi : i.val < 30) (hd : i ≠ 12) : a i = s i := by simpa [hd] using low i hi
  let b := Function.update a (13 : Reg) (BinaryOp.add.eval (a 9) (a 10))
  have add : Runs pub macros (.binary .add 13 9 10) a m [tick w] b m := .localStep m rfl rfl
  have dest : (s 9).val = f.dst := stable.2.2.2.2.2.2.2.2.2.1
  have ptr : (b 13).val = f.dst + (s 10).val := by
    simp only [b, Function.update_self, BinaryOp.eval, Fin.val_add, keep 9 (by decide) (by decide),
      keep 10 (by decide) (by decide), dest]
    exact Nat.mod_eq_of_lt (by have := fit.out; omega)
  let c := Function.update b (15 : Reg) (m (b 13).val)
  have load : Runs pub macros (.load 15 13) b m
      [⟨.ordinary (some ((b 13).val, none)),[m (b 13).val],[],.plus⟩] c m :=
    Runs.load pub macros 15 13 b m
  have eqv : c 12 = c 15 ↔ m (f.addr (s 11).val (s 10).val) = m (f.dst + (s 10).val) := by
    rw [show c 12 = a 12 from by simp (config := {decide := true}) [c,b],
      show c 15 = m (b 13).val from Function.update_self .., a12, ptr]
  let t := Function.update c (10 : Reg) (BinaryOp.add.eval (c 10) (c 1))
  have inc : Runs pub macros (.binary .add 10 10 1) c m [tick w] t m := .localStep m rfl rfl
  have lowT (i : Reg) (hi : i.val < 30) (h10 : i ≠ 10) (h12 : i ≠ 12) (h13 : i ≠ 13) (h15 : i ≠ 15) :
      t i = s i := by simp [t,c,b,h10,h13,h15,keep i hi h12]
  have st : f.Stable (readings t) := by
    apply headerStable_of_low stable
    intro i hi
    have bound (x : Reg) (hx : 9 < x.val) (hx' : x ≠ 14) : i ≠ x := by
      rintro rfl
      rcases hi with h | h
      · omega
      · exact hx' h
    have small : i.val < 30 := by rcases hi with h | rfl <;> omega
    exact lowT i small (bound 10 (by decide) (by decide)) (bound 12 (by decide) (by decide))
      (bound 13 (by decide) (by decide)) (bound 15 (by decide) (by decide))
  have one : (s 1).val = 1 := stable.2.1
  have next : (t 10).val = (s 10).val + 1 := by
    simp (config := {decide := true}) only [t,c,b, Function.update_self,
      Function.update_of_ne (by decide : (10:Reg) ≠ 15), Function.update_of_ne (by decide : (10:Reg) ≠ 13),
      Function.update_of_ne (by decide : (1:Reg) ≠ 15), Function.update_of_ne (by decide : (1:Reg) ≠ 13),
      BinaryOp.eval, Fin.val_add, keep 10 (by decide) (by decide), keep 1 (by decide) (by decide), one]
    exact Nat.mod_eq_of_lt (by have := fit.out; omega)
  have forward (ok : m (f.addr (s 11).val (s 10).val) = m (f.dst + (s 10).val)) :
      ∃ es, Runs pub macros compareHeaderBit s m es t m ∧ traceCost es ≤ compareHeaderBit.slots := by
    have nop : Runs pub macros .nop c m [tick w] c m := .localStep m rfl rfl
    have ck : Runs pub macros (requireEq 12 15) c m [tick w,tick w] c m :=
      .ifEq (by simpa only [eqv.mpr ok, ite_true] using nop)
    refine ⟨_,read.seq (add.seq (load.seq (ck.seq inc))),?_⟩
    change traceCost (gs ++ _) ≤ (readPhysical 11 10 12).slots + _
    simp only [traceCost, VPVNP.RAMBuckets.cost_append]
    change traceCost gs + 5 ≤ (readPhysical 11 10 12).slots + 6
    omega
  refine ⟨t,st,lowT 11 (by decide) (by decide) (by decide) (by decide) (by decide),next,forward,?_⟩
  intro es u mu run
  obtain ⟨_,_,_,_,_,r₀,remaining⟩ := Runs.seq_iff.mp run
  obtain ⟨_,rfl,rfl⟩ := read.unique_of_deterministic (by decide) r₀
  obtain ⟨_,_,_,_,_,r₁,remaining⟩ := Runs.seq_iff.mp remaining
  obtain ⟨_,rfl,rfl⟩ := add.unique_of_deterministic rfl r₁
  obtain ⟨_,_,_,_,_,r₂,remaining⟩ := Runs.seq_iff.mp remaining
  obtain ⟨_,rfl,rfl⟩ := load.unique_of_deterministic rfl r₂
  obtain ⟨_,_,_,_,_,guard,_⟩ := Runs.seq_iff.mp remaining
  have ok := eqv.mp (eq_from_return guard)
  obtain ⟨_,normal,_⟩ := forward ok
  obtain ⟨_,hu,hm⟩ := run.unique_of_deterministic (by decide) normal
  exact ⟨hu,hm,ok⟩

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISAPaddingScan
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

private theorem afterFirst {a b : Code} {s m fs t mt} (first : Runs pub macros a s m fs t mt)
    (hd : a.deterministic = true) {es u mu} (all : Runs pub macros (.seq a b) s m es u mu) :
    ∃ gs, Runs pub macros b t mt gs u mu := by
  cases all with
  | atom h _ _ => cases h
  | seq left right =>
    obtain ⟨_,rfl,rfl⟩ := first.unique_of_deterministic hd left
    exact ⟨_,right⟩

private theorem zeroStep (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (m : Memory w)
    (s : Bank w) (start limit : ℕ) (h₀ : (s 0).val = 0) (h₁ : (s 1).val = 1)
    (lo : start ≤ (s 10).val) (hi : (s 10).val < limit) (fit : limit < 2 ^ w)
    (room : ZeroScanRoom w (readings pub) (readings m) (s 11).val start limit) :
    let addr := zeroScanAddr (readings pub) (readings m) (s 11).val (s 10).val
    ∃ t, (t 10).val = (s 10).val + 1 ∧ protectedRegs s t ∧
      ((m addr).val = 0 → ∃ es, Runs pub macros zeroScanBody s m es t m ∧
        traceCost es ≤ zeroScanBody.slots) ∧
      ∀ es u mu, Runs pub macros zeroScanBody s m es u mu →
        u = t ∧ mu = m ∧ (m addr).val = 0 := by
  dsimp only
  let a := Function.update s (30 : Reg) (s 11)
  let b := Function.update a (31 : Reg) (a 10)
  have ca : Runs pub macros (.copy 30 11) s m [tick w] a m := .localStep m rfl rfl
  have cb : Runs pub macros (.copy 31 10) a m [tick w] b m := .localStep m rfl rfl
  have left : (b 30).val = (s 11).val := by simp (config := { decide := true }) [a,b]
  have right : (b 31).val = (s 10).val := by simp (config := { decide := true }) [a,b]
  have safe : physicalAddress.safeReadOnly w (readings pub) (readings m) (readings b) := by
    refine physicalAddress_safe _ _ _ room.frame room.teamsPos room.linkPos ?_ room.stride ?_
    · simpa only [readings, left] using room.distinct
    · simpa only [readings, left, right, zeroScanAddr] using room.address _ lo hi
  obtain ⟨es,u,ru,cu,au,pu,_⟩ := physicalAddress_run pub macros m b safe
  rw [left,right] at au
  change (u 48).val = zeroScanAddr (readings pub) (readings m) (s 11).val (s 10).val at au
  have low (i : Reg) (h : i.val < 30) : u i = s i := by
    rw [pu _ h]
    have h₃₀ : i ≠ 30 := by rintro rfl; exact (by decide : ¬ (30 : Reg).val < 30) h
    have h₃₁ : i ≠ 31 := by rintro rfl; exact (by decide : ¬ (31 : Reg).val < 30) h
    simp [b,a,h₃₀,h₃₁]
  let l := Function.update u (12 : Reg) (m (u 48).val)
  have rl := Runs.load pub macros 12 48 u m
  have lowL (i : Reg) (h : i.val < 30) (h' : i ≠ 12) : l i = s i := by
    simpa only [l, Function.update_of_ne h'] using low i h
  have l₀ := lowL 0 (by decide) (by decide)
  have l₁ := lowL 1 (by decide) (by decide)
  have l₁₀ := lowL 10 (by decide) (by decide)
  let inc : Code := .binary .add 10 10 1
  have safeInc : inc.safeReadOnly w (readings pub) (readings m) (readings l) := by
    change (l 10).val + (l 1).val < 2 ^ w
    rw [l₁₀,l₁,h₁]
    omega
  obtain ⟨ts,t,rt,ct,ht⟩ := inc.runReadOnly pub macros m l safeInc
  have check : l 12 = l 0 ↔ (m (zeroScanAddr (readings pub) (readings m)
      (s 11).val (s 10).val)).val = 0 := by
    rw [l₀, ← Fin.val_inj, h₀, show l 12 = m (u 48).val by simp [l], au]
  have toc : (t 10).val = (s 10).val + 1 := by
    simpa [inc, Code.evalNat, readings, addressOp, l₁₀, l₁, h₁] using congrFun ht 10
  have kept : protectedRegs s t := by
    intro i hi h₁₀ h₁₂
    apply Fin.ext
    simpa only [inc, Code.evalNat, Function.update_of_ne h₁₀, readings, lowL i hi h₁₂]
      using congrFun ht i
  have execute (zero : (m (zeroScanAddr (readings pub) (readings m) (s 11).val (s 10).val)).val = 0) :
      ∃ gs, Runs pub macros zeroScanBody s m gs t m ∧ traceCost gs ≤ zeroScanBody.slots := by
    have nop : Runs pub macros .nop l m [tick w] l m := .localStep m rfl rfl
    have cmp : Runs pub macros (requireEq 12 0) l m [tick w,tick w] l m :=
      .ifEq (by simpa only [check.mpr zero, ite_true] using nop)
    refine ⟨_, ca.seq (cb.seq (ru.seq (rl.seq (cmp.seq rt)))), ?_⟩
    simp only [zeroScanBody, Code.block, Code.slots, requireEq] at *
    simp only [traceCost, VPVNP.RAMBuckets.cost_append, VPVNP.RAMBuckets.cost, tick,
      TeamTranscript.Action.extra] at *
    change traceCost es ≤ physicalAddress.slots at cu
    change traceCost ts ≤ 1 at ct
    change 1 + (1 + (traceCost es + (1 + (2 + traceCost ts)))) ≤ 1 + (1 + (physicalAddress.slots + (1 + ((1+1+1)+1))))
    omega
  refine ⟨t,toc,kept,execute,?_⟩
  intro fs z mz r
  obtain ⟨_,r₁⟩ := afterFirst ca rfl r
  obtain ⟨_,r₂⟩ := afterFirst cb rfl r₁
  obtain ⟨_,r₃⟩ := afterFirst ru (by decide) r₂
  obtain ⟨_,r₄⟩ := afterFirst rl rfl r₃
  have he : l 12 = l 0 := by
    cases r₄ with
    | atom ha _ _ => cases ha
    | seq first _ => exact requireEq_return first
  obtain ⟨gs,rg,_⟩ := execute (check.mp he)
  exact ⟨(r.unique_of_deterministic (by decide) rg).2.1,
    (r.unique_of_deterministic (by decide) rg).2.2, check.mp he⟩

private theorem scanPaths (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (m : Memory w) (s : Bank w) (h₀ : (s 0).val = 0) (h₁ : (s 1).val = 1)
    (bounds : (s 10).val ≤ (s 7).val)
    (room : ZeroScanRoom w (readings pub) (readings m) (s 11).val (s 10).val (s 7).val) :
    (zeroRange pub m s → ∃ es t, Runs pub macros zeroScan s m es t m ∧
      traceCost es ≤ ((s 7).val - (s 10).val) * (zeroScanBody.slots + 1) + 1 ∧ ZeroScanResult s t) ∧
    ∀ es t mt, Runs pub macros zeroScan s m es t mt →
      mt = m ∧ ZeroScanResult s t ∧ zeroRange pub m s := by
  by_cases guard : (s 10).val < (s 7).val
  · obtain ⟨u,cursor,keep,forward,backward⟩ :=
      zeroStep pub macros m s (s 10).val (s 7).val h₀ h₁ le_rfl guard (s 7).isLt room
    have boundReg := keep 7 (by decide) (by decide) (by decide)
    have partner := keep 11 (by decide) (by decide) (by decide)
    have nextBound : (u 10).val ≤ (u 7).val := by rw [cursor,boundReg]; exact guard
    have nextRoom : ZeroScanRoom w (readings pub) (readings m) (u 11).val (u 10).val (u 7).val := by
      rw [partner,boundReg]
      exact {room with address := fun j hj hk => room.address j (by omega) hk}
    have z := congrArg Fin.val (keep 0 (by decide) (by decide) (by decide))
    have o := congrArg Fin.val (keep 1 (by decide) (by decide) (by decide))
    obtain ⟨nextYes,nextSound⟩ := scanPaths pub macros m u (z.trans h₀) (o.trans h₁) nextBound nextRoom
    have post (t : Bank w) (res : ZeroScanResult u t) : ZeroScanResult s t :=
      ⟨res.1.trans (congrArg Fin.val boundReg),
        fun i hi h₁₀ h₁₂ => (res.2 i hi h₁₀ h₁₂).trans (keep i hi h₁₀ h₁₂)⟩
    constructor
    · intro allZero
      obtain ⟨es,re,ce⟩ := forward (allZero _ le_rfl guard)
      have tailZero : zeroRange pub m u := by
        intro j hj hk
        rw [partner]
        rw [boundReg] at hk
        exact allZero j (by omega) hk
      obtain ⟨fs,t,rf,cf,ht⟩ := nextYes tailZero
      refine ⟨_,t,Runs.whileStep guard re rf,?_,post t ht⟩
      change 1 + traceCost (es ++ fs) ≤ _
      rw [show traceCost (es ++ fs) = traceCost es + traceCost fs from VPVNP.RAMBuckets.cost_append ..]
      rw [boundReg,cursor] at cf
      have len : (s 7).val - (s 10).val = ((s 7).val - ((s 10).val + 1)) + 1 := by omega
      rw [len, Nat.add_mul, one_mul]
      omega
    · intro es t mt r
      cases r with
      | atom h _ _ => cases h
      | whileDone hg => exact (hg guard).elim
      | whileStep _ first tail =>
        obtain ⟨rfl,rfl,zero⟩ := backward _ _ _ first
        obtain ⟨mem,res,rem⟩ := nextSound _ _ _ tail
        refine ⟨mem,post _ res,?_⟩
        intro j hj hk
        rcases eq_or_lt_of_le hj with h | h
        · simpa only [← h] using zero
        · have hz := rem j (by omega) (boundReg.symm ▸ hk)
          simpa only [partner] using hz
  · have same : (s 10).val = (s 7).val := by omega
    have ret : Runs pub macros zeroScan s m [tick w] s m := Runs.whileDone guard
    have cost : traceCost [tick w] ≤ ((s 7).val - (s 10).val) * (zeroScanBody.slots + 1) + 1 := by
      rw [same,Nat.sub_self,zero_mul,zero_add]
      exact le_rfl
    have result : ZeroScanResult s s := ⟨same,fun _ _ _ _ => rfl⟩
    constructor
    · exact fun _ => ⟨_,s,ret,cost,result⟩
    · intro es t mt r
      obtain ⟨_,rfl,rfl⟩ := ret.unique_of_deterministic (by decide) r
      exact ⟨rfl,result,fun j hj hk => by omega⟩
termination_by (s 7).val - (s 10).val
decreasing_by rw [boundReg,cursor]; omega

/-- If every position in the unused interval is zero, the scan returns after
one guard tick and at most one body plus a guard tick per physical position. -/
theorem zeroScan_run (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (m : Memory w)
    (s : Bank w) (h₀ : (s 0).val = 0) (h₁ : (s 1).val = 1) (bounds : (s 10).val ≤ (s 7).val)
    (room : ZeroScanRoom w (readings pub) (readings m) (s 11).val (s 10).val (s 7).val)
    (zero : ∀ j, (s 10).val ≤ j → j < (s 7).val →
      (m (zeroScanAddr (readings pub) (readings m) (s 11).val j)).val = 0) :
    ∃ es t, Runs pub macros zeroScan s m es t m ∧
      traceCost es ≤ ((s 7).val - (s 10).val) * (zeroScanBody.slots + 1) + 1 ∧ ZeroScanResult s t :=
  (scanPaths pub macros m s h₀ h₁ bounds room).1 zero

/-- Every normal return of the actual signed assembly certifies zero at all
positions in the scanned interval and returns with the original memory. -/
theorem zeroScan_sound (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (m : Memory w)
    (s : Bank w) (h₀ : (s 0).val = 0) (h₁ : (s 1).val = 1) (bounds : (s 10).val ≤ (s 7).val)
    (room : ZeroScanRoom w (readings pub) (readings m) (s 11).val (s 10).val (s 7).val)
    {es t mt} (run : Runs pub macros zeroScan s m es t mt) :
    mt = m ∧ ZeroScanResult s t ∧ ∀ j, (s 10).val ≤ j → j < (s 7).val →
      (m (zeroScanAddr (readings pub) (readings m) (s 11).val j)).val = 0 :=
  (scanPaths pub macros m s h₀ h₁ bounds room).2 es t mt run

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISAPaddingCommon
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- Preserving the header and table-base registers preserves the invariant. -/
theorem partnerInv_of_preserves {w : ℕ} {f : BroadcastFrame} {base : ℕ} {s t : Bank w}
    (h : partnerInv f base s) (pres : ∀ i : Reg, i.val ≤ 9 ∨ i = 14 ∨ i = 19 →
      (t i).val = (s i).val) : partnerInv f base t := by
  rcases h with ⟨⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h14⟩,h19⟩
  exact ⟨⟨(pres 0 (by decide)).trans h0, (pres 1 (by decide)).trans h1,
    (pres 2 (by decide)).trans h2,(pres 3 (by decide)).trans h3,
    (pres 4 (by decide)).trans h4,(pres 5 (by decide)).trans h5,
    (pres 6 (by decide)).trans h6,(pres 7 (by decide)).trans h7,
    (pres 8 (by decide)).trans h8,(pres 9 (by decide)).trans h9,
    (pres 14 (by decide)).trans h14⟩,(pres 19 (by decide)).trans h19⟩

/-- Changing the partner register preserves the loaded header and table data. -/
theorem partnerRegs {w : ℕ} (f : BroadcastFrame) (base : ℕ) :
    PartnerRegs f.teams f.team (partnerInv (w := w) f base) where
  values s h := ⟨h.1.2.1,h.1.2.2.1,h.1.2.2.2.1⟩
  counter s h v := partnerInv_of_preserves h fun i hi => by
    have hn : i ≠ 11 := by rintro rfl; rcases hi with hi | hi | hi <;> exact absurd hi (by decide)
    rw [Function.update_of_ne hn]

/-- A scan uses the same input addresses as the initialized broadcast frame. -/
theorem scanAddr_eq {f : BroadcastFrame} {pub : Arg → ℕ} {mem : ℕ → ℕ}
    (image : f.At pub mem) (i j : ℕ) : zeroScanAddr pub mem i j = f.addr i j := by
  rcases image with ⟨h0,h1,_,h3,h4,_,_⟩
  simp only [zeroScanAddr,BroadcastFrame.addr,h0,h1,h3,h4]

/-- The fitted allocation bounds all scratch operands and physical input addresses
throughout one suffix scan, for every incident partner. -/
theorem scanRoom {w : ℕ} {f : BroadcastFrame} {pub : Arg → ℕ} {mem : ℕ → ℕ}
    (image : f.At pub mem) (fit : f.Fits w (pub 0)) {i : ℕ}
    (hi : i < f.teams) (hne : i ≠ f.team) (start : ℕ) :
    ZeroScanRoom w pub mem i start f.capacity := by
  have img := image
  rcases img with ⟨h0,h1,_,h3,h4,_,_⟩
  have hpow : pub 0+4 < 2^w := by have := fit.frame; have := fit.out; omega
  have hstride : f.stride ≤ f.processors*f.stride := Nat.le_mul_of_pos_left _ fit.procs
  constructor
  · exact hpow
  · rw [h1]; have := fit.three; omega
  · rw [h4]; exact fit.width
  · rw [h0]; exact hne
  · rw [h3,h1,h4]
    change f.stride < _
    have := fit.input
    omega
  · intro j _ hj
    rw [scanAddr_eq image]
    exact (f.addr_lt_input fit hi hne hj).trans_le (fit.input.trans (by omega))

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISACallInversion
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellDispatch

open VPVNP.BurstRAM

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- For a true guard a returned loop trace splits into one body and its tail. -/
theorem while_next {x y : Reg} {body : Code} {s m es t mt}
    (run : Runs pub macros (.whileLt x y body) s m es t mt) (guard : s x < s y) :
    ∃ gs u mu hs, es = tick w :: (gs ++ hs) ∧ Runs pub macros body s m gs u mu ∧
      Runs pub macros (.whileLt x y body) u mu hs t mt := by
  cases run with
  | atom ha _ _ => cases ha
  | whileDone => contradiction
  | whileStep _ first tail => exact ⟨_,_,_,_,rfl,first,tail⟩

/-- A false guard ends the loop immediately with a single unsigned tick. -/
theorem while_last {x y : Reg} {body : Code} {s m es t mt}
    (run : Runs pub macros (.whileLt x y body) s m es t mt) (guard : ¬ s x < s y) :
    es = [tick w] ∧ t = s ∧ mt = m := by
  cases run with
  | atom ha _ _ => cases ha
  | whileDone => exact ⟨rfl,rfl,rfl⟩
  | whileStep => contradiction

end RoutingISA.CellDispatch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISACheckLoop
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM Finset

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8} {c a b : Code}
  {s : Bank w} {m : Memory w} {cost ca cb : ℕ} {ok oa ob : Prop} {P Q : NatState → Prop}

/-- A bounded deterministic return can be used as an unconditional stage. -/
theorem BoundedRun.asTest (run : BoundedRun pub macros c s m cost P) (hd : c.deterministic = true) :
    TestRun pub macros c s m cost True P := by
  refine ⟨fun _ => run, ?_⟩
  obtain ⟨gs,u,mu,actual,_,hp⟩ := run
  intro es t mt other
  obtain ⟨_,rfl,rfl⟩ := other.unique_of_deterministic hd actual
  exact ⟨trivial,hp⟩

/-- Join two consecutive tests and add their physical costs. -/
theorem TestRun.seq (first : TestRun pub macros a s m ca oa P)
    (second : ∀ t mt, P (.ofWords t mt) → TestRun pub macros b t mt cb ob Q) :
    TestRun pub macros (.seq a b) s m (ca+cb) (oa ∧ ob) Q := by
  refine ⟨fun ho => (first.complete ho.1).seq (fun t mt h => (second t mt h).complete ho.2),?_⟩
  intro es t mt run
  cases run with
  | atom ha _ _ => cases ha
  | seq r r' =>
    obtain ⟨left,h⟩ := first.sound r
    obtain ⟨right,h'⟩ := (second _ _ h).sound r'
    exact ⟨⟨left,right⟩,h'⟩

/-- Relax the budget, identify the success predicate, and weaken the final state. -/
theorem TestRun.mono {cost' : ℕ} {ok' : Prop} (h : TestRun pub macros c s m cost ok P)
    (fit : cost ≤ cost') (test : ok ↔ ok') (weaken : ∀ z, P z → Q z) :
    TestRun pub macros c s m cost' ok' Q :=
  ⟨fun good => (h.complete (test.mpr good)).mono fit weaken, fun r =>
    ⟨test.mp (h.sound r).1, weaken _ (h.sound r).2⟩⟩

/-- A counted loop with rejecting body tests validates every index in its
half-open interval. Its allowance sums the individual index costs. -/
theorem test_counted_loop (x y : Reg) (body : Code) (N : ℕ) (cost : ℕ → ℕ)
    (good : ℕ → Prop) (I : ℕ → NatState → Prop)
    (regs : ∀ i z, I i z → z.reg x = i ∧ z.reg y = N)
    (step : ∀ i < N, ∀ t mt, I i (.ofWords t mt) →
      TestRun pub macros body t mt (cost i) (good i) (I (i+1)))
    (i : ℕ) (hi : i ≤ N) (s : Bank w) (m : Memory w) (hs : I i (.ofWords s m)) :
    TestRun pub macros (.whileLt x y body) s m ((∑ j ∈ Ico i N, (cost j + 1)) + 1)
      (∀ j, i ≤ j → j < N → good j) (I N) := by
  obtain ⟨hx,hy⟩ := regs _ _ hs
  change (s x).val = i at hx
  change (s y).val = N at hy
  by_cases h : i = N
  · rw [h] at hs hx ⊢
    have hg : ¬ s x < s y := show ¬ (s x).val < (s y).val by omega
    refine ⟨fun _ => ⟨_,s,m,Runs.whileDone hg,by simp [traceCost,tick,VPVNP.RAMBuckets.cost,
      TeamTranscript.Action.extra],hs⟩,?_⟩
    intro es t mt run
    obtain ⟨_,rfl,rfl⟩ := CellDispatch.while_last run hg
    exact ⟨fun j lo high => (not_lt.mpr lo high).elim,hs⟩
  · have lt : i < N := by omega
    have hg : s x < s y := show (s x).val < (s y).val by omega
    have first := step i lt s m hs
    have next t mt (hn : I (i+1) (.ofWords t mt)) := test_counted_loop x y body N cost good I
      regs step (i+1) lt t mt hn
    constructor
    · intro checks
      obtain ⟨es,t,mt,run,cap,hn⟩ := first.complete (checks i le_rfl lt)
      obtain ⟨fs,z,mz,tail,cap',post⟩ := (next t mt hn).complete (fun j lo hi => checks j (by omega) hi)
      refine ⟨_,z,mz,Runs.whileStep hg run tail,?_,post⟩
      change 1 + traceCost (es ++ fs) ≤ _
      rw [show traceCost (es ++ fs) = traceCost es + traceCost fs from VPVNP.RAMBuckets.cost_append ..,
        Finset.sum_eq_sum_Ico_succ_bot lt]
      omega
    · intro es t mt run
      obtain ⟨gs,z,mz,fs,_,r,r'⟩ := CellDispatch.while_next run hg
      obtain ⟨pass,hn⟩ := first.sound r
      obtain ⟨rest,post⟩ := (next z mz hn).sound r'
      exact ⟨fun j lo hi => (Nat.eq_or_lt_of_le lo).elim (fun he => he ▸ pass) (fun h' => rest j h' hi),post⟩
termination_by N-i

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

-- OAI.Computability.BorderVNP.TransmissionPinsLayout
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Pins

open VPVNP.BurstRAM

/-- Preservation of the twelve persistent registers preserves the invariant. -/
theorem Ready.congr {w : ℕ} {L : Layout} {x : ℕ} {s t : Bank w} (h : Ready L x s)
    (agree : ∀ i : Reg, i.val < 12 → readings t i = readings s i) : Ready L x t :=
  ⟨(agree 0 (by decide)).trans h.team, (agree 1 (by decide)).trans h.one,
   (agree 2 (by decide)).trans h.zero, (agree 3 (by decide)).trans h.literal,
   (agree 4 (by decide)).trans h.stride, (agree 5 (by decide)).trans h.offset,
   (agree 6 (by decide)).trans h.cursor, (agree 7 (by decide)).trans h.count,
   (agree 8 (by decide)).trans h.width, (agree 9 (by decide)).trans h.ibase,
   (agree 10 (by decide)).trans h.hbase, (agree 11 (by decide)).trans h.starbase⟩

end RoutingISA.Pins

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionPinsRead
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Pins

open VPVNP.BurstRAM

private theorem readFrameSafe {w : ℕ} (d : Reg) (f : Word 8) (pub : Arg → ℕ) (mem : ℕ → ℕ)
    (s : Reg → ℕ) :
    (readFrame d 62 63 f).safeReadOnly w pub mem s ↔ pub 0 + f.val < 2^w := by
  simp (config := { decide := true }) [readFrame, Code.block, Code.safeReadOnly, Code.evalNat,
    addressOpFits]
  omega

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
/-- Pin setup loads the frame and computes every persistent register without wrapping. -/
theorem pinSetup_run {w : ℕ} (L : Layout) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (m : Memory w) (s : Bank w) (h : Frame L (readings pub) (readings m))
    (hframe : readings pub 0 + 24 < 2^w) (ht : 0 < L.teams) (hs : L.stride < 2^w)
    (hc : L.count < 2^w) :
    ∃ es t, Runs pub macros pinSetup s m es t m ∧ traceCost es ≤ pinSetup.slots ∧ Ready L 0 t := by
  have hw : w ≠ 0 := by
    rintro rfl
    simp at hframe
  have safe : pinSetup.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := { decide := true }) [pinSetup, Code.block, Code.safeReadOnly, readFrameSafe,
      readFrameFixed, Code.evalNat, addressOp, addressOpFits, h.teams, h.link, h.literal,
      h.processors]
    unfold Layout.stride Layout.offset at hs
    unfold Layout.count at hc
    omega
  obtain ⟨es, t, run, cost, agree⟩ := pinSetup.runReadOnly pub macros m s safe
  refine ⟨es, t, run, cost, ?_⟩
  constructor <;>
    simp (config := { decide := true }) [agree, pinSetup, Code.block, readFrameFixed, Code.evalNat,
      addressOp, h.team, h.teams, h.processors, h.literal, h.link, h.width, h.ibase, h.hbase,
      h.starbase, Layout.offset, Layout.stride, Layout.count]

/-- The processor stride and pin-field offset give the physical address used by the reader. -/
theorem livePinAddress_layout (L : Layout) (x : ℕ) :
    livePinAddress L.teams L.literal L.link x =
      x / L.literal * L.stride + L.offset + x % L.literal := by
  unfold livePinAddress Layout.stride Layout.offset
  rw [show 2 * L.literal + (L.teams-1)*L.link =
    L.literal + (L.teams-1)*L.link + L.literal by omega]

/-- Every valid flat cursor addresses a word inside the physical processor region. -/
theorem livePinAddress_lt (L : Layout) {x : ℕ} (hx : x < L.count) :
    livePinAddress L.teams L.literal L.link x < L.processors * L.stride := by
  change x < L.processors * L.literal at hx
  have hl : 0 < L.literal := Nat.pos_of_ne_zero (by
    intro h
    simp [h] at hx)
  have hq : x / L.literal < L.processors := (Nat.div_lt_iff_lt_mul hl).2 hx
  rw [livePinAddress_layout]
  calc
    _ < x / L.literal * L.stride + L.stride := by
      have hr := Nat.mod_lt x hl
      unfold Layout.stride
      omega
    _ = (x / L.literal + 1) * L.stride := by rw [Nat.add_mul, one_mul]
    _ ≤ L.processors * L.stride := Nat.mul_le_mul_right _ hq

/-- Reading a secondary pin returns the word at its physical address and preserves the cursor. -/
theorem fetchLivePin_run {w : ℕ} (L : Layout) (x : ℕ) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (m : Memory w) (s : Bank w) (h : Ready L x s)
    (hl : 0 < L.literal) (ha : livePinAddress L.teams L.literal L.link x < 2^w) :
    ∃ es t, Runs pub macros fetchLivePin s m es t m ∧ traceCost es ≤ fetchLivePin.slots ∧
      Ready L x t ∧ readings t 14 = readings m (livePinAddress L.teams L.literal L.link x) := by
  rw [livePinAddress_layout] at ha ⊢
  have safe : fetchLivePin.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := { decide := true }) [fetchLivePin, Code.block, Code.safeReadOnly, Code.evalNat,
      addressOp, addressOpFits, h.cursor, h.literal, h.stride, h.offset, hl]
    omega
  obtain ⟨es, t, run, cost, agree⟩ := fetchLivePin.runReadOnly pub macros m s safe
  refine ⟨es, t, run, cost, h.congr (fun i hi ↦ ?_), ?_⟩
  · rw [agree]
    exact fetchLivePin.evalNat_protected _ _ _ (by decide : fetchLivePin.protects 12 = true) i hi
  · simp (config := { decide := true }) [agree, fetchLivePin, Code.block, Code.evalNat, addressOp,
      h.cursor, h.literal, h.stride, h.offset]

end RoutingISA.Pins

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionPinsEffects
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Pins

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open DiagonalResidueRAM (effect effect_runs)

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- Deterministic native fragments have empty choice strings. -/
theorem noChoices {c s m es t mt} (r : Runs pub macros c s m es t mt)
    (h : c.deterministic = true) : es.flatMap TeamRAM.Event.choices = [] := by
  induction r with
  | atom _ _ hs => simp [OAI.Computability.BorderVNP.RoutingISA.deterministic_atom_bits h hs]
  | seq _ _ a b =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    simp [a ha, b hb]
  | ifEq _ ih | ifLt _ ih =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    simp [tick, ih (by split <;> assumption)]
  | choose => contradiction
  | whileDone => rfl
  | whileStep _ _ _ a b => simp [tick, a h, b h]

end RoutingISA.Pins

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionStraight
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- The fixed opcode slot count bounds the charged ticks of every successful loop-free,
burst-free path. -/
theorem Runs.cost_le_slots {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {s t m mt es c} (run : Runs pub macros c s m es t mt) (hc : c.unitCostPath = true) :
    traceCost es ≤ c.slots := by
  induction run with
  | @atom c s m a t z bits atomic ha hb =>
    cases c <;> simp only [Code.isAtom,Code.unitCostPath] at atomic hc <;> try contradiction
    case binary op d x y =>
      simp only [Code.atom] at ha
      split at ha <;> simp [TeamRAM.Instr.action] at ha
      subst a; rfl
    all_goals simp [Code.atom, TeamRAM.Instr.action] at ha
    all_goals subst a; rfl
  | seq _ _ ih ih' =>
    obtain ⟨h,j⟩ := Bool.and_eq_true_iff.mp hc
    rw [Transmission.cost_append,Code.slots]
    exact Nat.add_le_add (ih h) (ih' j)
  | ifEq hr ih | ifLt hr ih | choose _ hr ih =>
    obtain ⟨h,j⟩ := Bool.and_eq_true_iff.mp hc
    have e := ih (by split <;> assumption)
    change 1 + _ ≤ 1 + _ + _
    unfold traceCost at e
    split at e <;> omega
  | whileDone | whileStep => contradiction

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionPinsInput
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Pins

open VPVNP BurstRAM

namespace ProcessorFields

variable {L : Layout} (r : ProcessorFields L)

/-- The exterior fields occupy a consecutive array of link-width blocks. -/
theorem exterior_length (i : Fin L.processors) : (r.exterior i).flatten.length = (L.teams-1) * L.link := by
  have lengths : (r.exterior i).map List.length = (r.exterior i).map (fun _ => L.link) :=
    List.map_congr_left (r.link_length i)
  simp [List.length_flatten, lengths, r.exterior_count]

/-- Every physical processor segment occupies exactly one stride. -/
theorem row_length (i : Fin L.processors) : (r.row i).length = L.stride := by
  simp [row, TeamTapeInput.inputData, r.literal_length, r.exterior_length, r.pins_length,
    Layout.stride, Layout.offset, Nat.add_assoc]

/-- The initialized memory occupies the full declared processor interval. -/
theorem header_length : r.header.length = L.processors * L.stride := by
  simp [header, List.length_flatten, List.map_ofFn, Function.comp_def, r.row_length]

/-- Read a rectangular array of processor rows at its row-major address. -/
theorem getElem?_rows {α : Type*} {N W : ℕ} (f : Fin N → List α)
    (hw : ∀ i, (f i).length = W) (i : Fin N) (j : ℕ) (hj : j < W) :
    (List.ofFn f).flatten[i.val * W + j]? = (f i)[j]? := by
  apply (RAMSort.getElem?_flatten_rect (rows := List.ofFn f) (W := W) ?_
    (by simp : i.val < (List.ofFn f).length) hj).trans
  · simp only [List.getElem_ofFn, Fin.eta]
  · intro a ha
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ha
    exact hw k

/-- Reading an actual live pin address gives the corresponding entry in the
concatenated secondary fields, for every flat index. -/
theorem header_pin (x : ℕ) (hx : x < L.count) :
    r.header[livePinAddress L.teams L.literal L.link x]? = r.pinBits[x]? := by
  change x < L.processors * L.literal at hx
  have hl : 0 < L.literal := Nat.pos_of_ne_zero (by intro h; simp [h] at hx)
  let i : Fin L.processors := ⟨x / L.literal, (Nat.div_lt_iff_lt_mul hl).2 hx⟩
  have hj := Nat.mod_lt x hl
  have hj' : L.offset + x % L.literal < L.stride := by unfold Layout.stride; omega
  have lookup := getElem?_rows r.row r.row_length i (L.offset+x%L.literal) hj'
  have pinsLookup := getElem?_rows r.pins r.pins_length i (x%L.literal) hj
  have hflat : i.val * L.literal + x%L.literal = x := Nat.div_add_mod' x L.literal
  rw [hflat] at pinsLookup
  rw [header, livePinAddress_layout, Nat.add_assoc, lookup, pinBits, pinsLookup]
  unfold row TeamTapeInput.inputData
  have hlen : (r.literal i ++ (r.exterior i).flatten).length = L.offset := by
    simp [Layout.offset, r.literal_length, r.exterior_length]
  rw [List.getElem?_append_right (by omega), hlen, Nat.add_sub_cancel_left]

/-- A literal lookup reads the original program-prefix or free literal bit at its offset. -/
theorem header_literal (i : Fin L.processors) (j : Fin L.literal) :
    r.header[i.val*L.stride+j.val]? = (r.literal i)[j.val]? := by
  have hj : j.val < L.stride := by unfold Layout.stride; omega
  rw [header, getElem?_rows r.row r.row_length i j hj]
  unfold row TeamTapeInput.inputData
  have lit : j.val < (r.literal i).length := by rw [r.literal_length]; exact j.isLt
  rw [List.append_assoc, List.getElem?_append_left lit]

/-- The time-zero memory reconstructed from the actual read/write records has the input segment. -/
theorem containsInput_initial (w : ℕ) :
    r.ContainsInput (RAMMemory.initialMemory r.header.length (TeamTapeInputEmit.headerWord w r.header)) :=
  fun _ h ↦ ite_eq_left h

/-- Booting a frame above the input segment preserves every actual processor bit. -/
theorem ContainsInput.boot {w : ℕ} {r : ProcessorFields L} {m : Memory w} (h : r.ContainsInput m)
    (pub : Arg → Word w) (count : ℕ) (above : r.header.length ≤ (pub 0).val) :
    r.ContainsInput (bootMemory pub m count) := by
  intro a ha
  have lt : a < (pub 0).val := ha.trans_le above
  simpa [bootMemory, Nat.not_le.mpr lt] using h a ha

/-- Every preserved live-word probe decodes the secondary pin at the same flat index. -/
theorem ContainsInput.pin {w : ℕ} {r : ProcessorFields L} {m : Memory w} (h : r.ContainsInput m)
    (x : ℕ) (hx : x < L.count) :
    m (livePinAddress L.teams L.literal L.link x) = TeamTapeInputEmit.headerWord w r.pinBits x := by
  rw [h _ (r.header_length ▸ livePinAddress_lt L hx)]
  simp only [TeamTapeInputEmit.headerWord, r.header_pin x hx]

/-- A preserved literal probe returns the original bit of that processor's literal. -/
theorem ContainsInput.literal {w : ℕ} {r : ProcessorFields L} {m : Memory w}
    (h : r.ContainsInput m) (i : Fin L.processors) (j : Fin L.literal) :
    m (i.val*L.stride+j.val) = TeamTapeInputEmit.headerWord w (r.literal i) j.val := by
  have hj : j.val < L.stride := by unfold Layout.stride; omega
  have ha : i.val * L.stride + j.val < r.header.length := by
    rw [r.header_length]
    exact (Nat.add_lt_add_left hj _).trans_le ((Nat.succ_mul _ _).symm ▸
      Nat.mul_le_mul_right L.stride i.isLt)
  rw [h _ ha]
  simp only [TeamTapeInputEmit.headerWord, r.header_literal]

end ProcessorFields

end RoutingISA.Pins

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionExteriorInput
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Pins

open VPVNP BurstRAM

namespace ProcessorFields

variable {L : Layout} (r : ProcessorFields L)

/-- The physical link address selects the intended processor, exterior string
and bit inside that string in the flattened initialization stream. -/
theorem header_exterior (partner pos : ℕ) (ht : L.team < L.teams) (hp : partner < L.teams)
    (hd : partner ≠ L.team) (hpos : pos < L.processors * L.link) :
    r.header[physicalBitAddress L.team L.teams L.literal L.link partner pos]? =
      (r.exteriorBlock (L.exteriorProcessor pos hpos) partner)[pos % L.link]? := by
  let i := L.exteriorProcessor pos hpos
  let k := if partner < L.team then partner else partner - 1
  have hk : k < L.teams - 1 := by dsimp [k]; split <;> omega
  have hk' : k < (r.exterior i).length := r.exterior_count i ▸ hk
  have hj : pos % L.link < L.link := Nat.mod_lt _ (by
    by_contra! h
    simp [show L.link = 0 by omega] at hpos)
  let off := k * L.link + pos % L.link
  have hoff : off < (L.teams - 1) * L.link := by
    have h := Nat.mul_le_mul_right L.link (Nat.succ_le_of_lt hk)
    rw [Nat.succ_mul] at h
    dsimp [off]
    omega
  have hrow : L.literal + off < L.stride := by unfold Layout.stride Layout.offset; omega
  have addr : physicalBitAddress L.team L.teams L.literal L.link partner pos =
      i.val * L.stride + (L.literal + off) := by
    simp only [physicalBitAddress, i, Layout.exteriorProcessor, Layout.stride, Layout.offset, off, k]
    ring
  rw [addr, header, getElem?_rows r.row r.row_length i _ hrow, row, TeamTapeInput.inputData]
  have hpre : L.literal + off < (r.literal i ++ (r.exterior i).flatten).length := by
    rw [List.length_append, r.literal_length, r.exterior_length]
    omega
  rw [List.getElem?_append_left hpre,
    List.getElem?_append_right (by rw [r.literal_length]; omega), r.literal_length,
    Nat.add_sub_cancel_left]
  change (r.exterior i).flatten[k * L.link + pos % L.link]? =
    ((r.exterior i)[k]?.getD [])[pos % L.link]?
  rw [RAMSort.getElem?_flatten_rect (r.link_length i) hk' hj, List.getElem?_eq_getElem hk']
  rfl

/-- Every valid exterior address falls inside the complete processor header. -/
theorem exterior_address_lt_header (partner pos : ℕ) (ht : L.team < L.teams)
    (hp : partner < L.teams) (hd : partner ≠ L.team) (hpos : pos < L.processors * L.link) :
    physicalBitAddress L.team L.teams L.literal L.link partner pos < r.header.length := by
  have hl : 0 < L.link := Nat.pos_of_ne_zero (by intro h; simp [h] at hpos)
  obtain ⟨hq, _, hu⟩ := physicalBitAddress_bounds (literal := L.literal) ht hp hd hl hpos
  have hs : 2 * L.literal + (L.teams - 1) * L.link = L.stride := by
    unfold Layout.stride Layout.offset
    omega
  have hh := Nat.mul_le_mul_right L.stride (Nat.succ_le_of_lt hq)
  rw [Nat.succ_mul] at hh
  rw [hs] at hu
  rw [r.header_length]
  have : L.literal + (L.teams - 1) * L.link ≤ L.stride := by
    unfold Layout.stride Layout.offset
    omega
  omega

/-- Any memory preserving the initialized processor input reads this exterior word,
including after boot or scratch stores above the header. -/
theorem ContainsInput.exterior {w : ℕ} {r : ProcessorFields L} {m : Memory w}
    (h : r.ContainsInput m) (partner pos : ℕ) (ht : L.team < L.teams)
    (hp : partner < L.teams) (hd : partner ≠ L.team) (hpos : pos < L.processors * L.link) :
    m (physicalBitAddress L.team L.teams L.literal L.link partner pos) =
      TeamTapeInputEmit.headerWord w (r.exteriorBlock (L.exteriorProcessor pos hpos) partner)
        (pos % L.link) := by
  rw [h _ (r.exterior_address_lt_header partner pos ht hp hd hpos)]
  simp only [TeamTapeInputEmit.headerWord, r.header_exterior partner pos ht hp hd hpos]

end ProcessorFields

end RoutingISA.Pins

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionExteriorSlots
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.Layout

open VPVNP BurstRAM

variable {R r link d : ℕ} {Edge : Type}

/-- The public skipped-rank formula is the inverse of the input layout's team omission. -/
theorem succAbove_partnerRank (u v : Fin (R + 1)) (hd : u ≠ v) :
    u.succAbove (partnerRank u v hd) = v := by
  have hn : u.val ≠ v.val := fun h => hd (Fin.ext h)
  by_cases hv : v.val < u.val
  · have hs : (partnerRank u v hd).castSucc < u := by
      simpa only [Fin.lt_def, Fin.val_castSucc, partnerRank, ite_eq_left hv] using hv
    rw [Fin.succAbove_of_castSucc_lt _ _ hs]
    exact Fin.ext (by simp [partnerRank, hv])
  · have hs : u ≤ (partnerRank u v hd).castSucc := by
      simp only [Fin.le_def, Fin.val_castSucc, partnerRank, ite_eq_right hv]
      omega
    rw [Fin.succAbove_of_le_castSucc _ _ hs]
    apply Fin.ext
    simp only [Fin.val_succ, partnerRank, ite_eq_right hv]
    omega

/-- An exterior read at the skipped partner rank gives the word for precisely
the wire shared by both endpoints of that physical link. -/
theorem exteriorRows_word (w : ℕ) (u v : Fin (R + 1)) (hd : u ≠ v) (j : Fin r)
    (b : Fin link) (links : Wire R r link Edge → Bool) :
    TeamTapeInputEmit.headerWord w ((exteriorRows u j links)[(partnerRank u v hd).val]?.getD []) b =
      TeamTapeInputEmit.word w (links (.inr (blockOf u v hd, j, b))).toNat := by
  have hr : (partnerRank u v hd).val < (exteriorRows u j links).length :=
    by rw [exteriorRows_count]; exact (partnerRank u v hd).isLt
  rw [List.getElem?_eq_getElem hr]
  simp only [exteriorRows, Option.getD_some, List.getElem_ofFn, Fin.eta, TeamTapeInputEmit.headerWord]
  simp [b.isLt, succAbove_partnerRank u v hd]

end Diagonal.Layout

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISAAdviceProof
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- Every addressed output word is exactly the processor's original literal word. -/
theorem AdviceLayout.copied_at (a : AdviceLayout) (f : BroadcastFrame) (original : ℕ → ℕ) {i n : ℕ}
    (hi : i < n) : a.copied f original n (a.dst+i) = original (a.src f i) := by simp [copied,hi]

/-- Any physical address outside the output interval retains its original word. -/
theorem AdviceLayout.copied_outside (a : AdviceLayout) (f : BroadcastFrame) (original : ℕ → ℕ)
    {x n : ℕ} (hx : ¬ (a.dst ≤ x ∧ x-a.dst < n)) : a.copied f original n x = original x := by
  simp [copied,hx]

private theorem copied_next_C138 (a : AdviceLayout) (f : BroadcastFrame) (original : ℕ → ℕ) (i : ℕ) :
    Function.update (a.copied f original i) (a.dst+i) (original (a.src f i)) = a.copied f original (i+1) := by
  funext x
  by_cases hx : x = a.dst+i
  · subst x; simp [AdviceLayout.copied]
  · rw [Function.update_of_ne hx]
    unfold AdviceLayout.copied
    split_ifs <;> first | rfl | omega

/-- A requested literal slot is inside the corresponding processor's input segment. -/
theorem AdviceLayout.src_lt_input {a : AdviceLayout} {f : BroadcastFrame} {w base : ℕ}
    (fit : a.Fits f w base) {i : ℕ} (hi : i < a.count) : a.src f i < f.processors*f.stride := by
  have h₁ : a.offset < f.stride := by unfold BroadcastFrame.stride; have := fit.literal; omega
  have h₂ := Nat.mul_le_mul_right f.stride (hi.trans_le fit.count : i < f.processors)
  rw [Nat.succ_mul] at h₂
  unfold src; omega

private theorem advice_setup {w : ℕ} (f : BroadcastFrame) (a : AdviceLayout) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (image : f.At (readings pub) (readings m)) (fields : a.At (readings pub) (readings m))
    (fit : f.Fits w (pub 0).val) (room : a.Fits f w (pub 0).val) :
    BoundedRun pub macros literalAdviceSetup s m literalAdviceSetup.slots
      (AdviceState a f (readings m) (readings s) 0) := by
  obtain ⟨_,r,p,lit,link,_,_⟩ := image
  obtain ⟨off,count,dst⟩ := fields
  have hs : f.stride < 2^w := by
    have hh := Nat.le_mul_of_pos_left f.stride fit.procs
    exact hh.trans_lt (fit.input.trans_lt (pub 0).isLt)
  have size : (pub 0).val + 28 < 2^w := by have := fit.frame; have := fit.out; omega
  have nonzero : w ≠ 0 := by rintro rfl; simp at size
  have read (d : Reg) (k : Word 8) (hk : k.val ≤ 28) (t : Reg → ℕ) :
      (readFrame d 62 63 k).safeReadOnly w (readings pub) (readings m) t := by
    simp (config := {decide := true}) [readFrame,Code.block,Code.safeReadOnly,Code.evalNat,addressOpFits,readings]
    omega
  have guard : ¬ f.processors < a.count := Nat.not_lt.mpr room.count
  have safe : literalAdviceSetup.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide := true}) [literalAdviceSetup,Code.block,readFrameFixed,requireLt,
      Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,r,p,lit,link,off,count,dst,guard,
      room.literal,read _ _ (by decide : (1:Word 8).val ≤ 28),
      read _ _ (by decide : (2:Word 8).val ≤ 28), read _ _ (by decide : (3:Word 8).val ≤ 28),
      read _ _ (by decide : (4:Word 8).val ≤ 28), read _ _ (by decide : (26:Word 8).val ≤ 28),
      read _ _ (by decide : (27:Word 8).val ≤ 28), read _ _ (by decide : (28:Word 8).val ≤ 28)]
    have := fit.three
    unfold BroadcastFrame.stride at hs
    omega
  obtain ⟨es,t,run,cap,val⟩ := literalAdviceSetup.runReadOnly pub macros m s safe
  refine ⟨es,t,m,run,cap,?_⟩
  constructor
  case keep =>
    intro j hj
    exact (congrFun val j).trans (literalAdviceSetup.evalNat_protected _ _ _
      (by decide : literalAdviceSetup.protects 30 = true) j hj)
  case memory => funext x; simp [AdviceLayout.copied,NatState.ofWords]
  all_goals
    change readings t _ = _
    rw [val]
    simp (config := {decide := true}) [literalAdviceSetup,Code.block,
      Code.evalNat,readFrameFixed,addressOp,requireLt,r,p,lit,link,off,count,dst,guard,
      room.literal,BroadcastFrame.stride,Nat.add_comm,Nat.mul_comm]

private theorem advice_bit {w : ℕ} (f : BroadcastFrame) (a : AdviceLayout) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (original : ℕ → ℕ) (bank : Reg → ℕ)
    (fit : f.Fits w (pub 0).val) (room : a.Fits f w (pub 0).val)
    (boolean : ∀ i < a.count, original (a.src f i) < 2)
    (i : ℕ) (hi : i < a.count) (s : Bank w) (m : Memory w)
    (hs : AdviceState a f original bank i (.ofWords s m)) :
    BoundedRun pub macros literalAdviceBit s m literalAdviceBit.slots (AdviceState a f original bank (i+1)) := by
  let st := NatState.ofWords s m
  have off : st.reg 34 = a.offset := hs.off
  have count : st.reg 35 = a.count := hs.count
  have dest : st.reg 36 = a.dst := hs.dst
  have stride : st.reg 38 = f.stride := hs.stride
  have cur : st.reg 39 = i := hs.cursor
  have one : st.reg 40 = 1 := hs.one
  have two : st.reg 41 = 2 := hs.two
  have addr := AdviceLayout.src_lt_input room hi
  have inside : i*f.stride+a.offset < 2^w := addr.trans_le (fit.input.trans (pub 0).isLt.le)
  have outside : ¬ (a.dst ≤ a.src f i ∧ a.src f i - a.dst < i) :=
    fun h => room.sourceDisjoint _ addr ⟨h.1,h.2.trans hi⟩
  have originalBit : st.mem (i*f.stride+a.offset) = original (a.src f i) :=
    (congrFun hs.memory _).trans (a.copied_outside f original outside)
  have bit := boolean i hi
  have stridePos : 0 < f.stride := by unfold BroadcastFrame.stride; have := room.literal; omega
  have procFits : f.processors < 2^w :=
    (Nat.le_mul_of_pos_right _ stridePos).trans_lt (fit.input.trans_lt (pub 0).isLt)
  have safe : literalAdviceBit.fixedSafe w (readings pub) st := by
    simp (config := {decide := true}) [literalAdviceBit,Code.block,Code.fixedSafe,Code.fixedEval,
      requireLt,Code.evalNat,Code.safeReadOnly,addressOpFits,addressOp,cur,stride,off,dest,one,two,originalBit,bit]
    have := room.dest
    have := room.count
    omega
  apply (literalAdviceBit.runFixed pub macros s m safe).mono le_rfl
  intro z hz
  rw [hz]
  constructor
  case keep =>
    intro j hj
    exact (literalAdviceBit.fixedEval_protected (readings pub) st
      (by decide : literalAdviceBit.protects 30 = true) j hj).trans (hs.keep j hj)
  case memory =>
    change (literalAdviceBit.fixedEval (readings pub) st).mem = _
    simp (config := {decide := true}) [literalAdviceBit,Code.block,Code.fixedEval,Code.evalNat,
      requireLt,addressOp,cur,stride,off,dest,two,originalBit,bit,← copied_next_C138]
    exact congrArg (fun b => Function.update b (a.dst+i) (original (a.src f i))) hs.memory
  all_goals
    change (literalAdviceBit.fixedEval (readings pub) st).reg _ = _
    simp (config := {decide := true}) [literalAdviceBit,Code.block,Code.fixedEval,Code.evalNat,
      requireLt,addressOp,cur,one,off,dest,two,stride,originalBit,bit,count]

/-- A fitted finite word table copies exactly the declared physical literal bits.
The formula for the memory image covers every address, including untouched
input tapes and frame slots. Each copied bit uses a constant number of ticks. -/
theorem readLiteralAdvice_run {w : ℕ} (f : BroadcastFrame) (a : AdviceLayout) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (image : f.At (readings pub) (readings m)) (fields : a.At (readings pub) (readings m))
    (fit : f.Fits w (pub 0).val) (room : a.Fits f w (pub 0).val)
    (boolean : ∀ i < a.count, readings m (a.src f i) < 2) :
    BoundedRun pub macros readLiteralAdvice s m (literalAdviceSetup.slots+a.count*(literalAdviceBit.slots+1)+1)
      (fun z => z.mem = a.copied f (readings m) a.count ∧ ∀ j : Reg, j.val < 30 → z.reg j = (s j).val) := by
  have start := advice_setup f a pub macros s m image fields fit room
  let I := AdviceState a f (readings m) (readings s)
  have loop t mt (h : I 0 (.ofWords t mt)) := run_counted_loop pub macros 39 35 literalAdviceBit
    a.count literalAdviceBit.slots I (fun _ _ h => ⟨h.cursor,h.count⟩)
    (fun i hi => advice_bit f a pub macros (readings m) (readings s) fit room boolean i hi)
    0 (Nat.zero_le _) t mt h
  apply (start.seq loop).mono
  · simp [Nat.add_assoc]
  · exact fun _ h => ⟨h.memory,h.keep⟩

/-- Arbitrary successful native returns have the identical memory image and
preserve the same low registers. -/
theorem readLiteralAdvice_test {w : ℕ} (f : BroadcastFrame) (a : AdviceLayout) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (image : f.At (readings pub) (readings m)) (fields : a.At (readings pub) (readings m))
    (fit : f.Fits w (pub 0).val) (room : a.Fits f w (pub 0).val)
    (boolean : ∀ i < a.count, readings m (a.src f i) < 2) :
    TestRun pub macros readLiteralAdvice s m (literalAdviceSetup.slots+a.count*(literalAdviceBit.slots+1)+1)
      True (fun z => z.mem = a.copied f (readings m) a.count ∧ ∀ j : Reg, j.val < 30 → z.reg j = (s j).val) :=
  (readLiteralAdvice_run f a pub macros s m image fields fit room boolean).asTest (by decide)

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISAAdviceInput
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

variable {w : ℕ} {f : BroadcastFrame} {a : AdviceLayout} {L : Pins.Layout}
  {pub : Arg → Word w} {m : Memory w}

private theorem same_geometry (broadcast : f.At (readings pub) (readings m))
    (pins : Pins.Frame L (readings pub) (readings m)) :
    f.processors = L.processors ∧ f.literal = L.literal ∧ f.stride = L.stride := by
  obtain ⟨_,teams,proc,lit,link,_,_⟩ := broadcast
  refine ⟨proc.symm.trans pins.processors,lit.symm.trans pins.literal,?_⟩
  rw [BroadcastFrame.stride,Pins.Layout.stride,Pins.Layout.offset,teams.symm.trans pins.teams,
    lit.symm.trans pins.literal,link.symm.trans pins.link]
  omega

/-- A physical advice word is the actual specified bit of the specified
processor's original literal field, including program-prefix bits. -/
theorem AdviceLayout.src_literal {r : Pins.ProcessorFields L}
    (broadcast : f.At (readings pub) (readings m)) (pins : Pins.Frame L (readings pub) (readings m))
    (input : r.ContainsInput m) (i : Fin L.processors)
    (j : Fin L.literal) (off : j.val = a.offset) :
    m (a.src f i) = TeamTapeInputEmit.headerWord w (r.literal i) j := by
  have h := (same_geometry broadcast pins).2.2
  simpa only [src,h,← off] using input.literal i j

private theorem headerWord_lt_two (bits : List Bool) (i : ℕ) :
    (TeamTapeInputEmit.headerWord w bits i).val < 2 := by
  have hb : (bits[i]?.getD false).toNat ≤ 1 := by cases (bits[i]?.getD false) <;> decide
  change (bits[i]?.getD false).toNat % 2^w < 2
  exact (Nat.mod_le ..).trans_lt (by omega)

/-- Every source word of the fitted copy is Boolean by the initialized tape
layout; no separate advice-bit premise is needed. -/
theorem AdviceLayout.source_bits {r : Pins.ProcessorFields L}
    (broadcast : f.At (readings pub) (readings m)) (pins : Pins.Frame L (readings pub) (readings m))
    (input : r.ContainsInput m) (room : a.Fits f w (pub 0).val) :
    ∀ i < a.count, readings m (a.src f i) < 2 := by
  intro i hi
  obtain ⟨procs,lit,_⟩ := same_geometry broadcast pins
  let k : Fin L.processors := ⟨i,procs ▸ hi.trans_le room.count⟩
  let j : Fin L.literal := ⟨a.offset,lit ▸ room.literal⟩
  change (m (a.src f k)).val < 2
  rw [AdviceLayout.src_literal broadcast pins input k j rfl]
  exact headerWord_lt_two (r.literal k) j

/-- The accepted startup execution copies bits from the actual parser fields
to consecutive destination addresses and preserves every other physical word. -/
theorem readLiteralAdvice_processorFields (macros : TeamOpcode.Macros w 8) (s : Bank w)
    (r : Pins.ProcessorFields L) (broadcast : f.At (readings pub) (readings m))
    (pins : Pins.Frame L (readings pub) (readings m)) (input : r.ContainsInput m)
    (fields : a.At (readings pub) (readings m))
    (fit : f.Fits w (pub 0).val) (room : a.Fits f w (pub 0).val) :
    TestRun pub macros readLiteralAdvice s m (literalAdviceSetup.slots+a.count*(literalAdviceBit.slots+1)+1)
      True (fun z => z.mem = a.copied f (readings m) a.count ∧
        (∀ j : Reg, j.val < 30 → z.reg j = (s j).val) ∧
        ∀ i : Fin L.processors, i.val < a.count → ∀ j : Fin L.literal, j.val = a.offset →
          z.mem (a.dst+i) = (TeamTapeInputEmit.headerWord w (r.literal i) j).val) := by
  apply (readLiteralAdvice_test f a pub macros s m broadcast fields fit room
    (AdviceLayout.source_bits broadcast pins input room)).mono le_rfl Iff.rfl
  rintro z ⟨hm,hr⟩
  refine ⟨hm,hr,?_⟩
  intro i hi j off
  rw [hm,a.copied_at f (readings m) hi]
  exact congrArg Fin.val (AdviceLayout.src_literal broadcast pins input i j off)

end RoutingISA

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

/-- Outside the destination interval the final memory agrees with its input. -/
theorem outputMemory_outside (m : Memory w) (d a : ℕ) (xs : List (List Bool))
    (h : a < d ∨ d+xs.length ≤ a) : outputMemory m d xs a = m a := by
  induction xs generalizing d m with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons] at h
    rw [outputMemory, ih _ _ (by omega),Function.update_of_ne (by omega)]

/-- The output word at each coordinate is the decoded little-endian value of exactly
its own `width` bits, including when the width is zero. -/
theorem outputMemory_word (m : Memory w) (d : ℕ) (xs : List (List Bool)) (i : ℕ) (hi : i < xs.length) :
    outputMemory m d xs (d+i) = word w (value xs[i]) := by
  induction xs generalizing m d i with
  | nil => simp at hi
  | cons b bs ih =>
    cases i with
    | zero => simp [outputMemory,outputMemory_outside _ _ _ _ (.inl (Nat.lt_succ_self _))]
    | succ i =>
      have hi' : i < bs.length := by simpa using hi
      simpa [outputMemory,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
        ih (Function.update m d (word w (value b))) (d+1) i hi'

/-- The decoder has linear cost in the number of input bits and output words. -/
theorem ticks_le (count width : ℕ) : ticks count width ≤ 8*count*(width+1)+8 := by
  unfold ticks widthTicks
  split <;> nlinarith

/-- On a disjoint bounded layout and a canonical bit stream the physical instruction
table decodes every broadcast word. Registers outside the documented ABI scratch
are preserved and the event record has no private guesses or sign changes. -/
theorem pack_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (xs : List (List Bool)) {p d width : ℕ} (hp : (s 50).val = p) (hd : (s 53).val = d)
    (hc : (s 51).val = xs.length) (hw : (s 52).val = width) (hone : (s 63).val = 1)
    (hwidth : width ≤ w) (hwords : ∀ b ∈ xs, b.length = width)
    (hfit : p+xs.length*width < 2^w) (hdfit : d+xs.length < 2^w)
    (hsep : p+xs.length*width ≤ d ∨ d+xs.length ≤ p) (hb : WordsAt m p xs) :
    ∃ es t, Runs pub mac pack s m es t (outputMemory m d xs) ∧
      TraceOK es [] (ticks xs.length width) ∧ Preserves scratch s t ∧
      (t 50).val = p+xs.length*width ∧ (t 53).val = d+xs.length := by
  obtain ⟨es,t,guard,ht,hp₁⟩ := widthGuard_runs pub mac s m hone (hw ▸ hwidth)
  let u := Function.update t (54 : Reg) (0 : Word w)
  have init : Runs pub mac (.constant 54 0) t m [tick w] u m := Runs.localStep _ rfl rfl
  have hu (j : Reg) (h : j ∉ [54,60,61]) : u j = s j := by
    simp at h
    simp [u,h,hp₁ j (by simp [h])]
  obtain ⟨fs,z,run,hfs,hp₂,hz,hz'⟩ := wordsLoop_runs pub mac u m xs
    ((congrArg Fin.val (hu 50 (by decide))).trans hp) ((congrArg Fin.val (hu 53 (by decide))).trans hd)
    (i := 0) (by simp [u]) ((congrArg Fin.val (hu 51 (by decide))).trans hc)
    ((congrArg Fin.val (hu 52 (by decide))).trans hw) ((congrArg Fin.val (hu 63 (by decide))).trans hone)
    (Nat.zero_add _) hwords hfit hdfit hsep hb
  refine ⟨_,z,.seq guard (.seq init run),?_,?_,hz,hz'⟩
  · have h₁ : TraceOK [tick w] [] 1 := by simp [TraceOK,tick]
    simpa [ticks,hw,Nat.add_assoc] using ht.append (h₁.append hfs)
  · intro j hj
    apply (hp₂ j hj).trans
    apply hu
    simp [scratch] at hj
    simp [hj]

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

/-- The bit packing routine reproduces the original word array. -/
theorem words_after_pack (m : Memory w) (start : ℕ) (xs : List (Word w)) :
    Words (DiagonalTallyBits.outputMemory m start (xs.map BurstRAM.wordBits)) start xs := by
  intro i
  rw [DiagonalTallyBits.outputMemory_word m start _ i.val (by simp), List.getElem_map,
    TapeWord.value_wordBits]
  exact Fin.ext (word_val w _ xs[i.val].isLt)

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISAUnitPartner
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- The unit-branch check returns precisely on all-zero incident blocks, preserves
the setup registers and costs at most one cursor copy and one complete scan. -/
theorem unitPartner_check {w : ℕ} (f : BroadcastFrame) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (m : Memory w) (base : ℕ)
    (image : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val) :
    PartnerCheck pub macros m f.teams f.team (1 + f.capacity * (zeroScanBody.slots + 1) + 1)
      unitPartner (partnerInv f base) (f.ZeroFrom (readings m) 0) := by
  suffices paths : ∀ i < f.teams, i ≠ f.team → ∀ s : Bank w,
      partnerInv f base s → (s 11).val = i →
      (f.ZeroFrom (readings m) 0 i → ∃ es t, Runs pub macros unitPartner s m es t m ∧
        traceCost es ≤ 1 + f.capacity * (zeroScanBody.slots + 1) + 1 ∧
        partnerInv f base t ∧ t 11 = s 11) ∧
      (∀ {es t mt}, Runs pub macros unitPartner s m es t mt →
        mt = m ∧ partnerInv f base t ∧ t 11 = s 11 ∧ f.ZeroFrom (readings m) 0 i) from
    ⟨fun i hi hd s hs h11 => (paths i hi hd s hs h11).1,
     fun i hi hd s hs h11 => (paths i hi hd s hs h11).2⟩
  intro i hi hd s hs h11
  let u := Function.update s (10 : Reg) (s 0)
  have copy : Runs pub macros (.copy 10 0) s m [tick w] u m := Runs.localStep m rfl rfl
  have inv : partnerInv f base u := partnerInv_of_preserves hs fun k hk => by
    have hne : k ≠ 10 := by
      rintro rfl
      exact (by decide : ¬ ((10 : Reg).val ≤ 9 ∨ (10 : Reg) = 14 ∨ (10 : Reg) = 19)) hk
    simp only [u, Function.update_of_ne hne]
  have start : (u 10).val = 0 := by simpa only [u, Function.update_self, readings] using hs.1.1
  have limit : (u 7).val = f.capacity := inv.1.2.2.2.2.2.2.2.1
  have partner : u 11 = s 11 := Function.update_of_ne (by decide) ..
  have index : (u 11).val = i := (congrArg Fin.val partner).trans h11
  have room : ZeroScanRoom w (readings pub) (readings m) (u 11).val (u 10).val (u 7).val := by
    rw [index, start, limit]
    exact scanRoom image fit hi hd 0
  have bounds : (u 10).val ≤ (u 7).val := start ▸ Nat.zero_le _
  have good : (∀ j, (u 10).val ≤ j → j < (u 7).val →
      (m (zeroScanAddr (readings pub) (readings m) (u 11).val j)).val = 0) ↔
      f.ZeroFrom (readings m) 0 i := by
    simp only [start, limit, index, scanAddr_eq image, BroadcastFrame.ZeroFrom, readings]
  have post {t : Bank w} (hr : ZeroScanResult u t) : partnerInv f base t ∧ t 11 = s 11 := by
    refine ⟨partnerInv_of_preserves inv fun k hk => congrArg Fin.val (hr.2 k ?_ ?_ ?_),
      (hr.2 11 (by decide) (by decide) (by decide)).trans partner⟩
    · rcases hk with hk | rfl | rfl
      · omega
      · decide
      · decide
    · rintro rfl
      exact (by decide : ¬ ((10 : Reg).val ≤ 9 ∨ (10 : Reg) = 14 ∨ (10 : Reg) = 19)) hk
    · rintro rfl
      exact (by decide : ¬ ((12 : Reg).val ≤ 9 ∨ (12 : Reg) = 14 ∨ (12 : Reg) = 19)) hk
  constructor
  · intro hz
    obtain ⟨es, t, run, cost, res⟩ :=
      zeroScan_run pub macros m u inv.1.1 inv.1.2.1 bounds room (good.mpr hz)
    refine ⟨_, t, copy.seq run, ?_, post res⟩
    change 1 + traceCost es ≤ _
    rw [start, limit, Nat.sub_zero] at cost
    omega
  · intro es t mt run
    obtain ⟨v, mv, _, _, _, init, tail⟩ := Runs.seq_iff.mp run
    obtain ⟨_, hv, hm⟩ := init.unique_of_deterministic rfl copy
    subst v
    subst mv
    obtain ⟨mem, res, hz⟩ := zeroScan_sound pub macros m u inv.1.1 inv.1.2.1 bounds room tail
    exact ⟨mem, (post res).1, (post res).2, good.mp hz⟩

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISAPaddingProof
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

variable {w : ℕ}

private theorem checkAll {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8} {m : Memory w}
    (f : BroadcastFrame) (start : List Code) (hne : start ≠ []) (s : Bank w) (base extra : ℕ)
    (c : Code) (ok : ℕ → Prop) (det : (Code.block start).deterministic = true)
    (setup : ∃ es t, Runs pub macros (.block start) s m es t m ∧
      traceCost es ≤ (Code.block start).slots ∧ partnerInv f base t ∧ (t 11).val = 0)
    (check : PartnerCheck pub macros m f.teams f.team (extra+f.capacity*(zeroScanBody.slots+1)+1)
      c (partnerInv f base) ok) :
    NativeLinkCheck pub macros (.block (start ++ [partnerLoop c])) s m
      (f.linkCheckTicks (Code.block start).slots extra) (∀ i < f.teams, i ≠ f.team → ok i) := by
  obtain ⟨hs,t,init,hc,hinv,hzero⟩ := setup
  have split {es z mz} :
      Runs pub macros (.block (start ++ [partnerLoop c])) s m es z mz ↔
      Runs pub macros (.seq (.block start) (partnerLoop c)) s m es z mz :=
    Runs.block_append_iff hne (by simp)
  constructor
  · intro good
    obtain ⟨fs,z,rl,hl,_,_⟩ := partnerLoop_complete (partnerRegs f base) check good t hinv
      (by rw [hzero]; exact Nat.zero_le _)
    rw [hzero, Nat.sub_zero] at hl
    refine ⟨_,z,split.mpr (init.seq rl),?_⟩
    rw [show traceCost (hs ++ fs) = traceCost hs + traceCost fs from VPVNP.RAMBuckets.cost_append ..]
    unfold BroadcastFrame.linkCheckTicks
    change traceCost fs ≤ f.teams * (extra + f.capacity * (zeroScanBody.slots+1) + 5) + 1 at hl
    omega
  · intro es z mz r
    obtain ⟨v,mv,gs,fs,_,head,tail⟩ := Runs.seq_iff.mp (split.mp r)
    obtain ⟨_,ht,hm⟩ := head.unique_of_deterministic det init
    subst v
    subst mv
    obtain ⟨hm,_,_,ha⟩ := partnerLoop_sound (partnerRegs f base) check hinv hzero tail
    exact ⟨hm,ha⟩

private theorem initCounter {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    (f : BroadcastFrame) (m : Memory w) (base : ℕ) (s : Bank w) (h : partnerInv f base s) :
    ∃ t, Runs pub macros (.copy 11 0) s m [tick w] t m ∧ partnerInv f base t ∧ (t 11).val = 0 := by
  refine ⟨_,Runs.localStep m rfl rfl,(partnerRegs f base).counter s h (s 0),?_⟩
  simp only [Function.update_self]
  exact h.1.1

/-- On the unit branch, the exact instruction fragment checks every word in every incident
block, with a common time bound linear in the physical exterior and number of partners. -/
theorem unitLinks_check (f : BroadcastFrame) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (image : f.At (readings pub) (readings m))
    (fit : f.Fits w (pub 0).val) :
    NativeLinkCheck pub macros unitLinks s m (f.linkCheckTicks (headerSetup.slots+1) 1)
      (∀ i < f.teams, i ≠ f.team → f.ZeroFrom (readings m) 0 i) := by
  obtain ⟨es,t,init,hi,st⟩ := headerSetup_run f pub macros s m image fit
  let base := (t 19).val
  obtain ⟨z,rc,hv,h0⟩ := initCounter (pub := pub) (macros := macros) f m base t ⟨st,rfl⟩
  apply checkAll f [headerSetup,.copy 11 0] (by decide) s base 1 unitPartner
    (f.ZeroFrom (readings m) 0) (by decide) _ (unitPartner_check f pub macros m base image fit)
  refine ⟨_,z,init.seq rc,?_,hv,h0⟩
  rw [show traceCost (es ++ [tick w]) = traceCost es + 1 from VPVNP.RAMBuckets.cost_append ..]
  exact Nat.add_le_add_right hi 1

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

-- OAI.Computability.BorderVNP.TransmissionPinsIdentityStep
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Pins

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

private theorem afterDet {c d s m es t mt fs u mu}
    (first : Runs pub macros c s m es t mt) (det : c.deterministic = true)
    (both : Runs pub macros (.seq c d) s m fs u mu) :
    ∃ gs, Runs pub macros d t mt gs u mu := by
  cases both with
  | atom h => cases h
  | seq r tail =>
    obtain ⟨_, rfl, rfl⟩ := first.unique_of_deterministic det r
    exact ⟨_, tail⟩

private theorem requireEq_sound {i j s m es t mt} (r : Runs pub macros (requireEq i j) s m es t mt) :
    s i = s j := by
  by_contra hn
  cases r with
  | atom h => cases h
  | ifEq h =>
    rw [ite_eq_right hn] at h
    cases h with | atom h => cases h

/-- The physical comparison has the same truth value as the equality of the two
addressed memory words. On success the sole persistent register change is the increment. -/
private theorem compareOne (L : Layout) (x : ℕ) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (m : Memory w) (s : Bank w) (h : Ready L x s)
    (hl : 0 < L.literal) (ha : livePinAddress L.teams L.literal L.link x < 2^w)
    (hb : L.starbase+x < 2^w) (hx : x+1 < 2^w) :
    ((∃ es t mt, Runs pub macros identityPinStep s m es t mt) →
      m (livePinAddress L.teams L.literal L.link x) = m (L.starbase+x)) ∧
    (m (livePinAddress L.teams L.literal L.link x) = m (L.starbase+x) →
      ∃ es t, Runs pub macros identityPinStep s m es t m ∧ Ready L (x+1) t) := by
  obtain ⟨es, a, first, _, ready, read⟩ := fetchLivePin_run L x pub macros m s h hl ha
  let b := Function.update a (16 : Reg) (a 11 + a 6)
  let c := Function.update b (15 : Reg) (m (b 16).val)
  have add : Runs pub macros (.binary .add 16 11 6) a m [tick w] b m :=
    Runs.localStep m rfl rfl
  have load := Runs.load pub macros 15 16 b m
  have addr : (b 16).val = L.starbase + x := by
    change (Function.update a (16 : Reg) _ 16).val = _
    rw [Function.update_self, Fin.val_add]
    change (readings a 11 + readings a 6) % (2^w) = _
    rw [ready.starbase, ready.cursor, Nat.mod_eq_of_lt hb]
  have actual : c 14 = m (livePinAddress L.teams L.literal L.link x) := by
    simpa (config := { decide := true }) [c, b] using (Fin.ext read : a 14 = _)
  have refVal : c 15 = m (L.starbase+x) := by simp [c, addr]
  constructor
  · rintro ⟨fs, u, mu, both⟩
    obtain ⟨gs, tail⟩ := afterDet first (by decide) both
    obtain ⟨ks, tail⟩ := afterDet add (by decide) tail
    obtain ⟨js, tail⟩ := afterDet load (by decide) tail
    change Runs _ _ (.seq (requireEq 14 15) (.binary .add 6 6 1)) c m _ _ _ at tail
    cases tail with
    | atom hc => cases hc
    | seq chk _ => exact actual.symm.trans ((requireEq_sound chk).trans refVal)
  · intro eqWord
    have same : c 14 = c 15 := actual.trans (eqWord.trans refVal.symm)
    have chk : Runs pub macros (requireEq 14 15) c m [tick w, tick w] c m :=
      .ifEq (by rw [ite_eq_left same]; exact Runs.localStep _ rfl rfl)
    let t := Function.update c (6 : Reg) (c 6 + c 1)
    have inc : Runs pub macros (.binary .add 6 6 1) c m [tick w] t m := Runs.localStep _ rfl rfl
    refine ⟨_, t, first.seq (add.seq (load.seq (chk.seq inc))), ?_⟩
    have hcursor : (a 6).val = x := ready.cursor
    have hone : (a 1).val = 1 := ready.one
    cases ready
    constructor <;> simp_all (config := { decide := true }) [t, c, b, readings,
      Fin.val_add, Nat.mod_eq_of_lt hx]

/-- If the actual live pin equals the advised reference word, the native step returns
with the cursor advanced and its tick cost bounded by the fixed code size. -/
theorem identityPinStep_run (L : Layout) (x : ℕ) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (m : Memory w) (s : Bank w) (h : Ready L x s)
    (hl : 0 < L.literal) (ha : livePinAddress L.teams L.literal L.link x < 2^w)
    (hb : L.starbase+x < 2^w) (hx : x+1 < 2^w)
    (he : m (livePinAddress L.teams L.literal L.link x) = m (L.starbase+x)) :
    ∃ es t, Runs pub macros identityPinStep s m es t m ∧
      traceCost es ≤ identityPinStep.slots ∧ Ready L (x+1) t := by
  obtain ⟨es,t,r,post⟩ := (compareOne L x pub macros m s h hl ha hb hx).2 he
  exact ⟨es,t,r,r.cost_le_slots (by decide),post⟩

/-- Every returning comparison confirms equality at the actual addresses, preserves
all memory and advances the cursor exactly once within the same fixed tick bound. -/
theorem identityPinStep_sound (L : Layout) (x : ℕ) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (m : Memory w) (s : Bank w) (h : Ready L x s)
    (hl : 0 < L.literal) (ha : livePinAddress L.teams L.literal L.link x < 2^w)
    (hb : L.starbase+x < 2^w) (hx : x+1 < 2^w) {es t mt}
    (r : Runs pub macros identityPinStep s m es t mt) :
    m (livePinAddress L.teams L.literal L.link x) = m (L.starbase+x) ∧
      mt = m ∧ Ready L (x+1) t ∧ traceCost es ≤ identityPinStep.slots := by
  obtain ⟨necessity, sufficient⟩ := compareOne L x pub macros m s h hl ha hb hx
  have same := necessity ⟨_, _, _, r⟩
  obtain ⟨fs,u,rr,post⟩ := sufficient same
  obtain ⟨_,rfl,rfl⟩ := rr.unique_of_deterministic (by decide) r
  exact ⟨same, rfl, post, r.cost_le_slots (by decide)⟩

end RoutingISA.Pins

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionPinsIdentity
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Pins

open VPVNP.BurstRAM

variable {w : ℕ}

private theorem identityLoop_runs (L : Layout) (fit : IdentityFits L w) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (m : Memory w) (k x : ℕ) (s : Bank w)
    (ready : Ready L x s) (remaining : x+k = L.width)
    (matched : ∀ i, x ≤ i → i < L.width → pinMatch L m i) :
    ∃ es t, Runs pub macros (.whileLt 6 8 identityPinStep) s m es t m ∧
      traceCost es ≤ 1+k*(1+identityPinStep.slots) ∧ Ready L L.width t := by
  induction k generalizing x s with
  | zero =>
    have he : x = L.width := by simpa using remaining
    have eq : s 6 = s 8 := Fin.ext (ready.cursor.trans (he.trans ready.width.symm))
    exact ⟨_,s,.whileDone (by simp [eq]),by change 1 ≤ 1+0*(1+identityPinStep.slots); simp, he ▸ ready⟩
  | succ k ih =>
    have hx : x < L.width := by omega
    have guard : s 6 < s 8 := by
      change readings s 6 < readings s 8
      rwa [ready.cursor,ready.width]
    have hw : L.width < 2^w := ready.width ▸ (s 8).isLt
    obtain ⟨es,t,step,cost,post⟩ := identityPinStep_run L x pub macros m s ready fit.literal
      (fit.live x hx) (fit.reference x hx) (by omega) (matched x le_rfl hx)
    obtain ⟨fs,u,loop,time,finish⟩ := ih (x+1) t post (by omega)
      (fun i hi hj ↦ matched i (by omega) hj)
    refine ⟨_,u,.whileStep guard step loop,?_,finish⟩
    change 1 + traceCost (es++fs) ≤ _
    rw [Transmission.cost_append, Nat.succ_mul]
    omega

private theorem identityLoop_sound (L : Layout) (fit : IdentityFits L w) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (m : Memory w) (k x : ℕ) (s : Bank w)
    (ready : Ready L x s) (remaining : x+k = L.width) {es t mt}
    (r : Runs pub macros (.whileLt 6 8 identityPinStep) s m es t mt) :
    ∀ i, x ≤ i → i < L.width → pinMatch L m i := by
  induction k generalizing x s es with
  | zero => omega
  | succ k ih =>
    have hx : x < L.width := by omega
    have guard : s 6 < s 8 := by
      change readings s 6 < readings s 8
      rwa [ready.cursor,ready.width]
    have hw : L.width < 2^w := ready.width ▸ (s 8).isLt
    cases r with
    | atom h => cases h
    | whileDone h => contradiction
    | whileStep _ step loop =>
      obtain ⟨here, rfl, post, _⟩ := identityPinStep_sound L x pub macros m s ready fit.literal
        (fit.live x hx) (fit.reference x hx) (by omega) step
      intro i hi hj
      rcases eq_or_lt_of_le hi with he | ht
      · exact he ▸ here
      · exact ih (x+1) _ post (by omega) loop i ht hj

/-- Matching inputs return within the fixed setup cost and one bounded native step per bit. -/
theorem checkIdentityPins_run (L : Layout) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (m : Memory w) (s : Bank w) (frame : Frame L (readings pub) (readings m))
    (hframe : readings pub 0 + 24 < 2^w) (ht : 0 < L.teams) (hs : L.stride < 2^w)
    (hc : L.count < 2^w) (fit : L.team = 0 → IdentityFits L w) (matched : IdentityMatches L m) :
    ∃ es t, Runs pub macros checkIdentityPins s m es t m ∧
      traceCost es ≤ pinSetup.slots + 2 + L.width*(1+identityPinStep.slots) := by
  obtain ⟨fs, a, setup, bound, ready⟩ := pinSetup_run L pub macros m s frame hframe ht hs hc
  have test : a 0 = a 2 ↔ L.team = 0 := by
    rw [Fin.ext_iff]
    exact ready.team ▸ ready.zero ▸ Iff.rfl
  by_cases h0 : L.team = 0
  · obtain ⟨gs,t,loop,cost,_⟩ := identityLoop_runs L (fit h0) pub macros m L.width 0 a ready
      (Nat.zero_add _) (fun i _ hi ↦ matched h0 i hi)
    refine ⟨_,t,.seq setup (.ifEq (by rw [ite_eq_left (test.mpr h0)]; exact loop)), ?_⟩
    rw [Transmission.cost_append]
    change traceCost fs + (1 + traceCost gs) ≤ _
    omega
  · refine ⟨_,a,.seq setup (.ifEq (by rw [ite_eq_right (test.not.mpr h0)]; exact Runs.localStep _ rfl rfl)), ?_⟩
    rw [Transmission.cost_append]
    change traceCost fs + 2 ≤ _
    omega

/-- Exact normal-return condition for the full native pin check, including its frame
initialization and its branch on the team number. -/
theorem checkIdentityPins_iff (L : Layout) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (m : Memory w) (s : Bank w) (frame : Frame L (readings pub) (readings m))
    (hframe : readings pub 0 + 24 < 2^w) (ht : 0 < L.teams) (hs : L.stride < 2^w)
    (hc : L.count < 2^w) (fit : L.team = 0 → IdentityFits L w) :
    (∃ es t mt, Runs pub macros checkIdentityPins s m es t mt) ↔ IdentityMatches L m := by
  obtain ⟨es, a, setup, _, ready⟩ := pinSetup_run L pub macros m s frame hframe ht hs hc
  have test : a 0 = a 2 ↔ L.team = 0 := by
    rw [Fin.ext_iff]
    exact ready.team ▸ ready.zero ▸ Iff.rfl
  constructor
  · rintro ⟨gs,t,mt,r⟩ ht0
    have eq := test.mpr ht0
    unfold checkIdentityPins at r
    cases r with
    | atom h => cases h
    | seq initRun branch =>
      obtain ⟨_, rfl, rfl⟩ := setup.unique_of_deterministic (by decide) initRun
      cases branch with
      | atom h => cases h
      | ifEq tail =>
        rw [ite_eq_left eq] at tail
        exact fun i hi ↦ identityLoop_sound L (fit ht0) pub macros m L.width 0 a ready
          (Nat.zero_add _) tail i (Nat.zero_le _) hi
  · intro matched
    obtain ⟨fs,u,run,_⟩ := checkIdentityPins_run L pub macros m s frame hframe ht hs hc fit matched
    exact ⟨fs,u,m,run⟩

/-- On every returning native check the original memory is intact, the trace has no
private choices and the charged ticks are linear in the genuine width. -/
theorem checkIdentityPins_effects (L : Layout) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (m : Memory w) (s : Bank w) (frame : Frame L (readings pub) (readings m))
    (hframe : readings pub 0 + 24 < 2^w) (ht : 0 < L.teams) (hs : L.stride < 2^w)
    (hc : L.count < 2^w) (fit : L.team = 0 → IdentityFits L w) {es t mt}
    (r : Runs pub macros checkIdentityPins s m es t mt) :
    mt = m ∧ es.flatMap TeamRAM.Event.choices = [] ∧
      traceCost es ≤ pinSetup.slots + 2 + L.width*(1+identityPinStep.slots) := by
  have matched := (checkIdentityPins_iff L pub macros m s frame hframe ht hs hc fit).mp ⟨_,_,_,r⟩
  obtain ⟨gs,u,rr,bound⟩ := checkIdentityPins_run L pub macros m s frame hframe ht hs hc fit matched
  obtain ⟨rfl,_,rfl⟩ := rr.unique_of_deterministic (by decide) r
  exact ⟨rfl,noChoices r (by decide),bound⟩

end RoutingISA.Pins

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISABroadcastCompare
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8} {m : Memory w}

private theorem mem_eq_of_readings {m' : Memory w} (h : readings m' = readings m) : m' = m :=
  funext fun j => Fin.ext (congrFun h j)

private theorem comparePartner (f : BroadcastFrame)
    (image : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val) :
    PartnerCheck pub macros m f.teams f.team (2 + f.header*(compareHeaderBit.slots+1))
      (.seq (.copy 10 0) (.whileLt 10 6 compareHeaderBit)) (fun s => f.Stable (readings s))
      (fun i => ∀ j < f.header, m (f.addr i j) = m (f.dst+j)) := by
  suffices all : ∀ i < f.teams, i ≠ f.team → ∀ s : Bank w, f.Stable (readings s) →
      (s 11).val = i →
      TestRun pub macros (.seq (.copy 10 0) (.whileLt 10 6 compareHeaderBit)) s m
        (2 + f.header*(compareHeaderBit.slots+1))
        (∀ j < f.header, m (f.addr i j) = m (f.dst+j))
        (fun z => f.Stable z.reg ∧ z.reg 11 = i ∧ z.mem = readings m) by
    constructor
    · intro i hi other s hs pos good
      obtain ⟨es,t,mt,r,c,st,ti,tm⟩ := (all i hi other s hs pos).complete good
      obtain rfl := mem_eq_of_readings tm
      exact ⟨es,t,r,c,st,Fin.ext (ti.trans pos.symm)⟩
    · intro i hi other s hs pos es t mt run
      obtain ⟨good,st,ti,tm⟩ := (all i hi other s hs pos).sound run
      exact ⟨mem_eq_of_readings tm,st,Fin.ext (ti.trans pos.symm),good⟩
  intro i hi other s hs pos
  let ok (j : ℕ) := m (f.addr i j) = m (f.dst+j)
  let Inv (j : ℕ) (z : NatState) := f.Stable z.reg ∧ z.reg 11 = i ∧ z.reg 10 = j ∧ z.mem = readings m
  have step : ∀ j < f.header, ∀ t mt, Inv j (.ofWords t mt) →
      TestRun pub macros compareHeaderBit t mt compareHeaderBit.slots (ok j) (Inv (j+1)) := by
    rintro j hj t mt ⟨st,hp,hj',hm⟩
    have eqm : mt = m := mem_eq_of_readings hm
    subst mt
    change (t 11).val = i at hp
    change (t 10).val = j at hj'
    obtain ⟨u,stable,part,next,forward,sound⟩ := compareHeaderBit_paths (macros := macros)
      f image fit st (hp ▸ hi) (hp ▸ other) (hj' ▸ hj)
    have post : Inv (j+1) (.ofWords u m) :=
      ⟨stable,(congrArg Fin.val part).trans hp,next.trans (congrArg (· + 1) hj'),rfl⟩
    constructor
    · intro check
      obtain ⟨es,r,c⟩ := forward (by simpa only [hp,hj'] using check)
      exact ⟨es,u,m,r,c,post⟩
    · intro es v mv run
      obtain ⟨rfl,rfl,eq⟩ := sound run
      exact ⟨by simpa only [hp,hj'] using eq,post⟩
  let u := Function.update s 10 (s 0)
  have start : Runs pub macros (.copy 10 0) s m [tick w] u m := .localStep m rfl rfl
  have inv : Inv 0 (.ofWords u m) := by
    refine ⟨?_,?_,?_,rfl⟩
    · simpa (config := {decide := true}) [BroadcastFrame.Stable,NatState.ofWords,readings,u] using hs
    · simpa (config := {decide := true}) [NatState.ofWords,readings,u] using pos
    · simpa [NatState.ofWords,readings,u] using hs.1
  have chk := test_counted_loop 10 6 compareHeaderBit f.header (fun _ => compareHeaderBit.slots)
    ok Inv (fun _ _ h => ⟨h.2.2.1,h.1.2.2.2.2.2.2.1⟩) step 0 (Nat.zero_le _) u m inv
  constructor
  · intro good
    obtain ⟨es,t,mt,r,c,st,hp,_,hm⟩ := chk.complete (fun j _ hj => good j hj)
    refine ⟨_,t,mt,start.seq r,?_,st,hp,hm⟩
    change 1 + traceCost es ≤ _
    have bound : traceCost es ≤ f.header*(compareHeaderBit.slots+1)+1 := by
      simpa [Finset.sum_const] using c
    omega
  · intro es t mt run
    obtain ⟨u',mu,_,_,_,first,loop⟩ := Runs.seq_iff.mp run
    obtain ⟨_,rfl,rfl⟩ := first.unique_of_deterministic rfl start
    obtain ⟨pass,st,hp,_,hm⟩ := chk.sound loop
    exact ⟨fun j hj => pass j (Nat.zero_le _) hj,st,hp,hm⟩

private theorem stablePartner (f : BroadcastFrame) :
    PartnerRegs f.teams f.team (fun s : Bank w => f.Stable (readings s)) where
  values _ h := ⟨h.2.1,h.2.2.1,h.2.2.2.1⟩
  counter s hs v := by
    simpa (config := {decide := true}) [BroadcastFrame.Stable, readings] using hs

private theorem partnerStart {s : Bank w} (f : BroadcastFrame) (hs : f.Stable (readings s)) :
    ∃ u, Runs pub macros (.copy 11 0) s m [tick w] u m ∧ f.Stable (readings u) ∧ (u 11).val = 0 :=
  ⟨_,Runs.localStep m rfl rfl,(stablePartner f).counter s hs _,by rw [Function.update_self]; exact hs.1⟩

/-- Equal incident prefixes give an actual returning scan bounded linearly in the teams and bits. -/
theorem compareHeaders_run {s : Bank w} (f : BroadcastFrame)
    (image : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (stable : f.Stable (readings s))
    (good : ∀ i < f.teams, i ≠ f.team → ∀ j < f.header, m (f.addr i j) = m (f.dst+j)) :
    ∃ es t, Runs pub macros compareHeaders s m es t m ∧
      traceCost es ≤ 2+f.teams*(6+f.header*(compareHeaderBit.slots+1)) ∧
      f.Stable (readings t) ∧ (t 11).val = f.teams := by
  obtain ⟨u,init,stable',zero⟩ := partnerStart (pub := pub) (macros := macros) (m := m) f stable
  obtain ⟨es,t,r,c,st,fin⟩ := partnerLoop_complete (stablePartner f) (comparePartner f image fit)
    good u stable' (zero ▸ Nat.zero_le _)
  refine ⟨_,t,init.seq r,?_,st,fin⟩
  change 1 + traceCost es ≤ _
  rw [zero,Nat.sub_zero,show 2+f.header*(compareHeaderBit.slots+1)+4 =
    6+f.header*(compareHeaderBit.slots+1) by omega] at c
  omega

/-- A returning scan validates every word in every incident prefix against the saved copy. -/
theorem compareHeaders_sound {s : Bank w} (f : BroadcastFrame)
    (image : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (stable : f.Stable (readings s)) {es t mt} (run : Runs pub macros compareHeaders s m es t mt) :
    mt = m ∧ f.Stable (readings t) ∧ (t 11).val = f.teams ∧
      ∀ i < f.teams, i ≠ f.team → ∀ j < f.header, m (f.addr i j) = m (f.dst+j) := by
  obtain ⟨u,init,stable',zero⟩ := partnerStart (pub := pub) (macros := macros) (m := m) f stable
  obtain ⟨u',mu,_,_,_,first,loop⟩ := Runs.seq_iff.mp run
  obtain ⟨_,rfl,rfl⟩ := first.unique_of_deterministic rfl init
  exact partnerLoop_sound (stablePartner f) (comparePartner f image fit) stable' zero loop

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISABroadcastProof
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

private theorem copy_agrees_iff {w : ℕ} (f : BroadcastFrame) {base : ℕ}
    (fit : f.Fits w base) (m : ℕ → ℕ) (mt : Memory w)
    (image : readings mt = f.copied m f.header) :
    (∀ v < f.teams, v ≠ f.team → ∀ j < f.header, mt (f.addr v j) = mt (f.dst+j)) ↔ f.Agrees m := by
  have eq (v : ℕ) (hv : v < f.teams) (hd : v ≠ f.team) (j : ℕ) (hj : j < f.header) :
      mt (f.addr v j) = mt (f.dst+j) ↔ m (f.addr v j) = m (f.addr f.partner j) := by
    have before : f.addr v j < f.dst :=
      (f.addr_lt_input fit hv hd (hj.trans_le fit.cap)).trans_le
        (fit.input.trans (by have := fit.frame; omega))
    rw [←Fin.val_inj]
    change readings mt (f.addr v j) = readings mt (f.dst+j) ↔ _
    rw [image, f.copied_before m f.header _ before, f.copied_at m hj]
  exact ⟨fun h v hv hd j hj ↦ (eq v hv hd j hj).mp (h v hv hd j hj),
    fun h v hv hd j hj ↦ (eq v hv hd j hj).mpr (h v hv hd j hj)⟩

/-- On actual Boolean input words, the native broadcast checker returns exactly
when the physical prefixes agree. Its returned scratch memory contains the
reference prefix and preserves all words outside that interval. -/
theorem readBroadcast_test {w : ℕ} (f : BroadcastFrame) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (image : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (bits : f.ReferenceBits (readings m)) :
    TestRun pub macros readBroadcast s m f.readTicks (f.Agrees (readings m))
      (fun z ↦ f.Stable z.reg ∧ z.mem = f.copied (readings m) f.header) := by
  obtain ⟨es,t,first,cost,stable⟩ := headerSetup_run f pub macros s m image fit
  have setup : BoundedRun pub macros headerSetup s m headerSetup.slots
      (fun z ↦ f.Stable z.reg ∧ z.mem = readings m) := ⟨es,t,m,first,cost,stable,rfl⟩
  let P (z : NatState) := f.Stable z.reg ∧ z.mem = f.copied (readings m) f.header
  have compare (u : Bank w) (mu : Memory w) (hp : P (.ofWords u mu)) :
      TestRun pub macros compareHeaders u mu (2+f.teams*(6+f.header*(compareHeaderBit.slots+1)))
        (f.Agrees (readings m)) P := by
    obtain ⟨st,hm⟩ := hp
    change readings mu = f.copied (readings m) f.header at hm
    have img : f.At (readings pub) (readings mu) := hm ▸ f.copied_image fit image _
    have same := copy_agrees_iff f fit (readings m) mu hm
    constructor
    · intro h
      obtain ⟨fs,z,run,cap,kept,_⟩ := compareHeaders_run f img fit st (same.mpr h) (macros := macros)
      exact ⟨fs,z,mu,run,cap,kept,hm⟩
    · intro fs z mz run
      obtain ⟨rfl,st',_,agree⟩ := compareHeaders_sound f img fit st run
      exact ⟨same.mp agree,st',hm⟩
  have tail (u : Bank w) (mu : Memory w) (hp : f.Stable (readings u) ∧ readings mu = readings m) :
      TestRun pub macros (.seq copyHeader compareHeaders) u mu
        ((2+f.header*(copyHeaderBit.slots+1))+(2+f.teams*(6+f.header*(compareHeaderBit.slots+1))))
        (True ∧ f.Agrees (readings m)) P := by
    obtain ⟨st,hm⟩ := hp
    have same : mu = m := funext fun j ↦ Fin.ext (congrFun hm j)
    subst mu
    exact ((copyHeader_run f pub macros u m image fit bits st).asTest (by decide)).seq compare
  exact ((setup.asTest (by decide)).seq tail).mono le_rfl (by simp) (fun _ h ↦ h)

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionPinSlots
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA.Pins

variable {R r t d link inner n : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)

/-- Flattening the per-processor pin fields produces exactly the specified live
index and its clamped padding, in the contraction's processor order. -/
theorem Wiring.processorFields_pins (u : Fin (R+1)) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (ibase hbase starbase : ℕ) :
    (G.processorFields u pin ext ibase hbase starbase).pinBits =
      List.ofFn fun x : Fin (r*(G.program.length+t)) => liveBit u pin x.val := by
  rw [List.ofFn_mul]
  simp only [ProcessorFields.pinBits, Wiring.processorFields, Wiring.pinLayout]
  congr 1
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  simp only [OAI.Computability.BorderVNP.TeamContraction.pinBit, liveBit, finProdFinEquiv_apply_val, Nat.mul_comm (G.program.length+t),
    Nat.add_comm j.val]

/-- Reading the true secondary word returns its encoded contraction slot at each
position, both on team zero and on the teams with entirely clamped pin fields. -/
theorem Wiring.read_liveBit {w : ℕ} (u : Fin (R+1)) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (ibase hbase starbase : ℕ) (m : Memory w)
    (physical : (G.processorFields u pin ext ibase hbase starbase).ContainsInput m)
    (x : ℕ) (hx : x < r*(G.program.length+t)) :
    m (RoutingISA.livePinAddress (R+1) (G.program.length+t) link x) =
      TeamTapeInputEmit.word w (liveBit u pin x).toNat := by
  calc
    _ = TeamTapeInputEmit.headerWord w (G.processorFields u pin ext ibase hbase starbase).pinBits x :=
      physical.pin x hx
    _ = _ := by rw [G.processorFields_pins]; simp [TeamTapeInputEmit.headerWord, hx]

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionInputParser
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP UniversalMachine Diagonal.Layout RoutingISA.Pins

variable {R r t d link inner n a : ℕ} {Edge : Type}

/-- Enumerating the pinned literal tail restores the exact length fields and free bits. -/
theorem ofFn_cutTail (n size inner : ℕ) (free : Fin a → Bool) :
    List.ofFn (cutTail n size inner free) =
      TeamTapeInput.parameters (TeamTapeInput.digits n size) (TeamTapeInput.digits n inner)
        ++ List.ofFn free := by
  apply List.ext_getElem
  · rw [List.length_ofFn, List.length_append, TeamTapeInput.length_parameters, List.length_ofFn]; rfl
  · intros; simp [cutTail]

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionPinIndex
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP.BurstRAM Diagonal.Layout RoutingISA RoutingISA.Pins

variable {R r t d link inner n w : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)

private theorem word_bit_inj {b c : Bool} (hw : 1 < 2^w) (e : TeamTapeInputEmit.word w b.toNat = TeamTapeInputEmit.word w c.toNat) :
    b = c := by
  have hv := congrArg Fin.val e
  simp only [TeamTapeInputEmit.word, Fin.val_ofNat, Nat.mod_eq_of_lt ((Bool.toNat_le b).trans_lt hw),
    Nat.mod_eq_of_lt ((Bool.toNat_le c).trans_lt hw)] at hv
  cases b <;> cases c <;> simp_all

/-- With the actual initialized processor words and advised H* in RAM, the memory
criterion for the identity branch is exactly equality of the two finite bit functions
on team zero. Other teams perform no index comparison. -/
theorem Wiring.identityMatches_iff (u : Fin (R+1)) (pin advised : Fin d → Bool)
    (ext : Exterior R r link → Bool) (ibase hbase starbase : ℕ) (m : Memory w)
    (physical : (G.processorFields u pin ext ibase hbase starbase).ContainsInput m)
    (reference : ∀ i : Fin d, m (starbase+i.val) = TeamTapeInputEmit.word w (advised i).toNat)
    (hw : 1 < 2^w) (room : d ≤ r*(G.program.length+t)) :
    IdentityMatches (G.pinLayout u ibase hbase starbase) m ↔ (u = 0 → pin = advised) := by
  constructor
  · intro matched hu
    subst u
    funext i
    have e := matched rfl i.val i.isLt
    change m (livePinAddress (R+1) (G.program.length+t) link i.val) = m (starbase+i.val) at e
    rw [G.read_liveBit _ pin ext ibase hbase starbase m physical _ (i.isLt.trans_le room),
      reference i] at e
    apply word_bit_inj hw
    simpa [liveBit, i.isLt] using e
  · intro eqIndex hu x hx
    have hu' : u = 0 := Fin.ext hu
    have eq := congrFun (eqIndex hu') (⟨x,hx⟩ : Fin d)
    change m (livePinAddress (R+1) (G.program.length+t) link x) = m (starbase+x)
    rw [G.read_liveBit u pin ext ibase hbase starbase m physical _ (hx.trans_le room),
      reference ⟨x,hx⟩]
    have hx' : x < d := hx
    simpa only [liveBit, hu', ite_true, dite_eq_left hx'] using congrArg (fun b : Bool => TeamTapeInputEmit.word w b.toNat) eq

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionExteriorWire
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Pins

variable {R r t d link inner n w : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)

/-- A surviving processor input in the true RAM image reads exactly the common
summation variable at the queried partner and flat link position. -/
theorem Wiring.read_exterior (u v : Fin (R + 1)) (hd : u ≠ v) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (ibase hbase starbase : ℕ) (m : Memory w)
    (physical : (G.processorFields u pin ext ibase hbase starbase).ContainsInput m)
    (pos : Fin (r * link)) :
    m (physicalBitAddress u.val (R + 1) (G.program.length + t) link v.val pos.val) =
      TeamTapeInputEmit.word w (ext (blockOf u v hd, pos.divNat, pos.modNat)).toNat := by
  have hn : v.val ≠ u.val := fun h => hd (Fin.ext h.symm)
  exact (physical.exterior v.val pos.val u.isLt v.isLt hn pos.isLt).trans
    (exteriorRows_word w u v hd pos.divNat pos.modNat (assignments ext (fun _ (_ : Edge) => false)))

/-- At every positive machine word width the bit read by the routing ISA is its
ordinary Boolean value, with no modular truncation. -/
theorem Wiring.read_exterior_val (hw : 0 < w) (u v : Fin (R + 1)) (hd : u ≠ v)
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (ibase hbase starbase : ℕ)
    (m : Memory w) (physical : (G.processorFields u pin ext ibase hbase starbase).ContainsInput m)
    (pos : Fin (r * link)) :
    readings m (physicalBitAddress u.val (R + 1) (G.program.length + t) link v.val pos.val) =
      (ext (blockOf u v hd, pos.divNat, pos.modNat)).toNat := by
  rw [readings, G.read_exterior u v hd pin ext ibase hbase starbase m physical pos]
  change _ % 2 ^ w = _
  apply Nat.mod_eq_of_lt
  have htwo : 1 < 2 ^ w := Nat.one_lt_pow hw.ne' (by decide)
  cases ext (blockOf u v hd, pos.divNat, pos.modNat) with
  | false => exact Nat.two_pow_pos w
  | true => exact htwo

/-- Opposite team memories at the two ends of the same physical link contain
equal words, even with different scratch bases and subsequent scratch states. -/
theorem Wiring.read_exterior_swap (u v : Fin (R + 1)) (hd : u ≠ v) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (iu hu su iv hv sv : ℕ) (mu mv : Memory w)
    (pu : (G.processorFields u pin ext iu hu su).ContainsInput mu)
    (pv : (G.processorFields v pin ext iv hv sv).ContainsInput mv)
    (pos : Fin (r * link)) :
    mu (physicalBitAddress u.val (R + 1) (G.program.length + t) link v.val pos.val) =
      mv (physicalBitAddress v.val (R + 1) (G.program.length + t) link u.val pos.val) := by
  rw [G.read_exterior u v hd pin ext iu hu su mu pu pos,
    G.read_exterior v u hd.symm pin ext iv hv sv mv pv pos, blockOf_swap u v hd]

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalNativeUnit
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w : ℕ}

/-- Compose two actual read-only checks. The second starts in the registers returned
by the first and sees the same complete physical memory. -/
theorem NativeLinkCheck.seq {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {a b : Code} {s : Bank w} {m : Memory w} {ca cb : ℕ} {A B : Prop}
    (ha : NativeLinkCheck pub macros a s m ca A)
    (hb : ∀ t, NativeLinkCheck pub macros b t m cb B) :
    NativeLinkCheck pub macros (.seq a b) s m (ca+cb) (A ∧ B) := by
  constructor
  · rintro ⟨hA,hB⟩
    obtain ⟨fs,u,r,ct⟩ := ha.complete hA
    obtain ⟨gs,v,r',ct'⟩ := (hb u).complete hB
    exact ⟨_,v,r.seq r', (Transmission.cost_append fs gs).trans_le (Nat.add_le_add ct ct')⟩
  · intro es t mt r
    obtain ⟨u,mu,fs,gs,_,first,next⟩ := Runs.seq_iff.mp r
    obtain ⟨rfl,hA⟩ := ha.sound first
    obtain ⟨hm,hB⟩ := (hb u).sound next
    exact ⟨hm,hA,hB⟩

namespace Evaluator

open Pins

/-- The entire unit branch validates the incident link blocks and the advised H* test in
the actual RAM image, with a concrete tick budget and exact memory preservation. -/
theorem unit_check (f : BroadcastFrame) (L : Layout) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (image : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (frame : Frame L (readings pub) (readings m)) (hframe : readings pub 0 + 24 < 2^w)
    (ht : 0 < L.teams) (hs : L.stride < 2^w) (hc : L.count < 2^w)
    (pins : L.team = 0 → IdentityFits L w) :
    NativeLinkCheck pub macros unit s m (unitBudget f L) (UnitTest f L m) := by
  apply (unitLinks_check f pub macros s m image fit).seq
  intro t
  constructor
  · exact checkIdentityPins_run L pub macros m t frame hframe ht hs hc pins
  · intro fs u mu r
    exact ⟨(checkIdentityPins_effects L pub macros m t frame hframe ht hs hc pins r).1,
      (checkIdentityPins_iff L pub macros m t frame hframe ht hs hc pins).mp ⟨fs,u,mu,r⟩⟩

/-- The native selector on a saved zero tag has exactly the returns of the unit branch.
The selected evaluation code is arbitrary. -/
theorem select_zero_check (f : BroadcastFrame) (eval : Code) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) (stable : f.Stable (readings s))
    (zero : (m f.dst).val = 0) {b : ℕ} {ok : Prop}
    (h : NativeLinkCheck pub macros unit (Function.update s 10 (m f.dst)) m b ok) :
    NativeLinkCheck pub macros (select eval) s m (2+b) ok := by
  constructor
  · intro yes
    obtain ⟨es,t,r,ct⟩ := h.complete yes
    refine ⟨_,t,(select_iff f eval s m stable).mpr ⟨es,rfl, by simpa [zero] using r⟩,?_⟩
    change 1+(1+traceCost es) ≤ 2+b
    omega
  · intro es t mt r
    obtain ⟨fs,_,rr⟩ := (select_iff f eval s m stable).mp r
    simp only [zero, ite_true] at rr
    exact h.sound rr

end Evaluator
end RoutingISA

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

-- OAI.Computability.BorderVNP.DiagonalNativeBroadcastUnit
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM Pins
variable {w : ℕ}

private theorem copied_pinFrame (f : BroadcastFrame) (L : Layout) {pub : Arg → ℕ} {m : ℕ → ℕ}
    (fit : f.Fits w (pub 0)) (p : Frame L pub m) : Frame L pub (f.copied m f.header) := by
  have before (j : ℕ) (hj : j ≤ 24) : frameField pub (f.copied m f.header) j = frameField pub m j :=
    f.copied_before m _ _ (by have := fit.frame; omega)
  exact ⟨(before _ (by decide)).trans p.team,(before _ (by decide)).trans p.teams,
    (before _ (by decide)).trans p.processors,(before _ (by decide)).trans p.literal,
    (before _ (by decide)).trans p.link,(before _ (by decide)).trans p.ibase,
    (before _ (by decide)).trans p.hbase,(before _ (by decide)).trans p.width,
    (before _ (by decide)).trans p.starbase⟩

private theorem copied_unit_iff (f : BroadcastFrame) (L : Layout) {base : ℕ} (fit : f.Fits w base)
    (m mu : Memory w) (copied : readings mu = f.copied (readings m) f.header)
    (live : L.processors*L.stride ≤ f.dst) (room : L.width ≤ L.count)
    (apart : L.starbase+L.width ≤ f.dst ∨ f.dst+f.header ≤ L.starbase) :
    UnitTest f L mu ↔ UnitTest f L m := by
  have atAddr (v : ℕ) (hv : v < f.teams) (hd : v ≠ f.team) (j : ℕ) (hj : j < f.capacity) :
      readings mu (f.addr v j) = readings m (f.addr v j) := by
    rw [copied]
    exact f.copied_before _ _ _ ((f.addr_lt_input fit hv hd hj).trans_le (fit.input.trans
      (by have := fit.frame; omega)))
  have match_iff (i : ℕ) (hi : i < L.width) : pinMatch L mu i ↔ pinMatch L m i := by
    unfold pinMatch
    rw [←Fin.val_inj,←Fin.val_inj]
    change (readings mu _ = readings mu _) ↔ (readings m _ = readings m _)
    rw [copied, f.copied_before _ _ _ ((livePinAddress_lt L (hi.trans_le room)).trans_le live)]
    have preserved : f.copied (readings m) f.header (L.starbase+i) = readings m (L.starbase+i) := by
      unfold BroadcastFrame.copied
      split_ifs with h <;> first | rfl | omega
    rw [preserved]
  exact and_congr (forall_congr' fun v => forall_congr' fun hv => forall_congr' fun hd =>
    forall_congr' fun j => forall_congr' fun _ => forall_congr' fun hj => by rw [atAddr v hv hd j hj])
    (forall_congr' fun _ => forall_congr' fun i => forall_congr' fun hi => match_iff i hi)

private theorem agrees_of_unit (f : BroadcastFrame) {w base} (fit : f.Fits w base) {L : Layout} {m : Memory w}
    (yes : UnitTest f L m) : f.Agrees (readings m) := by
  intro v hv hd j hj
  have partner := f.partner_spec fit.three
  rw [yes.1 _ hv hd j (Nat.zero_le _) (hj.trans_le fit.cap),
    yes.1 _ partner.2 partner.1 j (Nat.zero_le _) (hj.trans_le fit.cap)]

/-- On the physical reference tag zero, the broadcast and full selector accept precisely
the original all-zero incident blocks and the original distinguished column. Both
tests use the actual input bank, and the only memory effect is the public header copy. -/
theorem broadcast_unit (f : BroadcastFrame) (L : Layout) (eval : Code)
    (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (image : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (bits : f.ReferenceBits (readings m)) (zero : readings m (f.addr f.partner 0) = 0)
    (frame : Frame L (readings pub) (readings m)) (hs : L.stride < 2^w) (hc : L.count < 2^w)
    (room : L.width ≤ L.count) (apart : L.starbase+L.width ≤ f.dst ∨ f.dst+f.header ≤ L.starbase)
    (pins : L.team = 0 → IdentityFits L w) :
    TestRun pub macros (.seq readBroadcast (select eval)) s m (f.readTicks+(2+unitBudget f L))
      (UnitTest f L m) (fun z => z.mem = f.copied (readings m) f.header) := by
  have ht : 0 < L.teams := by
    have e := frame.teams.symm.trans image.2.1
    rw [e]; exact (by have := fit.three; omega)
  have live : L.processors*L.stride ≤ f.dst := by
    have np := frame.processors.symm.trans image.2.2.1
    have nl := frame.literal.symm.trans image.2.2.2.1
    have nt := frame.teams.symm.trans image.2.1
    have nk := frame.link.symm.trans image.2.2.2.2.1
    have stride : L.stride = f.stride := by simp [Layout.stride,Layout.offset,BroadcastFrame.stride,nl,nt,nk]; omega
    rw [np,stride]
    exact fit.input.trans (by have := fit.frame; omega)
  have hf : readings pub 0 + 24 < 2^w := by have h := fit.frame; have ho := fit.out; change (pub 0).val + 24 < _; omega
  have bcast := readBroadcast_test f pub macros s m image fit bits
  have stage (t : Bank w) (mu : Memory w)
      (post : f.Stable (readings t) ∧ readings mu = f.copied (readings m) f.header) :
      TestRun pub macros (select eval) t mu (2+unitBudget f L) (UnitTest f L m)
        (fun z => z.mem = f.copied (readings m) f.header) := by
    have at0 : (mu f.dst).val = 0 := by
      change readings mu f.dst = _
      rw [post.2,←Nat.add_zero f.dst,f.copied_at _ fit.branch,zero]
    have check := unit_check f L pub macros (Function.update t 10 (mu f.dst)) mu
      (post.2 ▸ f.copied_image fit image _) fit (post.2 ▸ copied_pinFrame f L fit frame) hf ht hs hc pins
    have selected := select_zero_check f eval pub macros t mu post.1 at0 check
    have same := copied_unit_iff f L fit m mu post.2 live room apart
    constructor
    · intro yes
      obtain ⟨fs,z,r,cap⟩ := selected.complete (same.mpr yes)
      exact ⟨fs,z,mu,r,cap,post.2⟩
    · intro fs z mz r
      obtain ⟨rfl,test⟩ := selected.sound r
      exact ⟨same.mp test,post.2⟩
  have full := bcast.seq stage
  exact ⟨fun yes => full.complete ⟨agrees_of_unit f fit yes,yes⟩,
    fun r => ⟨(full.sound r).1.2,(full.sound r).2⟩⟩

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalNativeUnitWiring
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA RoutingISA.Pins RoutingISA.Evaluator
open scoped BigOperators Classical

variable {R r t d link inner n w : ℕ} {Edge : Type}

/-- All local tests refer to the same exterior wires and the same distinguished column. -/
theorem forall_localUnit (pin advised : Fin d → Bool) (ext : Exterior R r link → Bool) :
    (∀ u, LocalUnit u pin advised ext) ↔ ext = (fun _ => false) ∧ pin = advised := by
  constructor
  · intro h
    refine ⟨?_,(h 0).2 rfl⟩
    funext i
    obtain ⟨⟨⟨u,v⟩,lt⟩,a,b⟩ := i
    simpa only [blockOf, dite_eq_left lt] using (h u).1 v lt.ne a b
  · rintro ⟨rfl,rfl⟩ u
    exact ⟨fun _ _ _ _ => rfl,fun _ => rfl⟩

/-- Contracting the exact zero-one contributions over all exterior wires gives the
distinguished unit column, including the case of a zero-bit live pin. -/
theorem unit_column (pin advised : Fin d → Bool) :
    (∑ ext : Exterior R r link → Bool, ∏ u : Fin (R+1), if LocalUnit u pin advised ext then (1 : ℤ) else 0) =
      if pin = advised then 1 else 0 := by
  simp_rw [Fintype.prod_boole,forall_localUnit]
  by_cases eq : pin = advised <;> simp [eq,Finset.sum_ite_eq']

variable (G : Wiring R r t d link inner n Edge)

/-- On actual processor fields, the combined native unit test sees exactly the shared
incident wires and the advised pin. The two endpoint orders of a block share its bits. -/
theorem Wiring.unitTest_iff (u : Fin (R+1)) (pin advised : Fin d → Bool) (ext : Exterior R r link → Bool)
    (header dst ibase hbase starbase : ℕ) (m : Memory w)
    (physical : (G.processorFields u pin ext ibase hbase starbase).ContainsInput m)
    (reference : ∀ i : Fin d, m (starbase+i.val) = TeamTapeInputEmit.word w (advised i).toNat)
    (hw : 0 < w) (room : d ≤ r*(G.program.length+t)) :
    UnitTest (G.transferFrame u header dst) (G.pinLayout u ibase hbase starbase) m ↔ LocalUnit u pin advised ext := by
  refine and_congr ?_ (G.identityMatches_iff u pin advised ext ibase hbase starbase m physical reference
    (Nat.one_lt_pow hw.ne' (by decide)) room)
  let f := G.transferFrame u header dst
  have read (v : Fin (R+1)) (hd : u ≠ v) (pos : Fin (r*link)) :
      readings m (f.addr v pos.val) = (ext (blockOf u v hd,finProdFinEquiv.symm pos)).toNat :=
    G.read_exterior_val hw u v hd pin ext ibase hbase starbase m physical pos
  constructor
  · intro zero v hd a b
    let pos := finProdFinEquiv (a,b)
    have cap : pos.val < f.capacity := by simp [f,Wiring.transferFrame,BroadcastFrame.capacity,Nat.mul_comm]
    have z := zero v.val v.isLt (fun e => hd (Fin.ext e.symm)) pos.val (Nat.zero_le _) cap
    change readings m (f.addr v pos.val) = 0 at z
    rw [read v hd pos,show finProdFinEquiv.symm pos = (a,b) from finProdFinEquiv.symm_apply_apply _] at z
    cases h : ext (blockOf u v hd,a,b) <;> simp_all
  · intro zero v hv hd j _ hj
    let v' : Fin (R+1) := ⟨v,hv⟩
    have ne : u ≠ v' := fun eq => hd (congrArg Fin.val eq.symm)
    let pos : Fin (r*link) := ⟨j,by simpa [Wiring.transferFrame,BroadcastFrame.capacity,Nat.mul_comm] using hj⟩
    change readings m (f.addr v' pos.val) = 0
    rw [read v' ne pos,show ext (blockOf u v' ne,finProdFinEquiv.symm pos) = false from zero _ ne _ _]
    rfl

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionInputEntry
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP UniversalMachine BurstRAM RAMSerialization RAMTape TeamTapeInput

/-- Enumerating a site's startup tail gives the precise public parameters and advice bytes. -/
theorem ofFn_entryTail {a : ℕ} (w n start H : ℕ) (free : Fin a → Bool) :
    List.ofFn (entryTail w n start H free) = Entry.setupBits w n start H ++ List.ofFn free := by
  apply List.ext_getElem
  · rw [List.length_ofFn,List.length_append,length_setupBits,List.length_ofFn]
  · intros; simp [entryTail]

variable {R r a inner : ℕ} {Edge : Type}

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalNativeValue
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP BurstRAM TeamContraction
open scoped BigOperators

variable {w : ℕ} (c : Code) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w)

/-- Passing from returning traces with a final state to accepting traces preserves
the exact integer sum. -/
theorem nativeAccepts_eq_return_sum (hc : c.withoutAccept = true)
    [Fintype (Returns c pub mac s m)] [Fintype (NativeAccepts c pub mac s m)] :
    (∑ z : NativeAccepts c pub mac s m, pathWeight z.val.2) =
      ∑ x : Returns c pub mac s m, pathWeight x.val.1 := by
  rw [← (returnAcceptEquiv c pub mac s m hc).sum_comp (fun z => pathWeight z.val.2)]
  rfl

variable {L : Pins.Layout} (fields : Pins.ProcessorFields L)

variable (ticks burst clock : ℕ)

variable (hc : c.withoutAccept = true)
    (budget : ∀ x : Returns c pub mac s (processorMemory fields w), Within ticks burst clock x.val.1)

include hc budget

/-- The actual charged native value equals the unrestricted signed sum over accepting
traces on the very same physical processor input. -/
theorem nativeValue_eq_accept_sum [Fintype (NativeAccepts c pub mac s (processorMemory fields w))] :
    nativeValue (processorMachine c pub mac s fields) ticks burst clock =
      ∑ z : NativeAccepts c pub mac s (processorMemory fields w), pathWeight z.val.2 := by
  classical
  unfold nativeValue
  let := Fintype.ofFinite (NativePath (processorMachine c pub mac s fields) ticks burst clock)
  exact ((acceptNativePathEquiv c pub mac s fields ticks burst clock hc budget).sum_comp
    (fun z => pathWeight z.val)).symm

/-- The charged machine value is the signed sum of structured returns with their
true chronological trace, post-registers and post-memory. -/
theorem nativeValue_eq_return_sum [Fintype (Returns c pub mac s (processorMemory fields w))] :
    nativeValue (processorMachine c pub mac s fields) ticks burst clock =
      ∑ x : Returns c pub mac s (processorMemory fields w), pathWeight x.val.1 := by
  let := Fintype.ofEquiv _ (returnAcceptEquiv c pub mac s (processorMemory fields w) hc)
  exact (nativeValue_eq_accept_sum c pub mac s fields ticks burst clock hc budget).trans
    (nativeAccepts_eq_return_sum c pub mac s _ hc)

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalResidueRAMSources
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP VPVNP.BurstRAM RoutingISA ResidueEntryInput

variable {h pin tally w : ℕ} {J : Type*} [Fintype J]

private theorem bits_at (m : Memory w) (p : ℕ) (bs : List Bool)
    (h : ∀ i : Fin bs.length, (m (p+i.val)).val = (bs[i.val]).toNat) :
    DiagonalTallyBits.BitsAt m p bs := by
  induction bs generalizing p with
  | nil => trivial
  | cons b bs ih =>
    exact ⟨h ⟨0,by simp⟩,ih (p+1) (fun i => by
      have h' := h ⟨i.val+1,by simp⟩
      simpa [Nat.add_assoc,Nat.add_comm 1] using h')⟩

/-- The packing contract follows from the actual chronological binary words
in the dense array, including at a word boundary. -/
theorem wordsAt_of_flat (m : Memory w) (p : ℕ) (xs : List (List Bool))
    (h : ∀ i : Fin xs.flatten.length, (m (p+i.val)).val = (xs.flatten[i.val]).toNat) :
    DiagonalTallyBits.WordsAt m p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons b bs ih =>
    refine ⟨bits_at m p b ?_,ih (p+b.length) ?_⟩
    · intro i
      have hb := h ⟨i.val,by simp; omega⟩
      simpa [List.getElem_append_left i.isLt] using hb
    · intro i
      have hb := h ⟨b.length+i.val,by simp only [List.flatten_cons,List.length_append]; omega⟩
      simpa [Nat.add_assoc,List.getElem_append_right] using hb

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISAExtendedFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.ExtendedFrame

open VPVNP VPVNP.BurstRAM
open DiagonalTallyBits

private theorem readFrame_safe {w : ℕ} (d : Reg) (f : Word 8) (pub : Arg → ℕ) (mem : ℕ → ℕ)
    (s : Reg → ℕ) :
    (readFrame d 62 63 f).safeReadOnly w pub mem s ↔ pub 0+f.val < 2^w := by
  simp (config := {decide:=true}) [readFrame,Code.block,Code.safeReadOnly,Code.evalNat,addressOpFits]
  omega

private theorem setup_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (dense entryWords : ℕ)
    (loaded : Loaded (readings pub) (readings m) dense entryWords w)
    (fit : Fits w (pub 0).val dense entryWords) :
    ∃ es t, Runs pub mac setup s m es t m ∧ traceCost es ≤ setup.slots ∧
      readings t 50 = dense+entryWords*w ∧ readings t 53 = (pub 0).val+31 ∧
      readings t 51 = 81 ∧ readings t 52 = w ∧ readings t 63 = 1 := by
  obtain ⟨h28,h29,h30⟩ := loaded
  have bound : readings pub 0+112 < 2^w := fit.frameBound
  have source := fit.inputBound
  have hw : w ≠ 0 := by rintro rfl; simp at bound
  have safe : setup.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide:=true}) [setup,Code.block,Code.safeReadOnly,Code.evalNat,readFrame_safe,
      readFrameFixed,addressOp,addressOpFits,h28,h29,h30]
    omega
  obtain ⟨es,t,run,cost,he⟩ := setup.runReadOnly pub mac m s safe
  refine ⟨es,t,run,cost,?_⟩
  rw [he]
  simp (config := {decide:=true}) [setup,Code.block,Code.evalNat,readFrameFixed,addressOp,h28,h29,h30,readings]

/-- Every addressed frame word receives its own decoded field. -/
theorem installed_at {w : ℕ} (m : Memory w) (frame : ℕ) (fields : Fin 81 → Word w)
    (i : Fin 81) : installed m frame fields (frame+31+i.val) = fields i := by
  have all := DiagonalResidueRAM.words_after_pack m (frame+31) (List.ofFn fields)
  exact (all ⟨i.val,by simpa only [List.length_ofFn] using i.isLt⟩).trans (by simp only [List.getElem_ofFn])

/-- All addresses outside the new frame preserve their former contents. -/
theorem installed_outside {w : ℕ} (m : Memory w) (frame : ℕ) (fields : Fin 81 → Word w)
    (a : ℕ) (h : a < frame+31 ∨ frame+112 ≤ a) : installed m frame fields a = m a :=
  outputMemory_outside m _ a _ (by simpa [Nat.add_assoc] using h)

/-- Actual native instructions install all 81 scalar fields, preserve the
other words, spend O(w) ticks and take no private guesses or negative signs. -/
theorem install_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (dense entryWords : ℕ) (fields : Fin 81 → Word w)
    (loaded : Loaded (readings pub) (readings m) dense entryWords w)
    (fit : Fits w (pub 0).val dense entryWords)
    (input : WordsAt m (dense+entryWords*w) ((List.ofFn fields).map BurstRAM.wordBits)) :
    ∃ es t, Runs pub mac install s m es t (installed m (pub 0).val fields) ∧
      traceCost es ≤ setup.slots+8*81*(w+1)+8 ∧ ∀ e ∈ es, e.choices = [] ∧ e.sign = .plus := by
  obtain ⟨fs,t,first,cost,h50,h53,h51,h52,h63⟩ := setup_run pub mac s m dense entryWords loaded fit
  let xs := (List.ofFn fields).map BurstRAM.wordBits
  have length : xs.length = 81 := by simp [xs]
  have wordLengths : ∀ b ∈ xs, b.length = w := by
    intro b hb
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hb
    simp [BurstRAM.wordBits]
  obtain ⟨gs,z,last,trace,_,_,_⟩ := pack_runs pub mac t m xs h50 h53 (h51.trans length.symm) h52
    h63 le_rfl wordLengths (by rw [length]; exact fit.inputBound)
    (by rw [length]; exact fit.frameBound) (Or.inr (by rw [length]; have := fit.separate; omega)) input
  let run : Runs pub mac install s m (fs++gs) z (installed m (pub 0).val fields) := first.seq last
  refine ⟨_,z,run,?_,run.unsigned_events (by decide)⟩
  have len := last.deterministic_cost (by decide)
  have bound := ticks_le 81 w
  have ct := trace.1
  rw [length] at ct
  change RAMBuckets.cost _ (fs++gs) ≤ _
  rw [RAMBuckets.cost_append]
  change traceCost fs + traceCost gs ≤ _
  omega

end RoutingISA.ExtendedFrame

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

-- OAI.Computability.BorderVNP.TransmissionSiteLiteral
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM TeamTapeHandoff
open Wires

variable {k reg w r : ℕ}

/-- The fixed literal position contains the chosen advice bit even when the site
omits one or both of the optional metadata fields. -/
theorem payload_advice {a : ℕ} (pub : Fin k → Word w) (H limit burst : Word w) (start : Frame w reg)
    (j : Fin r) (e n : ℕ) (advice : Bool) (free : Fin a → Bool) :
    (payload pub H limit burst start j e n advice free)[prefixCapacity r k reg w n]? = some advice := by
  let pref := sitePrefix pub H limit burst start j e n
  let cap := prefixCapacity r k reg w n
  have hl : (pref ++ List.replicate (cap-pref.length) false).length = cap := by
    have h := sitePrefix_length_le pub H limit burst start j e n
    simp [cap,pref]; omega
  change (((pref ++ List.replicate (cap-pref.length) false) ++ [advice]) ++ List.ofFn free)[cap]? = _
  rw [List.append_assoc, List.getElem?_append_right hl.le, hl, Nat.sub_self]
  rfl

/-- Reading the pinned site-specific fields as one finite bit array recovers their original order. -/
theorem ofFn_payloadBits {a : ℕ} (pub : Fin k → Word w) (H limit burst : Word w) (start : Frame w reg)
    (j : Fin r) (e n : ℕ) (advice : Bool) (free : Fin a → Bool) :
    List.ofFn (payloadBits pub H limit burst start j e n advice free) =
      payload pub H limit burst start j e n advice free := by
  apply List.ext_getElem
  · rw [List.length_ofFn, payload_length]
  · intros; simp [payloadBits]

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionSiteAdvice
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM UniversalMachine TeamTapeHandoff RoutingISA RoutingISA.Pins

variable {p reg k routines m g R r w a : ℕ} {Q Γ : Type} [Fintype Q]
variable (physical : VPVNP.UniversalMachine.Program)
variable (P : TeamOpcode.Program p reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ m g)
variable (S : SiteData R r reg k w a)

/-- The actual word loaded from the common literal offset encodes this processor's chosen
advice bit, including at the first owner and at sites with a second virtual block. -/
theorem literal_adviceWith (d link n e : ℕ) (fit : fitsWith physical reg k r w a R link n e) (u : Fin (R+1)) (j : Fin r)
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (ibase hbase starbase : ℕ) :
    let G := wiringWith physical P S d link n e fit
    let F := G.processorFields u pin ext ibase hbase starbase
    TeamTapeInputEmit.headerWord w (F.literal j) (adviceOffsetWith physical r k reg w n) =
      TeamTapeInputEmit.word w (S.advice u j).toNat := by
  intro G F
  let pr := physical
  let stride := entryStride pr (w+1) n (prefixCapacity r k reg w n+1+a) R link
  let interior := Wires.innerWidth r reg w e (w+1)
  let first := programPrefix pr ++ TeamTapeInput.parameters (TeamTapeInput.digits n stride)
    (TeamTapeInput.digits n interior) ++ TeamTapeInput.Entry.setupBits (w+1) n (j.val*stride) (2^e)
  let last := payload (S.publicWords u) S.block S.limit S.burst
    (S.start P u) j e n (S.advice u j) (S.free u j)
  have split : F.literal j = first ++ last := by
    change programPrefix pr ++ List.ofFn (cutTail n stride interior
      (entryTail (w+1) n (j.val*stride) (2^e) (S.siteBits P n e u j))) = _
    rw [ofFn_cutTail,ofFn_entryTail,SiteData.siteBits,ofFn_payloadBits]
    simp only [first,last,List.append_assoc]
  have length : adviceOffsetWith physical r k reg w n = first.length + prefixCapacity r k reg w n := by
    simp [first,adviceOffsetWith,pr,cutWidth,length_setupBits,TeamTapeInput.length_parameters,Nat.add_assoc]
  have bit : last[prefixCapacity r k reg w n]? = some (S.advice u j) := payload_advice ..
  simp only [TeamTapeInputEmit.headerWord, split, length, List.getElem?_append_right (by omega :
    first.length ≤ first.length+prefixCapacity r k reg w n), Nat.add_sub_cancel_left,bit,Option.getD_some]

/-- After the real native gather, all addressed words of the copied packet have the
actual assigned literal bits; outside the packet the original memory is retained. -/
theorem gather_adviceWith (d link n e : ℕ) (fit : fitsWith physical reg k r w a R link n e) (u : Fin (R+1))
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (ibase hbase starbase : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (mem : Memory w)
    (f : BroadcastFrame) (A : AdviceLayout) :
    let G := wiringWith physical P S d link n e fit
    let L := G.pinLayout u ibase hbase starbase
    let F := G.processorFields u pin ext ibase hbase starbase
    f.At (readings pub) (readings mem) → Frame L (readings pub) (readings mem) → F.ContainsInput mem →
    A.At (readings pub) (readings mem) → f.Fits w (pub 0).val → A.Fits f w (pub 0).val →
    A.offset = adviceOffsetWith physical r k reg w n →
    TestRun pub mac readLiteralAdvice s mem (literalAdviceSetup.slots+A.count*(literalAdviceBit.slots+1)+1)
      True (fun z => z.mem = A.copied f (readings mem) A.count ∧
        ∀ i : Fin r, i.val < A.count → z.mem (A.dst+i.val) = (TeamTapeInputEmit.word w (S.advice u i).toNat).val) := by
  intro G L F broadcast pins input «fields» frameRoom room off
  have lit : f.literal = L.literal := broadcast.2.2.2.1.symm.trans pins.literal
  have literal : A.offset < L.literal := lit ▸ room.literal
  have result := readLiteralAdvice_processorFields mac s F broadcast pins input «fields» frameRoom room
  apply result.mono le_rfl Iff.rfl
  rintro z ⟨image,_,copied⟩
  refine ⟨image, fun i hi => ?_⟩
  let j : Fin L.literal := ⟨A.offset,literal⟩
  have loaded := copied i hi j rfl
  have bit := literal_adviceWith physical P S d link n e fit u i pin ext ibase hbase starbase
  change z.mem (A.dst+i.val) = (TeamTapeInputEmit.headerWord w (F.literal i) A.offset).val at loaded
  rw [off] at loaded
  exact loaded.trans (congrArg Fin.val bit)

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalNativeUnitStartup
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP BurstRAM TeamContraction Pins

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- An actual completed startup followed by the physical broadcast and unit test has
the indicated bounded successful run exactly on that test. -/
theorem startup_unit_test (f : BroadcastFrame) (L : Layout) (eval : Code)
    {s m fs a ma} (startRun : Runs pub mac unitStartup s m fs a ma) {ct : ℕ} (cost : traceCost fs ≤ ct)
    (image : f.At (readings pub) (readings ma)) (fit : f.Fits w (pub 0).val)
    (bits : f.ReferenceBits (readings ma)) (zero : readings ma (f.addr f.partner 0) = 0)
    (frame : Frame L (readings pub) (readings ma)) (hs : L.stride < 2^w) (hc : L.count < 2^w)
    (room : L.width ≤ L.count) (apart : L.starbase+L.width ≤ f.dst ∨ f.dst+f.header ≤ L.starbase)
    (pins : L.team = 0 → IdentityFits L w) :
    TestRun pub mac (withStartup eval) s m (ct+(f.readTicks+(2+unitBudget f L)))
      (UnitTest f L ma) (fun z => z.mem = f.copied (readings ma) f.header) := by
  have tail := broadcast_unit f L eval pub mac a ma image fit bits zero frame hs hc room apart pins
  constructor
  · intro ok
    obtain ⟨gs,z,mz,body,bc,image'⟩ := tail.complete ok
    exact ⟨fs++gs,z,mz,linked_iff.mpr (startRun.seq body),
      (Transmission.cost_append fs gs).trans_le (Nat.add_le_add cost bc),image'⟩
  · intro es z mz r
    obtain ⟨t,mt,_,_,_,start,body⟩ := Runs.seq_iff.mp (linked_iff.mp r)
    obtain ⟨_,rfl,rfl⟩ := start.unique_of_deterministic (by decide) startRun
    exact tail.sound body

/-- For the zero reference tag the complete assembled table has exactly the same
returns as replacing its unused evaluation branch by the unit check. -/
theorem startup_zero_runs_iff (f : BroadcastFrame) (eval : Code)
    {s m fs a ma} (startRun : Runs pub mac unitStartup s m fs a ma)
    (image : f.At (readings pub) (readings ma)) (fit : f.Fits w (pub 0).val)
    (bits : f.ReferenceBits (readings ma)) (zero : readings ma (f.addr f.partner 0) = 0)
    {es z mz} :
    Runs pub mac (withStartup eval) s m es z mz ↔ Runs pub mac (withStartup unit) s m es z mz := by
  have pass (e e' : Code) (run : Runs pub mac (withStartup e) s m es z mz) :
      Runs pub mac (withStartup e') s m es z mz := by
    obtain ⟨t,mt,xs,ys,joined,first,tail⟩ := Runs.seq_iff.mp (linked_iff.mp run)
    obtain ⟨_,ht,hm⟩ := first.unique_of_deterministic (by decide) startRun
    subst t
    subst mt
    obtain ⟨u,mu,bs,qs,tails,bc,branch⟩ := Runs.seq_iff.mp tail
    obtain ⟨_,stable,copy⟩ := (readBroadcast_test f pub mac a ma image fit bits).sound bc
    have at0 : (mu f.dst).val = 0 := by
      change readings mu f.dst = _
      change readings mu = f.copied (readings ma) f.header at copy
      rw [copy,←Nat.add_zero f.dst,f.copied_at _ fit.branch,zero]
    obtain ⟨gs,eq,inside⟩ := (select_iff f e u mu stable).mp branch
    have same : Runs pub mac (select e') u mu qs z mz :=
      (select_iff f e' u mu stable).mpr ⟨gs,eq,by simpa only [at0,ite_true] using inside⟩
    exact linked_iff.mpr (Runs.seq_iff.mpr ⟨_,_,xs,ys,joined,first,
      Runs.seq_iff.mpr ⟨_,_,bs,qs,tails,bc,same⟩⟩)
  exact ⟨pass eval unit,pass unit eval⟩

/-- Every accepting trace of the zero-tag unit path obeys the genuine native cutoffs:
the proved tick bound, no external bursts, and zero private choice bits. Its integer
weight is one. -/
theorem startup_unit_effects (eval : Code) {s m ct} {ok : Prop} {P : NatState → Prop}
    (test : TestRun pub mac (withStartup eval) s m ct ok P)
    (zero : ∀ {es z mz}, Runs pub mac (withStartup eval) s m es z mz →
      Runs pub mac (withStartup unit) s m es z mz)
    (x : Returns (withStartup eval) pub mac s m) : Within ct 0 0 x.val.1 ∧ pathWeight x.val.1 = 1 := by
  have r := zero x.property
  obtain ⟨ys,t,mt,run,cap,_⟩ := test.complete (test.sound x.property).1
  have same := (r.unique_of_deterministic (by decide) (zero run)).1
  have unsigned := r.unsigned_events (by decide)
  refine ⟨⟨same ▸ cap,fun e he => ?_,fun e he => ?_⟩,positiveWeight (fun e he => (unsigned e he).2)⟩
  · exact (noBurst (r.deterministic_cost (by decide)) e he).le
  · rw [(unsigned e he).1]; rfl

/-- With a genuine zero-tag dispatch, the signed charged machine value on its actual
processor-header initialization is the zero-one indicator of its complete test. -/
theorem startup_unit_nativeValue {L : Layout} (fields : ProcessorFields L) (eval : Code)
    (hc : eval.withoutAccept = true) (s : Bank w) {ct ticks burst clock : ℕ} (tickFit : ct ≤ ticks) {ok : Prop} [Decidable ok]
    {P : NatState → Prop}
    (test : TestRun pub mac (withStartup eval) s (processorMemory fields w) ct ok P)
    (zero : ∀ {es z mz}, Runs pub mac (withStartup eval) s (processorMemory fields w) es z mz →
      Runs pub mac (withStartup unit) s (processorMemory fields w) es z mz) :
    nativeValue (processorMachine (withStartup eval) pub mac s fields) ticks burst clock =
      if ok then 1 else 0 := by
  let T := Returns (withStartup eval) pub mac s (processorMemory fields w)
  have lim (x : T) : Within ticks burst clock x.val.1 := by
    have h := (startup_unit_effects eval test zero x).1
    exact ⟨h.cost.trans tickFit,fun e he => (h.length e he).trans (Nat.zero_le _),
      fun e he => (h.choices e he).trans (Nat.zero_le _)⟩
  have sub : Subsingleton T := by
    constructor
    intro x y
    obtain ⟨he,ht,hm⟩ := (zero x.property).unique_of_deterministic (by decide) (zero y.property)
    exact Subtype.ext (Prod.ext he (Prod.ext ht hm))
  let := Fintype.ofFinite T
  rw [nativeValue_eq_return_sum (withStartup eval) pub mac s fields ticks burst clock (withoutAccept hc) lim]
  change (∑ x : T, pathWeight x.val.1) = _
  simp only [(fun x : T => (startup_unit_effects eval test zero x).2),
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  by_cases yes : ok
  · obtain ⟨es,t,mt,r,_,_⟩ := test.complete yes
    let : Unique T := ⟨⟨⟨(es,t,mt),r⟩⟩,fun _ => Subsingleton.elim _ _⟩
    simp [yes,Fintype.card_unique]
  · have : IsEmpty T := ⟨fun x => yes (test.sound x.property).1⟩
    simp [yes]

end RoutingISA.Evaluator

namespace TeamContraction

open VPVNP BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator
open scoped Classical

variable {w R r t d link inner n : ℕ} {Edge : Type}
    (G : Wiring R r t d link inner n Edge) (u : Fin (R+1)) (pin advised : Fin d → Bool)
    (ext : Exterior R r link → Bool) (header dst ibase hbase starbase : ℕ)

/-- On a genuine wired processor input whose reference branch tag is zero, a returning
concrete startup that installed H* and retained the input and frame suffices to compute
the charged value of the complete table. The surviving path tests every incident wire and
the true secondary pin. All counts are at the indicated physical word and clock widths. -/
theorem Wiring.startup_unit_value (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (eval : Code) (fallsThrough : eval.withoutAccept = true) (ct ticks burst clock : ℕ) :
    let f := G.transferFrame u header dst
    let L := G.pinLayout u ibase hbase starbase
    let F := G.processorFields u pin ext ibase hbase starbase
    let initial := processorMemory F w
    ∀ {es a ma}, Runs pub mac unitStartup s initial es a ma → traceCost es ≤ ct →
      F.ContainsInput ma → (∀ i : Fin d, ma (starbase+i.val) = TeamTapeInputEmit.word w (advised i).toNat) →
      f.At (readings pub) (readings ma) → Frame L (readings pub) (readings ma) → f.Fits w (pub 0).val →
      readings initial (f.addr f.partner 0) = 0 → L.stride < 2^w → L.count < 2^w → L.width ≤ L.count →
      (L.starbase+L.width ≤ f.dst ∨ f.dst+f.header ≤ L.starbase) → (L.team = 0 → IdentityFits L w) →
      ct+(f.readTicks+(2+unitBudget f L)) ≤ ticks →
      nativeValue (processorMachine (withStartup eval) pub mac s F) ticks burst clock =
        if LocalUnit u pin advised ext then 1 else 0 := by
  intro f L F initial es a ma startRun cost physical reference image frame fit initZero hs hc room apart pins tickFit
  have hw : 0 < w := by by_contra! hz; obtain rfl := Nat.eq_zero_of_le_zero hz; have := fit.frame; have := fit.out; simp at *; omega
  have partner := f.partner_spec fit.three
  let v : Fin (R+1) := ⟨f.partner,partner.2⟩
  have ne : u ≠ v := fun eq => partner.1 (congrArg Fin.val eq.symm)
  have bits : f.ReferenceBits (readings ma) := by
    intro j hj
    have cap := hj.trans_le fit.cap
    let pos : Fin (r*link) := ⟨j,by simpa [f,Wiring.transferFrame,BroadcastFrame.capacity,Nat.mul_comm] using cap⟩
    exact (G.read_exterior_val hw u v ne pin ext ibase hbase starbase ma physical pos).trans_lt (Bool.toNat_lt _)
  have zero : readings ma (f.addr f.partner 0) = 0 := by
    have hi := f.addr_lt_input fit partner.2 partner.1 (fit.branch.trans_le fit.cap)
    have lt : f.addr f.partner 0 < F.header.length := by
      rw [F.header_length]
      simpa [f,F,Wiring.transferFrame,Wiring.pinLayout,Layout.stride,Layout.offset,BroadcastFrame.stride,
        Nat.two_mul,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hi
    exact (congrArg Fin.val ((physical _ lt).trans ((F.containsInput_initial w) _ lt).symm)).trans initZero
  have check := startup_unit_test f L eval startRun cost image fit bits zero frame hs hc room apart pins
  have logical := check.mono le_rfl (G.unitTest_iff u pin advised ext header dst ibase hbase starbase
    ma physical reference hw room) (fun _ h => h)
  exact startup_unit_nativeValue F eval fallsThrough s tickFit logical
    (fun run => (startup_zero_runs_iff f eval startRun image fit bits zero).mp run)

end TeamContraction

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

/-- Reading the addressed advice bit in the reference field returns its genuine index bit. -/
theorem ReferencePacket.reference_at (p : ReferencePacket w d) (i : Fin d) :
    p.bits[p.offset+i.val]? = some (p.reference i) := by
  rw [ReferencePacket.bits,List.getElem?_append_right (by rw [packetPrefix_length]; omega),
    packetPrefix_length,Nat.add_sub_cancel_left]
  simp

variable {pc reg k routines m g R r a : ℕ} {Q Γ : Type} [Fintype Q]
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ m g)
variable (S : SiteData R r reg k w a)

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionPacketWords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA

variable {w d : ℕ}

private theorem word_window {w : ℕ} (mem : Memory w) (base : ℕ)
    (before after : List Bool) (xs : List (List Bool))
    (bits : ∀ j < (before ++ xs.flatten ++ after).length, (mem (base+j)).val =
      ((before ++ xs.flatten ++ after)[j]?.getD false).toNat) :
    DiagonalTallyBits.WordsAt mem (base+before.length) xs := by
  apply DiagonalResidueRAM.wordsAt_of_flat
  intro j
  have hj := j.isLt
  have mid : before.length+j.val < (before ++ xs.flatten).length := by
    simp only [List.length_append]
    omega
  have lt : before.length+j.val < (before ++ xs.flatten ++ after).length := by
    simp only [List.length_append] at mid ⊢
    omega
  have h := bits _ lt
  rw [List.getElem?_append_left mid, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_eq_getElem hj, Option.getD_some, ← Nat.add_assoc] at h
  exact h

/-- The contiguous literal packet supplies the exact two decoded word banks and
the trailing reference index, all at their native addresses. -/
theorem ReferencePacket.word_banks (packet : ReferencePacket w d) (mem : Memory w) (dense : ℕ)
    (bitAt : ∀ i < packet.bits.length, (mem (dense+i)).val = (packet.bits[i]?.getD false).toNat) :
    DiagonalTallyBits.WordsAt mem dense (packet.entry.map wordBits) ∧
      DiagonalTallyBits.WordsAt mem (dense+packet.entry.length*w) ((List.ofFn packet.extension).map wordBits) ∧
      ∀ i : Fin d, (mem (dense+packet.offset+i.val)).val = (packet.reference i).toNat := by
  let front := (packet.entry.map wordBits).flatten
  let extension := (List.ofFn packet.extension).map wordBits
  have hfront : front.length = packet.entry.length*w := by
    change (packet.entry.flatMap wordBits).length = _
    simp [List.length_flatMap]
  have split : packet.bits = front ++ extension.flatten ++ List.ofFn packet.reference := by
    simp [ReferencePacket.bits,front,extension,List.flatMap_def]
  constructor
  · have h := word_window mem dense [] (extension.flatten ++ List.ofFn packet.reference) (packet.entry.map wordBits)
    apply (Nat.add_zero dense) ▸ h
    change ∀ i < ([] ++ front ++ (extension.flatten ++ List.ofFn packet.reference)).length, _
    simpa only [List.nil_append,List.append_assoc,split] using bitAt
  constructor
  · rw [← hfront]
    apply word_window mem dense front (List.ofFn packet.reference) extension
    simpa only [split] using bitAt
  · intro i
    have hi : packet.offset+i.val < packet.bits.length := by rw [packet.bits_length]; omega
    have h := bitAt _ hi
    simpa only [packet.reference_at i,Option.getD_some,Nat.add_assoc] using h

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionPacketFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins

/-- The entire joint startup frame is preserved by agreement on its first 31 cells. -/
theorem PacketFrame.congr {L : Layout} {f : BroadcastFrame} {A : AdviceLayout} {words w : ℕ}
    {pub pub' : Arg → ℕ} {mem mem' : ℕ → ℕ}
    (h : PacketFrame L f A words w pub mem)
    (eq : ∀ i < 31, frameField pub' mem' i = frameField pub mem i) :
    PacketFrame L f A words w pub' mem' := by
  constructor
  · simpa only [BroadcastFrame.At, eq _ (by decide : 0 < 31), eq _ (by decide : 1 < 31),
      eq _ (by decide : 2 < 31), eq _ (by decide : 3 < 31), eq _ (by decide : 4 < 31),
      eq _ (by decide : 5 < 31), eq _ (by decide : 25 < 31)] using h.broadcast
  · obtain ⟨t,ts,p,l,k,ib,hb,width,star⟩ := h.pins
    constructor <;> rw [eq _ (by decide)] <;> assumption
  · simpa only [AdviceLayout.At,eq _ (by decide : 26 < 31),eq _ (by decide : 27 < 31),
      eq _ (by decide : 28 < 31)] using h.advice
  · simpa only [ExtendedFrame.Loaded,eq _ (by decide : 28 < 31),eq _ (by decide : 29 < 31),
      eq _ (by decide : 30 < 31)] using h.extension

/-- Each installed ordinary field is the actual next public scalar operand. -/
theorem boot_field {w : ℕ} (pub : Arg → Word w) (mem : Memory w) (i : ℕ) (hi : i < 31) :
    frameField (readings pub) (readings (bootMemory pub mem 31)) i =
      frameField (fun _ => 0) (operand pub) i := by
  have word : bootMemory pub mem 31 ((pub 0).val+i) = pub (Fin.ofNat 32 (i+1)) := by
    unfold bootMemory
    split
    · apply congrArg pub
      apply Fin.ext
      simp only [Fin.val_ofNat, Nat.add_sub_cancel_left, Nat.mod_eq_of_lt (by omega : i+1 < 32)]
    · rename_i h
      exact False.elim (h (by omega))
  simpa only [frameField, Nat.zero_add, operand, readings] using congrArg Fin.val word

/-- The shared stride and number of input sites agree in the broadcast and pin layouts. -/
theorem PacketFrame.input_extent {L : Layout} {f : BroadcastFrame} {A : AdviceLayout}
    {words w : ℕ} {pub : Arg → ℕ} {mem : ℕ → ℕ} (h : PacketFrame L f A words w pub mem) :
    L.processors * L.stride = f.processors * f.stride := by
  obtain ⟨_,ts,p,l,k,_,_⟩ := h.broadcast
  rw [← h.pins.processors,p,Layout.stride,Layout.offset,← h.pins.literal,l,←h.pins.teams,ts,←h.pins.link,k,
    BroadcastFrame.stride]
  congr 1
  omega

end TeamContraction.ProcessorSlots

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

-- OAI.Computability.BorderVNP.DiagonalNativeBudgetValue
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP BurstRAM TeamContraction Pins
open scoped BigOperators Classical

variable {w : ℕ}

/-- Removing startup and common-tag dispatch from the fully charged initialized machine
leaves precisely the selected body's signed value at the remaining instruction budget. -/
theorem startup_selected_value (f : BroadcastFrame) (eval : Code) {pub : Arg → Word w}
    {mac : TeamOpcode.Macros w 8} {L : Layout} (fields : ProcessorFields L) (s : Bank w)
    {pre u mu hs b mb} (start : Runs pub mac unitStartup s (processorMemory fields w) pre u mu)
    (header : Runs pub mac readBroadcast u mu hs b mb) (stable : f.Stable (readings b))
    (he : eval.withoutAccept = true) (ticks burst clock : ℕ) (fit : pre.length+hs.length+2 ≤ ticks) :
    nativeValue (processorMachine (withStartup eval) pub mac s fields) ticks burst clock =
      boundedValue (selected f eval mb) pub mac (Function.update b 10 (mb f.dst)) mb
        (ticks-(pre.length+hs.length+2)) burst clock := by
  let := Fintype.ofFinite (BoundedReturns (selected f eval mb) pub mac (Function.update b 10 (mb f.dst)) mb
    (ticks-(pre.length+hs.length+2)) burst clock)
  let := Fintype.ofFinite (NativePath (processorMachine (withStartup eval) pub mac s fields) ticks burst clock)
  let E := chargedStartupEquiv f eval start header stable fields rfl he ticks burst clock fit
  change (∑ p : NativePath _ ticks burst clock, pathWeight p.val) = ∑ p : BoundedReturns _ _ _ _ _ _ _ _, pathWeight p.val.val.1
  rw [← E.sum_comp (fun z => pathWeight z.val)]
  apply Finset.sum_congr rfl
  intro x _
  have events : (E x).val = dispatchPrefix f mb pre hs ++ x.val.val.1 :=
    congrArg Prod.fst (startupReturnEquiv_val f eval start header stable x.val)
  have pos := (dispatchPrefix_effects f start header).2
  rw [events]
  simp only [pathWeight,List.map_append,List.prod_append] at pos ⊢
  rw [pos,one_mul]

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISACubeConstantRun
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Constants

/-- Loading a static binary word uses only unsigned returning operations. -/
theorem literal_unsigned (ds : List Bool) : (literal ds).unsigned = true ∧
    (literal ds).withoutAccept = true := by
  induction ds with
  | nil => exact ⟨rfl,rfl⟩
  | cons b bs ih => cases b <;> simp [literal,Code.unsigned,Code.withoutAccept,ih.1,ih.2]

/-- Installing any fixed table takes only unsigned ordinary word instructions
and always uses the enclosing table's final continuation. -/
theorem atField_unsigned (field : VPVNP.BurstRAM.Word 8) (xs : List ℕ) :
    (atField field xs).unsigned = true ∧ (atField field xs).withoutAccept = true := by
  have loop : (emitWords xs).unsigned = true ∧ (emitWords xs).withoutAccept = true := by
    induction xs with
    | nil => exact ⟨rfl,rfl⟩
    | cons a «as» ih => simp [emitWords,emitWord,Code.unsigned,Code.withoutAccept,
        (literal_unsigned (digits a)).1,(literal_unsigned (digits a)).2,ih.1,ih.2]
  simpa only [atField,readFrame,Code.block,Code.unsigned,Code.withoutAccept,Bool.true_and] using loop

end RoutingISA.Constants

namespace RoutingISA.CubeConstants

open VPVNP.BurstRAM Cube Cube.Tally DiagonalTallyPacketEmit

variable {n b h K s w : ℕ}

/-- The fixed initialization adds neither choices, signs, nor an early accept. -/
theorem install_unsigned (id : TableEntry n b h K s → ℕ) : (install id).unsigned=true ∧
    (install id).withoutAccept=true := by
  have t₀ := Constants.atField_unsigned 81 [0]
  have t₁ := Constants.atField_unsigned 82 [1]
  have tr := Constants.atField_unsigned 79 (recipes n b h K s)
  have ti := Constants.atField_unsigned 47 (ids id)
  simp only [install,Code.block,Code.unsigned,Code.withoutAccept,t₀.1,t₀.2,t₁.1,t₁.2,tr.1,tr.2,ti.1,ti.2,
    Bool.and_self,and_self]

end RoutingISA.CubeConstants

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

set_option maxRecDepth 3500 in
/-- Starting in the actual RAM initialized by the contracted processor tapes, the three
native fragments install the public scalar frame, preserve the original processor inputs,
deliver the packed residue certificate, and keep the true reference H* available.
Only the specified scalar operands and numeric memory bounds are assumed at entry. -/
theorem jointPacket_run_coreWith (pack : Fin (R+1) → ReferencePacket w d) (link n e : ℕ)
    (fit : fitsWith physical reg k r w a R link n e) (u : Fin (R+1))
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (ibase hbase starbase : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (f : BroadcastFrame) (A : AdviceLayout) :
    let G := wiringWith physical P (S.withPacket pack) d link n e fit
    let L := G.pinLayout u ibase hbase starbase
    let F := G.processorFields u pin ext ibase hbase starbase
    let p := pack u
    let initial := RAMMemory.initialMemory F.header.length (TeamTapeInputEmit.headerWord w F.header)
    PacketFrame L f A p.entry.length w (fun _ => 0) (operand pub) →
    f.Fits w (pub 0).val → A.Fits f w (pub 0).val →
    ExtendedFrame.Fits w (pub 0).val A.dst p.entry.length →
    A.offset = adviceOffsetWith physical r k reg w n → p.bits.length ≤ A.count → starbase = A.dst+p.offset →
    ∃ es t mt, Runs pub mac Evaluator.unitStartup s initial es t mt ∧
      traceCost es ≤ jointBudget A.count w ∧ (∀ event ∈ es, event.choices = [] ∧ event.sign = .plus) ∧
      F.ContainsInput mt ∧ PacketFrame L f A p.entry.length w (readings pub) (readings mt) ∧
      (∀ i : Fin 81, mt ((pub 0).val+31+i.val) = p.extension i) ∧
      DiagonalTallyBits.WordsAt mt A.dst (p.entry.map wordBits) ∧
      (∀ i : Fin d, mt (starbase+i.val) = TeamTapeInputEmit.word w (p.reference i).toNat) ∧
      ∀ i : Fin 31, mt ((pub 0).val+i.val) = pub (Fin.ofNat 32 (i.val+1)) := by
  intro G L F p initial scalar physicalRoom adviceRoom frameRoom offset count star
  let mb := bootMemory pub initial 31
  obtain ⟨bs,b,boot,bc⟩ := bootFrame_run pub mac s initial (by have := frameRoom.frameBound; omega)
  have bootFields : PacketFrame L f A p.entry.length w (readings pub) (readings mb) :=
    scalar.congr (boot_field pub initial)
  have inputRoom : F.header.length ≤ (pub 0).val := by
    rw [F.header_length, scalar.input_extent]
    exact physicalRoom.input
  have bootInput : F.ContainsInput mb := (F.containsInput_initial w).boot pub 31 inputRoom
  have gather := gather_adviceWith physical P (S.withPacket pack) d link n e fit u pin ext ibase hbase starbase pub mac b mb f A
    bootFields.broadcast bootFields.pins bootInput bootFields.advice physicalRoom adviceRoom offset
  obtain ⟨gs,z,mz,gatherRun,gc,image,readSite⟩ := gather.complete trivial
  change readings mz = A.copied f (readings mb) A.count at image
  have gatheredFields : PacketFrame L f A p.entry.length w (readings pub) (readings mz) := by
    apply bootFields.congr
    intro i hi
    exact (congrFun image _).trans (A.copied_outside f (readings mb) (adviceRoom.frameDisjoint i hi))
  have gatheredInput : F.ContainsInput mz := by
    intro j hj
    apply Fin.ext
    exact (congrFun image j).trans ((A.copied_outside f (readings mb)
      (adviceRoom.sourceDisjoint j (by rwa [← scalar.input_extent,←F.header_length]))).trans
        (congrArg Fin.val (bootInput j hj)))
  have procs : f.processors = r := bootFields.broadcast.2.2.1.symm.trans bootFields.pins.processors
  have all (i : ℕ) (hi : i < p.bits.length) : (mz (A.dst+i)).val = (p.bits[i]?.getD false).toNat := by
    have hi' := hi.trans_le count
    let j : Fin r := ⟨i,procs ▸ hi'.trans_le adviceRoom.count⟩
    have h := readSite j hi'
    change (mz (A.dst+i)).val = (TeamTapeInputEmit.word w (p.bits[i]?.getD false).toNat).val at h
    have small : (p.bits[i]?.getD false).toNat < 2^w :=
      (Bool.toNat_le _).trans_lt (by have := frameRoom.frameBound; omega)
    exact h.trans (Nat.mod_eq_of_lt small)
  obtain ⟨entryBits,extBits,refBits⟩ := p.word_banks mz A.dst all
  obtain ⟨is,y,install,ic,_⟩ := ExtendedFrame.install_run pub mac z mz A.dst p.entry.length p.extension
    gatheredFields.extension frameRoom extBits
  let mt := ExtendedFrame.installed mz (pub 0).val p.extension
  have outside (j : ℕ) (h : j < (pub 0).val+31 ∨ (pub 0).val+112 ≤ j) : mt j = mz j :=
    ExtendedFrame.installed_outside mz (pub 0).val p.extension j h
  have run : Runs pub mac Evaluator.unitStartup s initial (bs++(gs++is)) y mt := boot.seq (gatherRun.seq install)
  refine ⟨_,_,_,run,?_,run.unsigned_events (by decide),?_,?_,ExtendedFrame.installed_at mz (pub 0).val p.extension,?_,?_,?_⟩
  · rw [show traceCost (bs++(gs++is)) = traceCost bs + traceCost (gs++is) from RAMBuckets.cost_append ..,
      show traceCost (gs++is) = traceCost gs + traceCost is from RAMBuckets.cost_append ..]
    unfold jointBudget
    omega
  · intro j hj
    exact (outside j (.inl (by omega))).trans (gatheredInput j hj)
  · apply gatheredFields.congr
    intro i hi
    exact congrArg Fin.val (outside ((pub 0).val+i) (.inl (by omega)))
  · apply DiagonalTallyBits.words_congr mz mt A.dst w _ entryBits
    · intro bs h
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
      exact length_wordBits x
    · intro j hj _
      exact outside j (.inr (frameRoom.separate.trans hj))
  · intro i
    rw [star,outside _ (.inr (by have := frameRoom.separate; omega))]
    apply Fin.ext
    exact (refBits i).trans (Nat.mod_eq_of_lt ((Bool.toNat_le _).trans_lt
      (by have := frameRoom.frameBound; omega))).symm
  · intro i
    rw [outside _ (.inl (Nat.add_lt_add_left i.isLt _))]
    apply Fin.ext
    have gatherKept := (congrFun image ((pub 0).val+i.val)).trans
      (A.copied_outside f (readings mb) (adviceRoom.frameDisjoint i.val i.isLt))
    have orig := boot_field pub initial i.val i.isLt
    simpa only [frameField,zero_add,operand,readings] using gatherKept.trans orig

set_option maxRecDepth 3500 in
/-- The startup interface used by the unit and residue evaluators, with the pin,
certificate, extension and scalar fields needed by their native continuations. -/
theorem jointPacket_runWith (pack : Fin (R+1) → ReferencePacket w d) (link n e : ℕ)
    (fit : fitsWith physical reg k r w a R link n e) (u : Fin (R+1))
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (ibase hbase starbase : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (f : BroadcastFrame) (A : AdviceLayout) :
    let G := wiringWith physical P (S.withPacket pack) d link n e fit
    let L := G.pinLayout u ibase hbase starbase
    let F := G.processorFields u pin ext ibase hbase starbase
    let p := pack u
    let initial := RAMMemory.initialMemory F.header.length (TeamTapeInputEmit.headerWord w F.header)
    PacketFrame L f A p.entry.length w (fun _ => 0) (operand pub) →
    f.Fits w (pub 0).val → A.Fits f w (pub 0).val →
    ExtendedFrame.Fits w (pub 0).val A.dst p.entry.length →
    A.offset = adviceOffsetWith physical r k reg w n → p.bits.length ≤ A.count → starbase = A.dst+p.offset →
    ∃ es t mt, Runs pub mac Evaluator.unitStartup s initial es t mt ∧
      traceCost es ≤ jointBudget A.count w ∧ (∀ event ∈ es, event.choices = [] ∧ event.sign = .plus) ∧
      F.ContainsInput mt ∧ PacketFrame L f A p.entry.length w (readings pub) (readings mt) ∧
      (∀ i : Fin 81, mt ((pub 0).val+31+i.val) = p.extension i) ∧
      DiagonalTallyBits.WordsAt mt A.dst (p.entry.map wordBits) ∧
      ∀ i : Fin d, mt (starbase+i.val) = TeamTapeInputEmit.word w (p.reference i).toNat := by
  intro G L F p initial scalar room advice extended offset count star
  obtain ⟨es,t,mt,run,cost,events,input,fields,extension,entry,reference,_⟩ :=
    jointPacket_run_coreWith physical P S pack link n e fit u pin ext ibase hbase starbase pub mac s f A
      scalar room advice extended offset count star
  exact ⟨es,t,mt,run,cost,events,input,fields,extension,entry,reference⟩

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

-- OAI.Computability.BorderVNP.TransmissionPacketOperands
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins

private theorem read_claim {w x : ℕ} (B : PacketOperands) (other : Arg → Word w) (i : Arg)
    (claim : B.value w i.val = some x) (hx : x < 2^w) : readings (B.bank other) i = x := by
  simp [readings,PacketOperands.bank,claim,TeamTapeInputEmit.word, Nat.mod_eq_of_lt hx]

/-- The concrete bank supplies the true frame-base address. -/
theorem PacketOperands.frameBase_word {w : ℕ} (B : PacketOperands) (other : Arg → Word w) (room : B.Fits w) :
    readings (B.bank other) 0 = B.frameBase :=
  read_claim B other 0 rfl (room _ (by simp [PacketOperands.values]))

/-- The concrete encoding of all required scalar values discharges the pure public-frame
premise of the boot/gather/install theorem. -/
theorem PacketOperands.packetFrame {w : ℕ} (B : PacketOperands) (other : Arg → Word w) (room : B.Fits w) :
    PacketFrame B.layout B.broadcast B.advice B.entryWords w (fun _ => 0) (operand (B.bank other)) := by
  have h (i : Arg) (x : ℕ) (claim : B.value w i.val = some x) (mem : x ∈ B.values w) :
      readings (B.bank other) i = x := read_claim B other i claim (room _ mem)
  constructor
  · unfold BroadcastFrame.At
    repeat' apply And.intro
    all_goals (apply h _ _ rfl; simp [PacketOperands.values,PacketOperands.broadcast])
  · constructor
    all_goals (apply h _ _ rfl; simp [PacketOperands.values])
  · unfold AdviceLayout.At
    repeat' apply And.intro
    all_goals (apply h _ _ rfl; simp [PacketOperands.values])
  · unfold ExtendedFrame.Loaded
    repeat' apply And.intro
    all_goals (apply h _ _ rfl; simp [PacketOperands.values])

variable {R r reg w a : ℕ}

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalNativeUnitPacket
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator
open scoped Classical

variable {pc reg k routines m g R r w a d : ℕ} {Q Γ : Type} [Fintype Q]
variable (physical : VPVNP.UniversalMachine.Program)
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ m g)
variable (S : SiteData R r reg k w a)

/-- The native value of the complete assembled table, on the unit tag of the wired
processor input, is one precisely for a zero incident exterior assignment with the
correct live column on its owner. All other traces contribute zero. -/
theorem jointPacket_unit_valueWith (pack : Fin (R+1) → ReferencePacket w d) (link n e : ℕ)
    (fit : fitsWith physical reg k r w a R link n e) (u : Fin (R+1))
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (header dst ibase hbase starbase : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (A : AdviceLayout)
    (eval : Code) (fallsThrough : eval.withoutAccept = true) (ticks burst clock : ℕ) :
    let G := wiringWith physical P (S.withPacket pack) d link n e fit
    let L := G.pinLayout u ibase hbase starbase
    let F := G.processorFields u pin ext ibase hbase starbase
    let f := G.transferFrame u header dst
    let p := pack u
    PacketFrame L f A p.entry.length w (fun _ => 0) (operand pub) →
    f.Fits w (pub 0).val → A.Fits f w (pub 0).val →
    ExtendedFrame.Fits w (pub 0).val A.dst p.entry.length →
    A.offset = adviceOffsetWith physical r k reg w n → p.bits.length ≤ A.count → starbase = A.dst+p.offset →
    readings (processorMemory F w) (f.addr f.partner 0) = 0 →
    L.stride < 2^w → L.count < 2^w → L.width ≤ L.count →
    (starbase+d ≤ dst ∨ dst+header ≤ starbase) → (u = 0 → IdentityFits L w) →
    packetUnitBudget A.count w f L ≤ ticks →
    nativeValue (processorMachine (withStartup eval) pub mac s F) ticks burst clock =
      if LocalUnit u pin p.reference ext then 1 else 0 := by
  intro G L F f p scalar physRoom advice extended off count star zero stride cap room apart pins allowance
  obtain ⟨es,b,mb,run,cost,_,input,frame,_,_,ref⟩ := jointPacket_runWith physical P S pack link n e fit u
    pin ext ibase hbase starbase pub mac s f A scalar physRoom advice extended off count star
  exact G.startup_unit_value u pin p.reference ext header dst ibase hbase starbase pub mac s eval
    fallsThrough (jointBudget A.count w) ticks burst clock run cost input ref frame.broadcast frame.pins
    physRoom zero stride cap room apart (fun eq => pins (Fin.ext eq)) allowance

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalNativeUnitRate
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open RoutingISA RoutingISA.Pins RoutingISA.Evaluator TeamScales Filter

/-- The physically placed reference packet includes every bit of every frame word,
and all the bits of the distinguished index. -/
theorem ReferencePacket.dimensions_le {w d count : ℕ} (p : ReferencePacket w d)
    (room : p.bits.length ≤ count) : w ≤ count ∧ d ≤ count := by
  rw [ReferencePacket.bits_length,ReferencePacket.offset,Nat.mul_add] at room
  omega

/-- Uniform numerical bound for the complete native unit path. The bit allowance of
the physical packet controls the word width and the entire pin comparison. -/
theorem packetUnitBudget_le {w d base : ℕ} (p : ReferencePacket w d) (A : AdviceLayout)
    (f : BroadcastFrame) (L : Layout) (ξ : ℝ) (n : ℕ)
    (fit : f.Fits w base) (hlink : f.link = link ξ f.teams n)
    (room : p.bits.length ≤ A.count) (count : A.count ≤ f.processors) (width : L.width = d) :
    packetUnitBudget A.count w f L ≤ 2048*(exterior ξ f.processors n + f.teams + f.processors + 1) := by
  obtain ⟨hw,hd⟩ := p.dimensions_le room
  have b := f.readTicks_le_exterior fit ξ n hlink
  have u := f.linkCheckTicks_le_exterior ξ n (headerSetup.slots+1) 1 hlink
  change f.linkCheckTicks (headerSetup.slots+1) 1 ≤ 97*(exterior ξ f.processors n + f.teams + 1) at u
  unfold packetUnitBudget jointBudget unitBudget
  rw [width]
  change 126+(41+A.count*10+1)+(19+8*81*(w+1)+8) +
    (f.readTicks+(2+(f.linkCheckTicks (headerSetup.slots+1) 1 + (44+2+d*13)))) ≤ _
  omega

/-- At the manuscript scales the measured unit path fits Lemma 7.1's tick cap.
The threshold is independent of the processor count, chosen packet, column, register
width, public scratch locations, and field characteristic. -/
theorem eventually_packetUnitBudget_le_ticks {ξ η : ℝ} (hξ : 0 < ξ) (hξ' : ξ ≤ 1)
    (hη : η ≤ 1-ξ) :
    ∀ᶠ n : ℕ in atTop, ∀ (w d base : ℕ) (p : ReferencePacket w d) (A : AdviceLayout)
      (f : BroadcastFrame) (L : Layout), f.Fits w base → f.link = link ξ f.teams n →
      (f.teams:ℝ) ≤ (n:ℝ)^η → p.bits.length ≤ A.count → A.count ≤ f.processors → L.width = d →
      packetUnitBudget A.count w f L ≤ ticks ξ f.processors n := by
  have gap := Packing.eventually_le_rounded_width (show 1-ξ < 1-ξ/2 by linarith)
    (show 0 < 1-ξ/2 by linarith) (by norm_num : (0:ℝ) < 1) 8192
  filter_upwards [gap,eventually_ge_atTop 1] with n gapN hn
  intro w d base p A f L fit hlink teams room count hd
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have rpos : 1 ≤ f.processors := fit.procs
  have bits : 1 ≤ width n (1-ξ) := Nat.le_floor (by simpa only [Nat.cast_one] using Real.one_le_rpow hn' (sub_nonneg.mpr hξ'))
  have teams' : f.teams ≤ width n (1-ξ) :=
    Nat.le_floor (teams.trans (Real.rpow_le_rpow_of_exponent_le hn' hη))
  have hX : width n (1-ξ) ≤ exterior ξ f.processors n :=
    Nat.le_mul_of_pos_left _ rpos
  have hr : f.processors ≤ exterior ξ f.processors n := Nat.le_mul_of_pos_right _ bits
  have roomX := (packetUnitBudget_le p A f L ξ n fit hlink room count hd).trans
    (show 2048*(exterior ξ f.processors n+f.teams+f.processors+1) ≤ 8192*exterior ξ f.processors n by omega)
  have rounded : 8192 * width n (1-ξ) ≤ width n (1-ξ/2) := by
    have floor := Nat.floor_le (Real.rpow_nonneg (zero_le_one.trans hn') (1-ξ))
    change (width n (1-ξ):ℝ) ≤ _ at floor
    rw [one_mul] at gapN
    exact_mod_cast (mul_le_mul_of_nonneg_left floor (by norm_num : (0:ℝ) ≤ 8192)).trans gapN
  apply roomX.trans
  unfold exterior ticks
  rw [Nat.mul_left_comm]
  apply Nat.le_floor
  rw [Nat.cast_mul]
  gcongr
  exact (Nat.cast_le.mpr rounded).trans (Nat.floor_le (Real.rpow_nonneg (zero_le_one.trans hn') _))

open VPVNP BurstRAM
open scoped Classical

variable {pc reg k routines m g : ℕ} {Q Γ : Type} [Fintype Q]
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ m g)

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalNativeEvalPacket
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator
open scoped BigOperators Classical

variable {R r t d link inner n w : ℕ} {Edge : Type}

/-- The physical broadcast setup sees the same real exterior words as the initialized
processor header, and every reference word in its prefix is a genuine bit. -/
theorem Wiring.broadcast_input (G : Wiring R r t d link inner n Edge) (u : Fin (R+1))
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (ibase hbase starbase header dst : ℕ)
    (m : Memory w) (physical : (G.processorFields u pin ext ibase hbase starbase).ContainsInput m)
    {base : ℕ} (fit : (G.transferFrame u header dst).Fits w base) :
    let f := G.transferFrame u header dst
    let F := G.processorFields u pin ext ibase hbase starbase
    f.ReferenceBits (readings m) ∧ ∀ v < f.teams, v ≠ f.team → ∀ j < f.capacity,
      readings m (f.addr v j) = readings (processorMemory F w) (f.addr v j) := by
  intro f F
  have hw : 0 < w := by
    by_contra! hz
    obtain rfl := Nat.eq_zero_of_le_zero hz
    have := fit.frame
    have := fit.out
    simp at *; omega
  have hp := f.partner_spec fit.three
  let partner : Fin (R+1) := ⟨f.partner,hp.2⟩
  have ne : u ≠ partner := fun he => hp.1 (congrArg Fin.val he.symm)
  refine ⟨?_,?_⟩
  · intro j hj
    have h := hj.trans_le fit.cap
    let pos : Fin (r*link) := ⟨j,by simpa [Wiring.transferFrame,BroadcastFrame.capacity,Nat.mul_comm] using h⟩
    exact (G.read_exterior_val hw u partner ne pin ext ibase hbase starbase m physical pos).trans_lt (Bool.toNat_lt _)
  · intro v hv hd j hj
    let v' : Fin (R+1) := ⟨v,hv⟩
    have hne : u ≠ v' := fun he => hd (congrArg Fin.val he.symm)
    let pos : Fin (r*link) := ⟨j,by simpa [f,Wiring.transferFrame,BroadcastFrame.capacity,Nat.mul_comm] using hj⟩
    exact (G.read_exterior_val hw u v' hne pin ext ibase hbase starbase m physical pos).trans
      (G.read_exterior_val hw u v' hne pin ext ibase hbase starbase (processorMemory F w) (F.containsInput_initial w) pos).symm

namespace ProcessorSlots

variable {pc reg k routines m g R r w a d : ℕ} {Q Γ : Type} [Fintype Q]
variable (physical : VPVNP.UniversalMachine.Program)
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ m g)
variable (S : SiteData R r reg k w a)

set_option maxRecDepth 4000 in
/-- The fully initialized evaluator either rejects a disagreeing physical broadcast or
continues from the actual post-copy state. On tag one, the value is the evaluation
body's finite signed path sum at the exact residual clock. The unchanged physical inputs,
preserved scalar fields and copy of the header are available for that continuation. -/
theorem jointPacket_eval_valueCoreWith (pack : Fin (R+1) → ReferencePacket w d) (link n e : ℕ)
    (fit : fitsWith physical reg k r w a R link n e) (u : Fin (R+1))
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (header dst ibase hbase starbase : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (A : AdviceLayout)
    (eval : Code) (he : eval.withoutAccept = true) (ticks burst clock : ℕ) :
    let G := wiringWith physical P (S.withPacket pack) d link n e fit
    let L := G.pinLayout u ibase hbase starbase
    let F := G.processorFields u pin ext ibase hbase starbase
    let f := G.transferFrame u header dst
    let p := pack u
    let initial := processorMemory F w
    let value := nativeValue (processorMachine (withStartup eval) pub mac s F) ticks burst clock
    PacketFrame L f A p.entry.length w (fun _ => 0) (operand pub) →
    f.Fits w (pub 0).val → A.Fits f w (pub 0).val → ExtendedFrame.Fits w (pub 0).val A.dst p.entry.length →
    A.offset = adviceOffsetWith physical r k reg w n → p.bits.length ≤ A.count → starbase = A.dst+p.offset →
    readings initial (f.addr f.partner 0) ≠ 0 →
    jointBudget A.count w + f.readTicks + 2 ≤ ticks →
    (¬ f.Agrees (readings initial) → value = 0) ∧
    (f.Agrees (readings initial) → ∃ used b mb,
      used ≤ jointBudget A.count w + f.readTicks + 2 ∧ F.ContainsInput mb ∧
      Frame L (readings pub) (readings mb) ∧
      (∀ j < header, readings mb (dst+j) = readings initial (f.addr f.partner j)) ∧
      (∃ booted, PacketFrame L f A p.entry.length w (readings pub) (readings booted) ∧
        (∀ i : Fin 81, booted ((pub 0).val+31+i.val) = p.extension i) ∧
        DiagonalTallyBits.WordsAt booted A.dst (p.entry.map wordBits) ∧
        (∀ i : Fin d, booted (starbase+i.val) = TeamTapeInputEmit.word w (p.reference i).toNat) ∧
        (∀ i : Fin 31, booted ((pub 0).val+i.val) = pub (Fin.ofNat 32 (i.val+1))) ∧
        readings mb = f.copied (readings booted) f.header) ∧
      value = boundedValue eval pub mac b mb (ticks-used) burst clock) := by
  intro G L F f p initial value scalar fits adv ex off count star one allowance
  obtain ⟨pre,z,mz,start,ct,_,phys,packet,extended,entry,ref,core⟩ := jointPacket_run_coreWith physical P S pack link n e fit u
    pin ext ibase hbase starbase pub mac s f A scalar fits adv ex off count star
  obtain ⟨bits,real⟩ := G.broadcast_input u pin ext ibase hbase starbase header dst mz phys fits
  have partner := f.partner_spec fits.three
  have eq (v : ℕ) (hv : v < f.teams) (hd : v ≠ f.team) (i : ℕ) (hi : i < f.header) :=
    real v hv hd i (hi.trans_le fits.cap)
  have agrees : f.Agrees (readings mz) ↔ f.Agrees (readings initial) :=
    forall_congr' fun v => forall_congr' fun hv => forall_congr' fun hd =>
      forall_congr' fun i => forall_congr' fun hi => by rw [eq v hv hd i hi,eq _ partner.2 partner.1 i hi]
  have test := readBroadcast_test f pub mac z mz packet.broadcast fits bits
  constructor
  · intro bad
    have empty : IsEmpty (NativePath (processorMachine (withStartup eval) pub mac s F) ticks burst clock) := by
      constructor
      intro x
      obtain ⟨⟨b,mb,r⟩,_⟩ := (Code.execute_iff_runs (OAI.Computability.BorderVNP.RoutingISA.Evaluator.withoutAccept he)).mp x.property.1
      obtain ⟨_,_,_,_,_,first,tail⟩ := Runs.seq_iff.mp (OAI.Computability.BorderVNP.RoutingISA.Evaluator.linked_iff.mp r)
      obtain ⟨_,rfl,rfl⟩ := start.unique_of_deterministic (by decide) first
      obtain ⟨_,_,_,_,_,bc,_⟩ := Runs.seq_iff.mp tail
      exact bad (agrees.mp (test.sound bc).1)
    simp [value,nativeValue]
  · intro good
    obtain ⟨hs,b,mb,bc,cap,stable,copy⟩ := test.complete (agrees.mpr good)
    change readings mb = f.copied (readings mz) f.header at copy
    have dest (j : ℕ) (hj : j < f.header) : readings mb (f.dst+j) = readings initial (f.addr f.partner j) := by
      rw [copy,f.copied_at _ hj,eq _ partner.2 partner.1 j hj]
    have nonzero : (mb f.dst).val ≠ 0 := by
      have h := dest 0 fits.branch
      simpa only [Nat.add_zero,readings] using h.trans_ne one
    have used : pre.length+hs.length+2 ≤ jointBudget A.count w + f.readTicks + 2 := by
      have pLen := start.deterministic_cost (by decide)
      have bLen := bc.deterministic_cost (by decide)
      omega
    have fh : F.header.length ≤ (pub 0).val := by
      rw [F.header_length,scalar.input_extent]
      exact fits.input
    have live : F.ContainsInput mb := by
      intro a ha
      have before : a < f.dst := (ha.trans_le fh).trans_le (by have := fits.frame; omega)
      apply Fin.ext
      change readings mb a = _
      rw [copy,f.copied_before _ _ _ before]
      exact congrArg Fin.val (phys a ha)
    have frame : Frame L (readings pub) (readings mb) := copy ▸ OAI.Computability.BorderVNP.RoutingISA.Evaluator.copied_pinFrame f L fits packet.pins
    refine ⟨pre.length+hs.length+2, Function.update b 10 (mb f.dst), mb, used, live, frame, dest,
      ⟨mz,packet,extended,entry,ref,core,copy⟩,?_⟩
    have val := startup_selected_value f eval F s start bc stable he ticks burst clock (used.trans allowance)
    simpa only [selected,ite_eq_right nonzero] using val

/-- The same signed native value with the selected pin and certificate readback. -/
theorem jointPacket_eval_valueWith (pack : Fin (R+1) → ReferencePacket w d) (link n e : ℕ)
    (fit : fitsWith physical reg k r w a R link n e) (u : Fin (R+1))
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (header dst ibase hbase starbase : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (A : AdviceLayout)
    (eval : Code) (he : eval.withoutAccept = true) (ticks burst clock : ℕ) :
    let G := wiringWith physical P (S.withPacket pack) d link n e fit
    let L := G.pinLayout u ibase hbase starbase
    let F := G.processorFields u pin ext ibase hbase starbase
    let f := G.transferFrame u header dst
    let p := pack u
    let initial := processorMemory F w
    let value := nativeValue (processorMachine (withStartup eval) pub mac s F) ticks burst clock
    PacketFrame L f A p.entry.length w (fun _ => 0) (operand pub) →
    f.Fits w (pub 0).val → A.Fits f w (pub 0).val → ExtendedFrame.Fits w (pub 0).val A.dst p.entry.length →
    A.offset = adviceOffsetWith physical r k reg w n → p.bits.length ≤ A.count → starbase = A.dst+p.offset →
    readings initial (f.addr f.partner 0) ≠ 0 →
    jointBudget A.count w + f.readTicks + 2 ≤ ticks →
    (¬ f.Agrees (readings initial) → value = 0) ∧
    (f.Agrees (readings initial) → ∃ used b mb,
      used ≤ jointBudget A.count w + f.readTicks + 2 ∧ F.ContainsInput mb ∧
      Frame L (readings pub) (readings mb) ∧
      (∀ j < header, readings mb (dst+j) = readings initial (f.addr f.partner j)) ∧
      (∃ booted, PacketFrame L f A p.entry.length w (readings pub) (readings booted) ∧
        (∀ i : Fin 81, booted ((pub 0).val+31+i.val) = p.extension i) ∧
        DiagonalTallyBits.WordsAt booted A.dst (p.entry.map wordBits) ∧
        (∀ i : Fin d, booted (starbase+i.val) = TeamTapeInputEmit.word w (p.reference i).toNat) ∧
        readings mb = f.copied (readings booted) f.header) ∧
      value = boundedValue eval pub mac b mb (ticks-used) burst clock) := by
  intro G L F f p initial value scalar fits adv ex off count star one allowance
  have full := jointPacket_eval_valueCoreWith physical P S pack link n e fit u pin ext header dst ibase hbase starbase
    pub mac s A eval he ticks burst clock scalar fits adv ex off count star one allowance
  refine ⟨full.1,fun good => ?_⟩
  obtain ⟨used,b,mb,cap,inp,frame,dest,⟨booted,pf,ef,entry,ref,_,copy⟩,result⟩ := full.2 good
  exact ⟨used,b,mb,cap,inp,frame,dest,⟨booted,pf,ef,entry,ref,copy⟩,result⟩

end ProcessorSlots
end TeamContraction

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

set_option maxHeartbeats 600000 in
/-- All scalar operands, both pin scans and both native advice/header copies fit
simultaneously, including the extension decoder's sentinel. Only the physical counts,
the source slot, and the ceiling of the single contiguous allocation enter the proof. -/
theorem fits {w d : ℕ} (u : Fin A.teams) (off : ℕ) (p : ReferencePacket w d)
    (three : 2 < A.teams) (procs : 0 < A.processors) (lit : 0 < A.literal) (link : 0 < A.link)
    (hdr : 0 < A.header) (block : A.header ≤ A.link*A.processors) (slot : off < A.literal)
    (packet : p.bits.length ≤ A.copied) (copies : A.copied ≤ A.processors) (ceiling : A.next < 2^w) :
    let B := A.operands u off p
    B.Fits w ∧ B.broadcast.Fits w B.frameBase ∧ B.advice.Fits B.broadcast w B.frameBase ∧
      ExtendedFrame.Fits w B.frameBase B.advice.dst B.entryWords ∧
      LoopFits w B.layout ∧ IdentityFits B.layout w ∧ B.layout.width ≤ B.layout.count := by
  intro B
  have hp : p.offset+d ≤ A.copied := p.bits_length ▸ packet
  have stack : A.frame+112+A.copied+A.header+2*A.count = A.next := by
    dsimp only [next,hbase,ibase,broadcastBase,dense]; omega
  have pos : 0 < w := by
    by_contra! hz
    have eq : w=0 := by omega
    rw [eq,pow_zero] at ceiling
    omega
  have entries : p.entry.length ≤ p.offset := (Nat.le_add_right p.entry.length 81).trans
    (Nat.le_mul_of_pos_left _ pos)
  have lstride : B.layout.stride = A.stride := by
    change A.literal+(A.teams-1)*A.link+A.literal = 2*A.literal+(A.teams-1)*A.link
    omega
  have input := Nat.le_mul_of_pos_left A.stride procs
  change A.stride ≤ A.frame at input
  have slit : A.literal ≤ A.stride := by dsimp [stride]; omega
  have teamlt : A.teams ≤ A.stride := by
    have m := Nat.le_mul_of_pos_right (A.teams-1) link
    dsimp [stride]; omega
  have linklt : A.link ≤ A.stride := by
    have h := Nat.le_mul_of_pos_left A.link (by omega : 0 < A.teams-1)
    dsimp [stride]; omega
  have procnt : A.processors ≤ A.count := Nat.le_mul_of_pos_right _ lit
  have dw : d ≤ A.count := by omega
  have slarge : A.frame+112+A.copied+A.header+2*A.count < 2^w := stack ▸ ceiling
  have ib : A.ibase = A.frame+112+A.copied+A.header := rfl
  have hb : A.hbase = A.frame+112+A.copied+A.header+A.count := rfl
  have strideFit : B.layout.processors*B.layout.stride = A.frame := by rw [lstride]; rfl
  refine ⟨?_,?_,?_,?_,?_,?_,dw⟩
  · intro x hx
    change x ∈ [A.frame,u.val,A.teams,A.processors,A.literal,A.link,A.header,A.ibase,A.hbase,d,
      A.dense+p.offset,A.broadcastBase,off,A.copied,A.dense,p.entry.length,w] at hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    have own := u.isLt
    have hw : w < 2^w := Nat.lt_two_pow_self
    rcases hx with eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq <;> subst x <;>
      first | omega | (dsimp only [dense,broadcastBase]; omega)
  · exact ⟨three,u.isLt,procs,link,hdr,block,le_rfl,by change A.frame+31 ≤ A.frame+112+A.copied; omega,
      by change A.frame+112+A.copied+A.header < 2^w; omega⟩
  · refine ⟨slot,copies,by change A.frame+112+A.copied ≤ 2^w; omega,?_,?_⟩
    · intro x hx
      change x < A.frame at hx
      change ¬ (A.frame+112 ≤ x ∧ _); omega
    · intro j hj
      change ¬ (A.frame+112 ≤ A.frame+j ∧ _); omega
  · refine ⟨by change A.frame+112 < 2^w; omega,le_rfl,?_⟩
    change A.frame+112+p.entry.length*w+81*w < 2^w
    have e : p.entry.length*w+81*w = p.offset := by unfold ReferencePacket.offset; ring
    omega
  · refine ⟨lit, fun x hx => (livePinAddress_lt B.layout hx).trans_le ?_, ?_, ?_⟩
    · rw [strideFit]; omega
    · intro x hx
      change x < A.count at hx
      change A.ibase+x < 2^w
      omega
    · intro x hx _
      change x < A.count at hx
      change A.hbase+x < 2^w
      omega
  · refine ⟨lit,?_,?_⟩
    · intro i hi
      exact (livePinAddress_lt B.layout (show i < B.layout.count from hi.trans_le dw)).trans_le (by rw [strideFit]; omega)
    · intro i hi
      change i < d at hi
      change A.frame+112+p.offset+i < 2^w
      omega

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

local notation "h" => pairedTableParameters (k+1) s
local notation "indexWidth" => (h+2)*pinWidth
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

local notation "arena" => reader.startupArena (n := n) P lib a link L.header
local notation "place" => fun u : Fin (teams+1) =>
  ReaderPlacement.inArena arena (valuation u) (entry u) (totals u) (extension u)
local notation "off" => adviceOffset P lib r W n
local notation "operands" => reader.siteOperands P lib S place fit L.header

variable (D : Packing.Directory.Layout) (boot geom : GeometryAdvice.Stripe)
variable (bootBits geomBits : Fin (teams+1) → List Bool)
variable (strings : Fin D.entries → Fin D.description → Bool)

local notation "start" => freeStart P lib r W n
local notation "sites" => reader.startupSites P lib S place fit D boot geom bootBits geomBits strings L.header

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

-- OAI.Computability.BorderVNP.DiagonalNativePacketColumn
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator
open TeamScales Filter Diagonal.Layout
open scoped BigOperators Classical

variable {R r t d link inner n w : ℕ} {Edge : Type}

/-- The live secondary positions, literal divisions and reference reads all fit
at the real word width. The ordinary packet and gather allocation implies these bounds. -/
theorem UnitAddresses.Fitted.pinRoom {a : UnitAddresses} {G : Wiring R r t d link inner n Edge}
    {u : Fin (R+1)} {p : ReferencePacket w d} {pub : Arg → Word w} {off : ℕ}
    (h : a.Fitted G u p pub off) :
    let L := G.pinLayout u a.ibase a.hbase a.starbase
    L.stride < 2^w ∧ L.count < 2^w ∧ L.width ≤ L.count ∧ IdentityFits L w := by
  intro L
  let f := G.transferFrame u a.header a.dst
  have physical : f.Fits w (pub 0).val := h.physical
  have stride : L.stride = f.stride := by
    simp [L,f,Wiring.pinLayout,Wiring.transferFrame,Layout.stride,Layout.offset,BroadcastFrame.stride]
    omega
  have procs : 0 < L.processors := physical.procs
  have total : L.processors*L.stride ≤ (pub 0).val := stride ▸ physical.input
  have hs := ((Nat.le_mul_of_pos_left L.stride procs).trans total).trans_lt (pub 0).isLt
  have lit : 0 < L.literal := (Nat.zero_le _).trans_lt h.gather.literal
  have hc : L.count ≤ L.processors*L.stride :=
    Nat.mul_le_mul_left _ (show L.literal ≤ L.stride by simp [Layout.stride])
  have hd : L.width ≤ L.count := (p.dimensions_le h.packet).2.trans
    (h.gather.count.trans (Nat.le_mul_of_pos_right _ lit))
  have hp := h.packet
  rw [ReferencePacket.bits_length] at hp
  have endStar : a.starbase+d ≤ 2^w := by
    have out := h.gather.dest
    rw [h.reference,Nat.add_assoc]
    exact (Nat.add_le_add_left hp a.advice.dst).trans out
  exact ⟨hs,(hc.trans total).trans_lt (pub 0).isLt,hd,lit,fun i hi =>
    ((livePinAddress_lt L (hi.trans_le hd)).trans_le total).trans (pub 0).isLt,
    fun i hi => (Nat.add_lt_add_left hi a.starbase).trans_le endStar⟩

/-- A successful logical unit assignment gives the zero tag at the reference address
in the original, unbooted physical processor memory. -/
theorem UnitAddresses.tag_zero_of_local {a : UnitAddresses} (G : Wiring R r t d link inner n Edge)
    (u : Fin (R+1)) (pin advised : Fin d → Bool) (ext : Exterior R r link → Bool)
    {base : ℕ} (fit : (G.transferFrame u a.header a.dst).Fits w base) (ok : LocalUnit u pin advised ext) :
    let f := G.transferFrame u a.header a.dst
    let F := G.processorFields u pin ext a.ibase a.hbase a.starbase
    readings (processorMemory F w) (f.addr f.partner 0) = 0 := by
  intro f F
  have hw : 0 < w := by by_contra! hz; obtain rfl := Nat.eq_zero_of_le_zero hz; have := fit.frame; have := fit.out; simp at *; omega
  have partner := f.partner_spec fit.three
  let v : Fin (R+1) := ⟨f.partner,partner.2⟩
  have ne : u ≠ v := fun he => partner.1 (congrArg Fin.val he.symm)
  let pos : Fin (r*link) := ⟨0,Nat.mul_pos fit.procs fit.width⟩
  have read := G.read_exterior_val hw u v ne pin ext a.ibase a.hbase a.starbase
    (processorMemory F w) (F.containsInput_initial w) pos
  exact read.trans (by rw [ok.1 v ne _ _]; rfl)

variable {m g a : ℕ} {Q Γ : Type} [Fintype Q]

/-- For every sufficiently large processor length, summing the full initialized native
tables on the unit branch over the one shared exterior assignment gives the basis column
at the advised H* of team zero. Both program and macro library are the ones encoded in
the processor literals; the clock and burst parameters are read from those same literals. -/
theorem eventually_wired_unit_columnWith {ξ η : ℝ} (hξ : 0 < ξ) (hξ' : ξ ≤ 1) (hη : η ≤ 1-ξ) :
    ∀ᶠ n : ℕ in atTop, ∀ (physical : UniversalMachine.Program) (R r w a d e : ℕ) (eval : Code) (mac : TeamOpcode.Macros w 8)
      (S : SiteData R r 64 32 w a) (pack : Fin (R+1) → ReferencePacket w d)
      (fit : fitsWith physical 64 32 r w a R (TeamScales.link ξ (R+1) n) n e)
      (args : Fin (R+1) → UnitAddresses) (pin : Fin d → Bool), eval.withoutAccept = true →
      R+1 ≤ width n η → ticks ξ r n ≤ S.limit.val →
      (let G := wiringWith physical (withStartup eval).program (S.withPacket pack) d (TeamScales.link ξ (R+1) n) n e fit
       ∀ u, (args u).Fitted G u (pack u) (S.publicWords u) (adviceOffsetWith physical r 32 64 w n)) →
      (∑ ext : Exterior R r (TeamScales.link ξ (R+1) n) → Bool, ∏ u : Fin (R+1),
        wiredUnitValueWith physical eval mac S pack _ n e fit pin ext u (args u)) =
        if pin = (pack 0).reference then 1 else 0 := by
  filter_upwards [eventually_packetUnitBudget_le_ticks hξ hξ' hη] with n budget
  intro physical R r w a d e eval mac S pack fit args pin hc hteams hlimit ready
  let P := (withStartup eval).program
  let l := TeamScales.link ξ (R+1) n
  let G := wiringWith physical P (S.withPacket pack) d l n e fit
  have localValue (ext : Exterior R r l → Bool) (u : Fin (R+1)) :
      wiredUnitValueWith physical eval mac S pack l n e fit pin ext u (args u) =
        if LocalUnit u pin (pack 0).reference ext then 1 else 0 := by
    let a := args u
    let p := pack u
    let f := G.transferFrame u a.header a.dst
    let L := G.pinLayout u a.ibase a.hbase a.starbase
    let F := G.processorFields u pin ext a.ibase a.hbase a.starbase
    have h : a.Fitted G u p (S.publicWords u) (adviceOffsetWith physical r 32 64 w n) := ready u
    have same : LocalUnit u pin p.reference ext ↔ LocalUnit u pin (pack 0).reference ext := by
      by_cases hu : u = 0
      · subst u; rfl
      · simp [LocalUnit,hu]
    by_cases zero : readings (processorMemory F w) (f.addr f.partner 0) = 0
    · unfold wiredUnitValueWith
      rw [ite_eq_left zero,←propext same]
      have team : (f.teams:ℝ) ≤ (n:ℝ)^η :=
        (Nat.cast_le.mpr hteams).trans (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      have time := budget w d ((S.publicWords u) 0).val p a.advice f L h.physical rfl team h.packet h.gather.count rfl
      obtain ⟨hs,hn,hd,ids⟩ := h.pinRoom
      exact jointPacket_unit_valueWith physical P S pack l n e fit u pin ext a.header a.dst a.ibase a.hbase a.starbase
        (S.publicWords u) mac (S.registers u) a.advice eval hc
        S.limit.val S.burst.val (n^25) h.operands h.physical h.gather h.extended h.literalOffset
        h.packet h.reference zero hs hn hd h.apart (fun _ => ids) (time.trans hlimit)
    · have fail : ¬ LocalUnit u pin (pack 0).reference ext := fun ok =>
        zero (UnitAddresses.tag_zero_of_local G u pin _ ext h.physical (same.mpr ok))
      unfold wiredUnitValueWith
      rw [ite_eq_right zero,ite_eq_right fail]
  refine Eq.trans ?_ (unit_column (R := R) (r := r) (link := l) pin (pack 0).reference)
  apply Finset.sum_congr rfl
  intro ext _
  exact Finset.prod_congr rfl (fun u _ => localValue ext u)

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalNativeModes
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator ProcessorSlots
open scoped BigOperators Classical

variable {R r t d link inner n w : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
    (args : Fin (R+1) → UnitAddresses) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool)

/-- If two teams have both accepted the common-prefix guard, their native
branch instructions necessarily read the same tag on the shared link. -/
theorem modeTag_eq {u v : Fin (R+1)} {bu bv : ℕ}
    (fu : (G.transferFrame u (args u).header (args u).dst).Fits w bu)
    (fv : (G.transferFrame v (args v).header (args v).dst).Fits w bv)
    (hu : (G.transferFrame u (args u).header (args u).dst).Agrees (readings (modeMemory (w := w) G args pin ext u)))
    (hv : (G.transferFrame v (args v).header (args v).dst).Agrees (readings (modeMemory (w := w) G args pin ext v))) :
    modeTag (w := w) G args pin ext u = modeTag (w := w) G args pin ext v := by
  by_cases same : u = v
  · exact congrArg (modeTag (w := w) G args pin ext) same
  let zero : Fin (r*link) := ⟨0,Nat.mul_pos fu.procs fu.width⟩
  let A := G.processorFields u pin ext (args u).ibase (args u).hbase (args u).starbase
  let B := G.processorFields v pin ext (args v).ibase (args v).hbase (args v).starbase
  have cross := G.read_exterior_swap u v same pin ext _ _ _ _ _ _
    (processorMemory A w) (processorMemory B w) (A.containsInput_initial w) (B.containsInput_initial w) zero
  exact (hu v v.isLt (fun eq => same (Fin.ext eq.symm)) 0 fu.branch).symm.trans
    ((congrArg Fin.val cross).trans (hv u u.isLt (fun eq => same (Fin.ext eq)) 0 fv.branch))

/-- Every incident block checked by a successful unit computation is zero
at every prefix position, so the broadcast guard has accepted. -/
theorem mode_agrees_of_unit {u : Fin (R+1)} {base : ℕ} (advised : Fin d → Bool)
    (fit : (G.transferFrame u (args u).header (args u).dst).Fits w base)
    (unit : LocalUnit u pin advised ext) :
    (G.transferFrame u (args u).header (args u).dst).Agrees (readings (modeMemory (w := w) G args pin ext u)) := by
  let f := G.transferFrame u (args u).header (args u).dst
  let F := G.processorFields u pin ext (args u).ibase (args u).hbase (args u).starbase
  have hw : 0 < w := by
    by_contra! hz
    obtain rfl := Nat.eq_zero_of_le_zero hz
    have := fit.frame
    have := fit.out
    simp at *; omega
  have zero (v j : ℕ) (hv : v < f.teams) (hne : v ≠ f.team) (hj : j < f.header) :
      readings (modeMemory (w := w) G args pin ext u) (f.addr v j) = 0 := by
    let v' : Fin (R+1) := ⟨v,hv⟩
    have ne : u ≠ v' := fun eq => hne (congrArg Fin.val eq.symm)
    let i : Fin (r*link) := ⟨j,by simpa only [BroadcastFrame.capacity,Wiring.transferFrame,Nat.mul_comm] using hj.trans_le fit.cap⟩
    have eq := G.read_exterior_val hw u v' ne pin ext _ _ _ (processorMemory F w) (F.containsInput_initial w) i
    exact eq.trans (by rw [unit.1 v' ne i.divNat i.modNat]; rfl)
  intro v hv ne j hj
  exact (zero v j hv ne hj).trans (zero f.partner j (f.partner_spec fit.three).2 (f.partner_spec fit.three).1 hj).symm

private theorem product_modes (tag : Fin (R+1) → ℕ) (v : Fin (R+1) → ℤ)
    (agree : ∀ i j, v i ≠ 0 → v j ≠ 0 → tag i = tag j) :
    (∏ i, v i) = (∏ i, if tag i = 0 then v i else 0) + (∏ i, if tag i = 0 then 0 else v i) := by
  by_cases zero : ∃ i, v i = 0
  · obtain ⟨i,hi⟩ := zero
    have a : (if tag i = 0 then v i else 0) = 0 := by simp [hi]
    have b : (if tag i = 0 then 0 else v i) = 0 := by simp [hi]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hi,Finset.prod_eq_zero (Finset.mem_univ i) a,
      Finset.prod_eq_zero (Finset.mem_univ i) b,zero_add]
  · have live : ∀ i, v i ≠ 0 := not_exists.mp zero
    have same (i : Fin (R+1)) : tag i = tag 0 := agree i 0 (live i) (live 0)
    by_cases unit : tag 0 = 0
    · simp [same,unit]
    · simp [same,unit]

/-- Split the complete exterior contraction into its all-unit and all-evaluation
products. A mixed tuple has a zero team contribution by the actual link reads,
even when the proposed exterior assignment disagrees between different blocks. -/
theorem sum_mode_products (args : Fin (R+1) → UnitAddresses)
    (base : Fin (R+1) → ℕ) (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (value : (Exterior R r link → Bool) → Fin (R+1) → ℤ)
    (guarded : ∀ ext u, value ext u ≠ 0 →
      (G.transferFrame u (args u).header (args u).dst).Agrees (readings (modeMemory (w := w) G args pin ext u))) :
    (∑ ext, ∏ u, value ext u) =
      (∑ ext, ∏ u, if modeTag (w := w) G args pin ext u = 0 then value ext u else 0) +
      (∑ ext, ∏ u, if modeTag (w := w) G args pin ext u = 0 then 0 else value ext u) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ext _
  exact product_modes _ _ fun u v hu hv =>
    modeTag_eq G args pin ext (fit u) (fit v) (guarded ext u hu) (guarded ext v hv)

end TeamContraction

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

end Shortening.PublicCapacity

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

-- OAI.Computability.BorderVNP.DiagonalNativeTimedModes
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator TeamScales Filter Diagonal.Layout
open scoped Classical BigOperators

variable {R r t d link inner n w : ℕ} {Edge : Type}

/-- On each true physical packet, every nonzero signed native value forces the common
broadcast guard. The proof covers both tags and uses no assumption about success. -/
theorem packetNative_guarded (physical : UniversalMachine.Program) {a e : ℕ} (eval : Code)
    (mac : TeamOpcode.Macros w 8) (S : SiteData R r 64 32 w a) (pack : Fin (R+1) → ReferencePacket w d)
    (fit : fitsWith physical 64 32 r w a R link n e) (args : Fin (R+1) → UnitAddresses)
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (u : Fin (R+1))
    (he : eval.withoutAccept = true) :
    let P := (withStartup eval).program
    let G := wiringWith physical P (S.withPacket pack) d link n e fit
    let a := args u
    let f := G.transferFrame u a.header a.dst
    let L := G.pinLayout u a.ibase a.hbase a.starbase
    a.Fitted G u (pack u) (S.publicWords u) (adviceOffsetWith physical r 32 64 w n) →
    packetUnitBudget a.advice.count w f L ≤ S.limit.val →
    packetNative G eval mac S.publicWords S.registers args pin S.limit.val S.burst.val (n^25) ext u ≠ 0 →
      f.Agrees (readings (modeMemory (w:=w) G args pin ext u)) := by
  intro P G a f L ready time nonzero
  let p := pack u
  by_cases zero : modeTag (w:=w) G args pin ext u = 0
  · obtain ⟨stride,count,cap,identity⟩ := ready.pinRoom
    have unit := jointPacket_unit_valueWith physical P S pack link n e fit u pin ext a.header a.dst a.ibase a.hbase a.starbase
      (S.publicWords u) mac (S.registers u) a.advice eval he S.limit.val S.burst.val (n^25)
      ready.operands ready.physical ready.gather ready.extended ready.literalOffset ready.packet ready.reference zero
      stride count cap ready.apart (fun _ => identity) time
    apply mode_agrees_of_unit G args pin ext p.reference ready.physical
    by_contra failed
    exact nonzero (unit.trans (ite_eq_right failed))
  · have small : jointBudget a.advice.count w+f.readTicks+2 ≤ S.limit.val := by
      unfold packetUnitBudget at time
      omega
    have checked := jointPacket_eval_valueWith physical P S pack link n e fit u pin ext a.header a.dst a.ibase a.hbase a.starbase
      (S.publicWords u) mac (S.registers u) a.advice eval he S.limit.val S.burst.val (n^25)
      ready.operands ready.physical ready.gather ready.extended ready.literalOffset ready.packet ready.reference zero small
    by_contra failed
    exact nonzero (checked.1 failed)

/-- The native sum has one reference column and an independent positive-evaluator
contribution. All physical zero-tag and positive-tag products come from actual
finite RAM executions on real installed wires, and mixed successful tags are impossible. -/
theorem eventually_packet_modes {ξ η : ℝ} (hξ : 0 < ξ) (small : ξ ≤ 1) (eta : η ≤ 1-ξ) :
    ∀ᶠ n : ℕ in atTop, ∀ (physical : UniversalMachine.Program) (R r w a d e : ℕ) (eval : Code)
      (mac : TeamOpcode.Macros w 8) (S : SiteData R r 64 32 w a) (pack : Fin (R+1) → ReferencePacket w d)
      (fit : fitsWith physical 64 32 r w a R (TeamScales.link ξ (R+1) n) n e)
      (args : Fin (R+1) → UnitAddresses) (pin : Fin d → Bool), eval.withoutAccept = true →
      R+1 ≤ width n η → ticks ξ r n ≤ S.limit.val →
      let G := wiringWith physical (withStartup eval).program (S.withPacket pack) d (TeamScales.link ξ (R+1) n) n e fit
      (∀ u, (args u).Fitted G u (pack u) (S.publicWords u) (adviceOffsetWith physical r 32 64 w n)) →
      (∑ ext, ∏ u, packetNative G eval mac S.publicWords S.registers args pin S.limit.val S.burst.val (n^25) ext u) =
        (if pin = (pack 0).reference then 1 else 0) +
        ∑ ext, ∏ u, positiveMaskedNativeValue G eval mac S.publicWords S.registers args pin S.limit.val S.burst.val (n^25) ext u := by
  filter_upwards [eventually_wired_unit_columnWith hξ small eta,eventually_packetUnitBudget_le_ticks hξ small eta] with n unit budget
  intro physical R r w a d e eval mac S pack fit args pin he bound cutoff G fitted
  let V := packetNative G eval mac S.publicWords S.registers args pin S.limit.val S.burst.val (n^25)
  have agreed (ext : Exterior R r (TeamScales.link ξ (R+1) n) → Bool) (u : Fin (R+1)) (hz : V ext u ≠ 0) :
      (G.transferFrame u (args u).header (args u).dst).Agrees (readings (modeMemory (w:=w) G args pin ext u)) := by
    let a := args u
    let f := G.transferFrame u a.header a.dst
    let L := G.pinLayout u a.ibase a.hbase a.starbase
    have team : (f.teams:ℝ) ≤ (n:ℝ)^η :=
      (Nat.cast_le.mpr bound).trans (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    have h := fitted u
    have time := budget w d ((S.publicWords u) 0).val (pack u) a.advice f L h.physical rfl team h.packet h.gather.count rfl
    exact packetNative_guarded physical eval mac S pack fit args pin ext u he h (time.trans cutoff) hz
  have split := sum_mode_products G pin args (fun u => ((S.publicWords u) 0).val) (fun u => (fitted u).physical) V agreed
  apply split.trans
  apply congrArg₂ (· + ·)
  · exact unit physical R r w a d e eval mac S pack fit args pin he bound cutoff fitted
  · rfl

/-- Apply the mode decomposition to the sewn signed contraction of the genuine
trusted-clock packet program. The unit-tag part is the Kronecker reference column;
the positive part retains exactly the original finite RAM path clocks and weights. -/
theorem eventually_sewn_packet_modes {Q Γ : Type} [Fintype Q] {m g : ℕ} {ξ η : ℝ}
    (hξ : 0 < ξ) (small : ξ ≤ 1) (eta : η ≤ 1-ξ) (eval : Code) (he : eval.withoutAccept = true)
    (lib : Fin 8 → TeamSite.Macro Q Γ m g) (mark : Fin 8 → Γ) (distinct : ∀ j, (lib j).alphabet.blank ≠ mark j) :
    let P := (withStartup eval).program
    let physical := TeamSite.TimedProcessor.machine P lib mark
    ∀ᶠ t : ℕ in atTop, ∀ (R r w a d e : ℕ) (S : SiteData R r 64 32 w a) (pack : Fin (R+1) → ReferencePacket w d)
      (fit : fitsWith physical 64 32 r w a R (TeamScales.link ξ (R+1) (t+1)) (t+1) e) (_hr : 0 < r)
      (_geo : TeamSiteConsistency.Geometry r (t+1) ((withStartup eval).slots+1) w S.block.val S.burst.val S.limit.val e),
      w+1 ≤ t+1 → 2+e+Nat.clog 2 r ≤ t+1 →
      TeamTapeInputRoute.comparisonSize (Nat.clog 2 r) e (w+1) ≤ t+1 → S.block.val ≤ t+1 →
      R+1 ≤ width (t+1) η → ticks ξ r (t+1) ≤ S.limit.val →
      ∀ (args : Fin (R+1) → UnitAddresses) (pin : Fin d → Bool),
        let G := wiringWith physical P (S.withPacket pack) d (TeamScales.link ξ (R+1) (t+1)) (t+1) e fit
        (∀ u, (args u).Fitted G u (pack u) (S.publicWords u) (adviceOffsetWith physical r 32 64 w (t+1))) →
        (∀ ext u j, ((G.processorFields u pin ext (args u).ibase (args u).hbase (args u).starbase).row j).length ≤ 3*S.block.val) →
        Diagonal.signedContraction G.slot pin =
          (if pin=(pack 0).reference then 1 else 0) +
          ∑ ext, ∏ u, positiveMaskedNativeValue G eval (TeamSiteEvents.macros lib ((t+1)^25+1))
            S.publicWords S.registers args pin S.limit.val S.burst.val ((t+1)^25) ext u := by
  intro P physical
  filter_upwards [TeamSite.TimedProcessor.eventually_sewn_contraction P lib mark distinct,
    (tendsto_add_atTop_nat 1).eventually (eventually_packet_modes hξ small eta)] with t sewn modes
  intro R r w a d e S pack fit hr geo hw hd hL hblock hteams hlimit args pin G fitted own
  let mac : TeamOpcode.Macros w 8 := TeamSiteEvents.macros lib ((t+1)^25+1)
  have machineValue := sewn R r w a d (TeamScales.link ξ (R+1) (t+1)) e (S.withPacket pack) fit hr geo hw hd hL hblock pin
    (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) own
  have split := modes physical R r w a d e eval mac S pack fit args pin he hteams hlimit fitted
  exact machineValue.trans split

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteTimedScaleData
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor

open VPVNP BurstRAM UniversalMachine TeamContraction TeamContraction.ProcessorSlots TeamScales
open TeamSiteConsistency TeamSiteEvents
open FieldProcessor (Scale freeWidth)
open scoped BigOperators Classical

variable {pc reg args routines m g teams other n w e : ℕ} {Q Γ : Type} [Fintype Q] {α ξ : ℝ}
variable (P : TeamOpcode.Program pc reg args routines) (lib : Fin routines → Macro Q Γ m g) (mark : Fin routines → Γ)
variable (geo : Scale (machine P lib mark) pc reg args α ξ teams n other w e)

/-- Every processor reads two full literal fields and one directed exterior field for
each other team. The size bound is independent of their chosen bits. -/
theorem scaleInput (S : SiteData other teams reg args w (freeWidth (machine P lib mark) α args reg teams w n))
    {d : ℕ} (u : Fin (other+1)) (j : Fin teams) (pin : Fin d → Bool)
    (ext : Exterior other teams (link ξ (other+1) n) → Bool) (ib hb sb : ℕ) :
    let G := wiringWith (machine P lib mark) P S d (link ξ (other+1) n) n e geo.fits
    ((G.processorFields u pin ext ib hb sb).row j).length ≤ 3*block ξ n := by
  intro G
  apply ((G.processorFields u pin ext ib hb sb).row_length j).trans_le
  let lit := entryLiteral (machine P lib mark) (w+1) n (prefixCapacity teams args reg w n+1+freeWidth (machine P lib mark) α args reg teams w n)
  change lit + ((other+1)-1)*link ξ (other+1) n + lit ≤ 3*block ξ n
  have hl : lit = literal α n := geo.literalSize
  rw [Nat.add_sub_cancel,hl]
  exact (show literal α n+other*link ξ (other+1) n+literal α n = 2*literal α n+other*link ξ (other+1) n by omega) ▸ geo.localInput

end TeamSite.TimedProcessor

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

-- OAI.Computability.BorderVNP.DiagonalJointReader
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial VPVNP BurstRAM TeamScales TeamContraction.ProcessorSlots Filter
open scoped Classical

universe u v

variable {D m : ℕ} [NeZero D] {F : Type v} [Field F] {G : PaidIdentity F D m}
variable {S : PackedHistoryCircuit.Normalized.SiteSchedule G}
variable {a extra : ℕ} {s : EpochScales S a extra} {E d Q A B j : ℕ}

variable {ι : Type} [Fintype ι] {aux : ι → F} {q : ℕ}

set_option maxRecDepth 4000 in
/-- The selected reader's exact bit count and startup arena also fit for any
fixed physical program table, in particular the timed private interpreter.
Its literal length includes that table's actual encoded prefix. -/
theorem JointSchedule.eventually_physical_arena (b : JointSchedule s (E+1) d Q A B j)
    (f : ℕ → ℕ) (hf : PolynomiallyBounded f) (c k : ℕ)
    {pc μ g : ℕ} {Qstate Γ : Type} [Fintype Qstate]
    (P : TeamOpcode.Program pc 64 32 8) (lib : Fin 8 → TeamSite.Macro Qstate Γ μ g)
    (physical : UniversalMachine.Program) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      let T := f (adviceScale b.σ b.ρ n)
      let W := b.physical.word n
      let R := b.physical.teamsPred n+1
      let link := b.physical.link n
      ∀ {l size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
        {common : CommonField G aux q l size ord} (chart : AdvisedBranch common)
        [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
        (reader : ChosenReader chart R r (b.physical.multBits n) (b.physical.tally n) W (T+6)),
        reader.charge ≤ c*(T+1)^k → ∀ header ≤ r*link,
        let free := FieldProcessor.freeWidth physical s.α 32 64 r W n
        let arena : StartupArena := ⟨R,r,TeamContraction.entryLiteral physical (W+1) n
          (prefixCapacity r 32 64 W n+1+free),link,header,reader.packetBitCount⟩
        reader.packetBitCount ≤ r ∧ arena.next < r*n ∧ arena.next+r*n < 2^W := by
  have α0 : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have τ0 : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have hx : 0 < (s.τ:ℝ)/5 := by positivity
  have hxa : (s.τ:ℝ)/5 ≤ (s.α:ℝ) := by linarith [s.tau_small]
  filter_upwards [b.physical.eventually_nativePackets (G := G) (aux := aux) (q := q) f hf c k 1,
    (b.program.table P lib physical).stretched b.rho_omega.le,b.eventually_word_capacity 1 1,
    b.eventually_lengths 0,StartupArena.eventually_fits hx hxa,eventually_ge_atTop 1]
    with n pkt tables words sizes alloc hn
  intro r T W R link l size ord common chart prime alg reader charge header hheader free arena
  have geo := tables (b.physical.teamsPred n)
  have hfree : arena.literal = literal s.α n := geo.literalSize
  let loc : ReaderPlacement W := ⟨0,0,0,0,0,0,0,0,fun _ => 0⟩
  have hp := pkt chart reader charge 0 0 0 0 0 loc.extension
  change 1*((reader.packetAt loc).bits.length+_+_+1+_) < r at hp
  rw [one_mul,reader.packetAt_length] at hp
  have copied : reader.packetBitCount ≤ r := by omega
  have big := sizes.teams.1
  have pos : 1 ≤ block ((s.τ:ℝ)/5) n := by
    apply Nat.le_floor
    simpa only [Nat.cast_one] using Real.one_le_rpow (by exact_mod_cast hn : 1 ≤ (n:ℝ))
      (show 0 ≤ 1-(s.τ:ℝ)/5/3 by linarith [s.tau_small,s.alpha_small])
  have hlink : link = TeamScales.link ((s.τ:ℝ)/5) R n := by
    dsimp [link,R]
    rw [(b.sizes hn).1]
    rfl
  have hfit := alloc r R header reader.packetBitCount W (stretch_one ..) big
    (hlink ▸ hheader) (copied.trans (Nat.le_mul_of_pos_right _ pos)) words.1
  have eq : arena = (⟨R,r,literal s.α n,TeamScales.link ((s.τ:ℝ)/5) R n,
      header,reader.packetBitCount⟩ : StartupArena) := by
    change (⟨R,r,arena.literal,link,header,reader.packetBitCount⟩ : StartupArena) = _
    rw [hfree,hlink]
  exact ⟨copied,eq.symm ▸ hfit⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalNativeTimedScaleModes
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamScales TeamSite Filter
open FieldProcessor (Scale freeWidth)
open scoped Classical BigOperators

/-- Any calibrated geometry for this timed executable gives the packet identity,
using a threshold independent of its team counts, word width and sorter depth. -/
theorem eventually_modes_of_geometry {Q Γ : Type} [Fintype Q] {m g : ℕ} {ξ η : ℝ}
    (hξ : 0 < ξ) (small : ξ ≤ 1) (eta : η ≤ 1-ξ) (eval : Code) (he : eval.withoutAccept = true)
    (lib : Fin 8 → Macro Q Γ m g) (mark : Fin 8 → Γ) (distinct : ∀ j, (lib j).alphabet.blank ≠ mark j) :
    ∀ᶠ t : ℕ in atTop, ∀ (α : ℝ) (R r w e : ℕ), 0 < r → R+1 ≤ width (t+1) η →
    ∀ geo : Scale (TimedProcessor.machine (withStartup eval).program lib mark)
      ((withStartup eval).slots+1) 64 32 α ξ r (t+1) R w e, PacketModesAtScale eval lib mark geo := by
  filter_upwards [eventually_sewn_packet_modes hξ small eta eval he lib mark distinct] with t modes
  intro α R r w e hr exterior geo pub reg advice free d pack args pin S G fitted
  have hH : block ξ (t+1) ≤ t+1 := by
    have localCap := geo.baseline.rowCapacity
    have fit := geo.baseline.localSort
    omega
  exact modes R r w _ d e S pack geo.fits hr geo.baseline geo.widened geo.dimensions
    geo.comparators hH exterior le_rfl args pin fitted (fun ext u j =>
      TimedProcessor.scaleInput (withStartup eval).program lib mark geo (S.withPacket pack) u j pin ext
        (args u).ibase (args u).hbase (args u).starbase)

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalNativeTimedArena
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator TeamSite TeamScales
open FieldProcessor (Scale freeWidth)
open scoped Classical BigOperators

/-- The true allocated public word bank satisfies all eight readout conditions on
the actual wiring. This includes the advised reference offset and disjoint copies. -/
theorem fitted_programArena {pc routines R r w a d link n e : ℕ}
    (physical : UniversalMachine.Program) (P : TeamOpcode.Program pc 64 32 routines)
    (S : SiteData R r 64 32 w a) (fit : fitsWith physical 64 32 r w a R link n e)
    (header copied : ℕ) (u : Fin (R+1)) (p : ReferencePacket w d) (extra : Arg → Word w)
    (three : 2 < R+1) (hdr : 0 < header) (cap : header ≤ r*link)
    (length : p.bits.length ≤ copied) (copies : copied ≤ r) :
    let A := programArena physical R r w n a link header copied
    let off := adviceOffsetWith physical r 32 64 w n
    let B := A.operands u off p
    let G := wiringWith physical P S d link n e fit
    A.next < 2^w → (A.unitAddresses off p).Fitted G u p (B.bank extra) off := by
  intro A off B G ceiling
  have pos := hdr.trans_le cap
  have slot : off < A.literal := by
    dsimp [A,off,programArena,adviceOffsetWith,entryLiteral]
    omega
  have all := A.fits u off p three (Nat.pos_of_mul_pos_right pos) ((Nat.zero_le _).trans_lt slot)
    (Nat.pos_of_mul_pos_left pos) hdr (Nat.mul_comm r link ▸ cap) slot length copies ceiling
  have frame : ((B.bank extra) 0).val = A.frame := B.frameBase_word extra all.1
  constructor
  · exact B.packetFrame extra all.1
  · rw [frame]; exact all.2.1
  · rw [frame]; exact all.2.2.1
  · rw [frame]; exact all.2.2.2.1
  · rfl
  · exact length
  · rfl
  · left
    change A.dense+p.offset+d ≤ A.dense+copied
    rw [p.bits_length] at length
    omega

variable {Q Γ : Type} [Fintype Q] {m g r n R w e d : ℕ} {α ξ : ℝ}
variable (eval : Code) (lib : Fin 8 → Macro Q Γ m g) (mark : Fin 8 → Γ)
variable (geo : Scale (TimedProcessor.machine (withStartup eval).program lib mark)
  ((withStartup eval).slots+1) 64 32 α ξ r n R w e)

/-- Instantiate the true bank and disjoint addressed ranges on the timed scale. -/
theorem PacketModesAtScale.allocated (modes : PacketModesAtScale eval lib mark geo)
    (header copied : ℕ) (pack : Fin (R+1) → ReferencePacket w d)
    (three : 2 < R+1) (hdr : 0 < header) (cap : header ≤ r*link ξ (R+1) n)
    (length : ∀ u, (pack u).bits.length ≤ copied) (copies : copied ≤ r) :
    let physical := TimedProcessor.machine (withStartup eval).program lib mark
    let free := freeWidth physical α 32 64 r w n
    let A := programArena physical R r w n free (link ξ (R+1) n) header copied
    A.next < 2^w → AllocatedPacketModes eval lib mark geo header copied pack := by
  intro physical free A ceiling extra reg fields pin pub S G
  let off := adviceOffsetWith physical r 32 64 w n
  let args := fun u => A.unitAddresses off (pack u)
  apply modes pub reg (fun _ _ => false) fields pack args pin
  intro u
  exact fitted_programArena physical (withStartup eval).program (S.withPacket pack) geo.fits
    header copied u (pack u) (extra u) three hdr cap (length u) copies ceiling

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISASignedAssembly
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally

private theorem header_returns (n bits : ℕ) : (CubeHeaderInstall.install n bits).withoutAccept = true := by
  have rep (op : VPVNP.BurstRAM.PrivateRAM.BinaryOp) (x y : Reg) (k : ℕ) :
      (CubeHeaderInstall.repeatOp op x y k).withoutAccept = true := by
    induction k <;> simp [CubeHeaderInstall.repeatOp,Code.withoutAccept, *]
  simp only [CubeHeaderInstall.install,CubeHeaderInstall.volumeCode,Code.withoutAccept,
    rep,show CubeHeaderInstall.setup.withoutAccept = true by decide,
    show HeaderInstall.width.withoutAccept = true by decide,
    show CubeHeaderInstall.nextWidth.withoutAccept = true by decide,
    show (Packing.Directory.ISA.pushWords CubeHeaderInstall.columns).withoutAccept = true by decide,Bool.and_self]

/-- The entire schedule returns to its caller on each admitted group table. -/
theorem scheduleGroups_returns (n bits : ℕ) : (scheduleGroups n bits).withoutAccept=true := by
  simp only [scheduleGroups,Code.block,Code.withoutAccept,header_returns,
    show LabelIndex.directoryProgram.withoutAccept=true by decide,
    show NativeIntervals.prepare.withoutAccept=true by decide,show CubePowers.install.withoutAccept=true by decide,
    show HeaderDecode.program.withoutAccept=true by decide,show CubeLengths.minimum.withoutAccept=true by decide,
    show GroupWeights.checkedSchedule.withoutAccept=true by decide,show CellBanks.install.withoutAccept=true by decide,
    show PairDirectory.directory.withoutAccept=true by decide,show Transmission.DataWriter.program.withoutAccept=true by decide,
    show SharedRows.program.withoutAccept=true by decide,Bool.and_self]

/-- The compact cell inputs and their reported counts are prepared before private dispatch. -/
theorem signedInputs_returns {n b h K s : ℕ} (id : TableEntry n b h K s → ℕ) {ownedGroups : Code}
  (hg : ownedGroups.withoutAccept = true) : (signedInputs id ownedGroups).withoutAccept=true := by
  simp only [signedInputs,signedInputPrefix,List.cons_append,List.nil_append,Code.block,Code.withoutAccept,(CubeConstants.install_unsigned id).2,hg,
    show Packing.BundleDirectory.program.withoutAccept=true by decide,
    show DiagonalTallyCellReports.prepareCellReports.withoutAccept=true by decide,
    show Padding.verify.withoutAccept=true by decide,show HostScatter.program.withoutAccept=true by decide,
    show CellControlRows.program.withoutAccept=true by decide,show TypedTaskBuilder.program.withoutAccept=true by decide,
    show CellPacket.Supplement.Batch.entry.withoutAccept=true by decide,show TypedBatch.entry.withoutAccept=true by decide,
    show FragmentRows.program.withoutAccept=true by decide,show FragmentBucket.program.withoutAccept=true by decide,
    show SparseExterior.prepare.withoutAccept=true by decide,
    Bool.and_self]

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISASignedProgram
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA

private theorem mode_program_returns (xs : List Mode) : (program xs).withoutAccept = true := by
  have hc (a : Mode) : a.code.withoutAccept=true := by cases a <;> rfl
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [program,Code.withoutAccept,hc,ih,Bool.and_self]

private theorem scan_returns (key : Reg) (advance : Code) (ha : advance.withoutAccept=true)
    {k : ℕ} (branches : Fin k → Code) (hb : ∀ j,(branches j).withoutAccept=true) :
    (OAI.Computability.BorderVNP.Cube.Scatter.scan key advance branches).withoutAccept=true := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [OAI.Computability.BorderVNP.Cube.Scatter.scan,Code.withoutAccept,hb,ha,ih (branches ∘ Fin.succ) (fun j ↦ hb j.succ),Bool.and_self]

private theorem lookup_returns (idx : OAI.Computability.BorderVNP.Cube.Scatter.Indexing) {k : ℕ} (branches : Fin k → Code)
    (hb : ∀ j,(branches j).withoutAccept=true) : (Indexing.lookup idx branches).withoutAccept=true := by
  have ha : (Indexing.advance idx).withoutAccept=true := by cases idx <;> rfl
  simp only [Indexing.lookup,Code.withoutAccept,scan_returns _ _ ha _ hb,Bool.and_self]

/-- Every compiled packet layout and the full selector dispatch return to the
enclosing group scan, including the final selector comparison. -/
theorem ownedPacket_returns (n b h K s : ℕ) : (ownedPacket n b h K s).withoutAccept=true := by
  have dp : (scatterPacket n b h K s).withoutAccept=true := by
    unfold scatterPacket dispatch
    apply lookup_returns
    intro k
    apply lookup_returns
    intro i
    simp only [OAI.Computability.BorderVNP.Cube.Scatter.ownerCode,Code.withoutAccept,mode_program_returns,Bool.and_self]
  simp only [ownedPacket,ownedPrefix,copySelectors,Code.withoutAccept,dp,mode_program_returns,
    show startPacket.withoutAccept=true by decide,show decodeOwner.withoutAccept=true by decide,Bool.and_self]

end Cube.Scatter

namespace Cube.TeamRows

open RoutingISA BorderVNP.Cube.Scatter

/-- The complete two-sided traversal contains only returning or rejecting
instructions, regardless of the dimension and the fixed finite cube tables. -/
theorem ownedGroups_returns (n b h K s : ℕ) : (ownedGroups n b h K s).withoutAccept=true := by
  have pf (k : ℕ) : (Owned.packetFilter k).withoutAccept=true := by
    induction k with
    | zero => rfl
    | succ k ih => change (true && ((Owned.packetFilter k).withoutAccept && true))=true; rw [ih]; rfl
  have sf (k : ℕ) : (OAI.Computability.BorderVNP.RoutingISA.Owned.singleTail k).withoutAccept=true := by
    induction k with
    | zero => rfl
    | succ k ih => change (true && (true && (OAI.Computability.BorderVNP.RoutingISA.Owned.singleTail k).withoutAccept))=true; rw [ih]; rfl
  have pc : (Owned.packetCandidate n).withoutAccept=true := by
    change (true && (Owned.packetFilter n).withoutAccept) = true
    rw [pf]; rfl
  have sc : (Owned.singleCandidate n).withoutAccept=true := by
    change (true && (true && (OAI.Computability.BorderVNP.RoutingISA.Owned.singleTail n).withoutAccept)) = true
    rw [sf]; rfl
  have lit (x : ℕ) : (Constants.literal (Constants.digits x)).withoutAccept=true :=
    (Constants.literal_unsigned _).2
  have pa : (OwnedRowSetup.parameters n b h K s).withoutAccept=true := by
    simp only [OwnedRowSetup.parameters,Code.block,Code.withoutAccept,lit,Bool.and_self]
  have ph (x : ℕ) : (LocalRow.pushLiteral x).withoutAccept=true := by
    simp only [LocalRow.pushLiteral,Code.withoutAccept,lit,show (LocalRow.push 58).withoutAccept=true by decide,Bool.and_self]
  simp only [ownedGroups,startVertices,finishVertices,scan,body,select,strictRole,diagonalRole,
    OwnedStages.strictSide,OwnedStages.diagonalSide,OwnedStages.strictScatter,OwnedStages.packetStage,
    OwnedStages.doubleStage,OwnedStages.singleStage,OwnedRowSetup.packet,OwnedVertex.vertexRow,
    Owned.rowLoop,LocalRow.strictChecked,LocalRow.diagonalChecked,LocalRow.setup,LocalRow.prime,LocalRow.metadata,
    DeclaredRow.strict,SingleTally.oriented,SingleTally.row,Code.block,Code.withoutAccept,pc,sc,pa,
    ownedPacket_returns,ph,Bool.and_self,Bool.and_true,Bool.true_and]
  rfl

end Cube.TeamRows

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalNativeSignedTags
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open BorderVNP.Cube BorderVNP.Cube.Tally VPVNP.BurstRAM

/-- Acceptance occurs at the end of the whole fixed evaluation body. -/
theorem signedBody_withoutAccept {n b h K s : ℕ} (id : TableEntry n b h K s → ℕ) :
    (signedBody id).withoutAccept = true := by
  have input := signedInputs_returns id (TeamRows.ownedGroups_returns n b h K s)
  simp only [signedBody,evaluate,Code.block,Code.withoutAccept,scheduleGroups_returns,input,
    show preparePins.withoutAccept = true by decide,show epochPlacement.withoutAccept = true by decide,
    show Packing.Directory.ISA.program.withoutAccept = true by decide,show route.withoutAccept = true by decide,
    show callOwnedCells.withoutAccept = true by decide,show signedOccurrences.withoutAccept = true by decide,
    show DiagonalTallyRAM.complete.withoutAccept = true by decide,show leadEntry.withoutAccept = true by decide,
    Bool.and_self]

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalNativeTimedArenaSchedule
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open VPVNP BurstRAM TeamScales TeamContraction TeamContraction.ProcessorSlots
open Branch Crossing MvPolynomial RoutingISA RoutingISA.Evaluator TeamSite Filter
open FieldProcessor (Scale freeWidth)
open scoped Classical BigOperators

variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {G : PaidIdentity F D m}
variable {S : PackedHistoryCircuit.Normalized.SiteSchedule G}
variable {a extra E d Q A B j : ℕ} {s : EpochScales S a extra}
variable {ι : Type} [Fintype ι] {aux : ι → F} {q : ℕ}

set_option maxRecDepth 4500 in
/-- On the true joint length sequence, the selected residue reader's packet and
the ordinary scalar bank fit on every team. Its sewn contraction therefore has
exactly the reference and positive evaluator terms, simultaneously for every chart,
placement of the remaining evaluator fields, private site descriptions and live pin. -/
theorem JointSchedule.eventually_chosen_packet_modes (b : JointSchedule s (E+1) d Q A B j)
    (f : ℕ → ℕ) (hf : PolynomiallyBounded f) (c k : ℕ)
    {Qstate Γ : Type} [Fintype Qstate] {μ g : ℕ} (eval : Code) (he : eval.withoutAccept = true)
    (lib : Fin 8 → Macro Qstate Γ μ g) (mark : Fin 8 → Γ) (distinct : ∀ i, (lib i).alphabet.blank ≠ mark i) :
    let P := (withStartup eval).program
    let physical := TimedProcessor.machine P lib mark
    let ξ := (s.τ:ℝ)/5
    ∀ᶠ t : ℕ in atTop, let n := t+1
      let r := stretch b.ρ n
      let H := b.physical
      let W := H.word n
      let R := H.teamsPred n
      let T := f (adviceScale b.σ b.ρ n)
      let e := Wires.sortExponent (block ξ n)
      ∃ geo : Scale physical ((withStartup eval).slots+1) 64 32 s.α ξ r n R W e,
      ∀ {l size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
        {common : CommonField G aux q l size ord} (chart : AdvisedBranch common)
        [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
        (reader : ChosenReader chart (R+1) r (H.multBits n) (H.tally n) W (T+6)),
        reader.charge ≤ c*(T+1)^k → ∀ (L : Routing.WireLayout (R+1) r (H.link n)), 0 < L.header →
        let free := freeWidth physical s.α 32 64 r W n
        let arena := programArena physical R r W n free (link ξ (R+1) n) L.header reader.packetBitCount
        ∀ (valuation entry totals : Fin (R+1) → ℕ) (extension : Fin (R+1) → Fin 81 → Word W),
          AllocatedPacketModes eval lib mark geo L.header reader.packetBitCount
            (fun u => reader.packetAt (ReaderPlacement.inArena arena (valuation u) (entry u) (totals u) (extension u))) := by
  intro P physical ξ
  have τpos : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have positive : 0 < ξ := by dsimp [ξ]; positivity
  have small : ξ ≤ 1 := by dsimp [ξ]; linarith [s.tau_small,s.alpha_small]
  have eta : 2*(s.α:ℝ) ≤ 1-ξ := by dsimp [ξ]; linarith [s.tau_small,s.alpha_small]
  filter_upwards [eventually_modes_of_geometry positive small eta eval he lib mark distinct,
    (tendsto_add_atTop_nat 1).eventually ((b.program.table P lib physical).stretched b.rho_omega.le),
    (tendsto_add_atTop_nat 1).eventually (b.eventually_lengths 0),
    (tendsto_add_atTop_nat 1).eventually (b.eventually_physical_arena (G:=G) (aux:=aux) (q:=q) f hf c k P lib physical)]
    with t modes tables sizes room
  intro n r H W R T e
  have hn : 1 ≤ n := Nat.succ_pos t
  have teamBound : R+1 ≤ width n (2*(s.α:ℝ)) := Nat.le_floor sizes.teams.2
  have linkEq : H.link n = link ξ (R+1) n := by
    dsimp only [H,R,ξ]
    rw [(b.sizes hn).1]
    rfl
  have geo : Scale physical ((withStartup eval).slots+1) 64 32 s.α ξ r n R W e := tables R
  have identity := modes s.α R r W e (stretch_one ..) teamBound geo
  refine ⟨geo,?_⟩
  intro l size ord common chart prime alg reader charge L hdr free arena valuation entry totals extension
  have three := L.three
  let edge : Routing.Block (R+1) := ⟨(⟨0,by omega⟩,⟨1,by omega⟩),Nat.zero_lt_one⟩
  have hcap : L.header ≤ r*H.link n := by have := L.fits edge; omega
  obtain ⟨copies,_,ceiling⟩ := room chart reader charge L.header hcap
  have allocated : arena.next+r*n < 2^W := by
    dsimp only [arena,programArena]
    rw [←linkEq]
    exact ceiling
  exact identity.allocated eval lib mark geo L.header reader.packetBitCount _
    three hdr (linkEq ▸ hcap) (fun u => (reader.packetAt_length _).le) copies
    ((Nat.le_add_right arena.next (r*n)).trans_lt allocated)

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalJointExterior
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM UniversalMachine RoutingISA RoutingISA.Evaluator CompactMachine CellMacro.Generator BorderVNP.Cube
open scoped Classical BigOperators

variable {R r t d link inner n w : ℕ} {Edge : Type}

/-- A shared assignment that fails even one real startup comparison has
zero contribution to the positive mode. -/
theorem positive_mask_reject (physical : Program) {a e : ℕ} (eval : Code) (mac : TeamOpcode.Macros w 8)
    (data : SiteData R r 64 32 w a) (pack : Fin (R+1) → ReferencePacket w d)
    (fit : fitsWith physical 64 32 r w a R link n e) (args : Fin (R+1) → UnitAddresses)
    (pin : Fin d → Bool) (he : eval.withoutAccept = true) :
    let G := wiringWith physical (withStartup eval).program (data.withPacket pack) d link n e fit
    (∀ u, (args u).Fitted G u (pack u) (data.publicWords u) (adviceOffsetWith physical r 32 64 w n)) →
    (∀ u, packetUnitBudget (args u).advice.count w (G.transferFrame u (args u).header (args u).dst)
      (G.pinLayout u (args u).ibase (args u).hbase (args u).starbase) ≤ data.limit.val) →
    ∀ ext, ¬ PositiveExterior G args pin w ext → (∏ u, positiveMaskedNativeValue G eval mac data.publicWords
      data.registers args pin data.limit.val data.burst.val (n^25) ext u) = 0 := by
  intro G ready time ext bad
  by_contra h
  apply bad
  intro u
  have nz : positiveMaskedNativeValue G eval mac data.publicWords data.registers args pin data.limit.val
      data.burst.val (n^25) ext u ≠ 0 := fun hz => h (Finset.prod_eq_zero (Finset.mem_univ u) hz)
  have tag : modeTag (w:=w) G args pin ext u ≠ 0 := fun z => nz (ite_eq_left z)
  refine ⟨tag,packetNative_guarded physical eval mac data pack fit args pin ext u he (ready u) (time u) ?_⟩
  simpa only [positiveMaskedNativeValue,ite_eq_right tag] using nz

variable {dim box lanes selectors symbols : ℕ} {id : TableEntry dim box lanes selectors symbols → ℕ} {gen : Fragment IO}

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalNativeTimedArenaReject
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamScales TeamSite Filter
open FieldProcessor (Scale freeWidth)
open scoped Classical BigOperators

set_option maxRecDepth 4000

variable {Q Γ : Type} [Fintype Q] {m g r n R w e d : ℕ} {α ξ : ℝ}
variable (eval : Code) (lib : Fin 8 → Macro Q Γ m g) (mark : Fin 8 → Γ)
local notation "P" => Code.program (withStartup eval)
local notation "physical" => TimedProcessor.machine P lib mark
local notation "a" => freeWidth physical α 32 64 r w n
local notation "l" => link ξ (R+1) n
local notation "off" => adviceOffsetWith physical r 32 64 w n
variable (geo : Scale (TimedProcessor.machine (withStartup eval).program lib mark) ((withStartup eval).slots+1) 64 32 α ξ r n R w e)
variable (header copied : ℕ) (pack : Fin (R+1) → ReferencePacket w d)
local notation "arena" => programArena physical R r w n a l header copied
local notation "args" => fun u : Fin (R+1) => StartupArena.unitAddresses arena off (pack u)
local notation "encoded" => fun (extra : Fin (R+1) → Arg → Word w) u =>
  PacketOperands.bank (StartupArena.operands arena u off (pack u)) (extra u)

theorem AllocatedPacketReady.rejects (he : eval.withoutAccept = true)
    (ready : AllocatedPacketReady eval lib mark geo header copied pack) :
    AllocatedPacketRejects eval lib mark geo header copied pack := by
  intro S extra words ticksEq pin G
  apply positive_mask_reject physical eval (TeamSiteEvents.macros lib (n^25+1)) S pack geo.fits args pin he
  · intro u
    rw [words]
    exact (ready S extra u).1
  · intro u
    rw [ticksEq]
    exact (ready S extra u).2

/-- A single length threshold gives local readiness of every fitted packet arena.
The time estimate uses the full measured startup, broadcast and unit path. -/
theorem eventually_allocatedPacketReady {ξ η : ℝ} (hξ : 0 < ξ) (small : ξ ≤ 1) (eta : η ≤ 1-ξ) :
    ∀ᶠ n : ℕ in atTop, ∀ {α : ℝ} {R r w e d : ℕ} (geo : Scale physical ((withStartup eval).slots+1)
      64 32 α ξ r n R w e) (header copied : ℕ) (pack : Fin (R+1) → ReferencePacket w d),
      2 < R+1 → (R+1:ℕ) ≤ (n:ℝ)^η → 0 < header → header ≤ r*link ξ (R+1) n →
      (∀ u, (pack u).bits.length ≤ copied) → copied ≤ r →
      let free := freeWidth physical α 32 64 r w n
      let A := programArena physical R r w n free (link ξ (R+1) n) header copied
      A.next < 2^w → AllocatedPacketReady eval lib mark geo header copied pack := by
  filter_upwards [eventually_packetUnitBudget_le_ticks hξ small eta] with n budget
  intro α R r w e d geo header copied pack three teams hdr cap length copies free A ceiling S extra u G addr
  have h := fitted_programArena physical P (S.withPacket pack) geo.fits header copied u (pack u) (extra u)
    three hdr cap (length u) copies ceiling
  exact ⟨h,budget w d _ (pack u) addr.advice (G.transferFrame u addr.header addr.dst)
    (G.pinLayout u addr.ibase addr.hbase addr.starbase) h.physical rfl teams h.packet h.gather.count rfl⟩

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalNativeTimedArenaChecks
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open VPVNP BurstRAM TeamScales TeamContraction TeamContraction.ProcessorSlots
open Branch Crossing MvPolynomial RoutingISA RoutingISA.Evaluator TeamSite Filter
open FieldProcessor (Scale freeWidth)
open scoped Classical BigOperators

variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {G : PaidIdentity F D m}
variable {S : PackedHistoryCircuit.Normalized.SiteSchedule G}
variable {a extra E d Q A B j : ℕ} {s : EpochScales S a extra}
variable {ι : Type} [Fintype ι] {aux : ι → F} {q : ℕ}

set_option maxRecDepth 4500 in
/-- On the true joint length sequence, the selected residue reader's packet and
the ordinary scalar bank fit on every team. Its sewn contraction therefore has
exactly the reference and positive evaluator terms, simultaneously for every chart,
placement of the remaining evaluator fields, private site descriptions and live pin. -/
theorem JointSchedule.eventually_chosen_packet_checks (b : JointSchedule s (E+1) d Q A B j)
    (f : ℕ → ℕ) (hf : PolynomiallyBounded f) (c k : ℕ)
    {Qstate Γ : Type} [Fintype Qstate] {μ g : ℕ} (eval : Code) (he : eval.withoutAccept = true)
    (lib : Fin 8 → Macro Qstate Γ μ g) (mark : Fin 8 → Γ) (distinct : ∀ i, (lib i).alphabet.blank ≠ mark i) :
    let P := (withStartup eval).program
    let physical := TimedProcessor.machine P lib mark
    let ξ := (s.τ:ℝ)/5
    ∀ᶠ t : ℕ in atTop, let n := t+1
      let r := stretch b.ρ n
      let H := b.physical
      let W := H.word n
      let R := H.teamsPred n
      let T := f (adviceScale b.σ b.ρ n)
      let e := Wires.sortExponent (block ξ n)
      ∃ geo : Scale physical ((withStartup eval).slots+1) 64 32 s.α ξ r n R W e,
      ∀ {l size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
        {common : CommonField G aux q l size ord} (chart : AdvisedBranch common)
        [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
        (reader : ChosenReader chart (R+1) r (H.multBits n) (H.tally n) W (T+6)),
        reader.charge ≤ c*(T+1)^k → ∀ (L : Routing.WireLayout (R+1) r (H.link n)), 0 < L.header →
        let free := freeWidth physical s.α 32 64 r W n
        let arena := programArena physical R r W n free (link ξ (R+1) n) L.header reader.packetBitCount
        ∀ (valuation entry totals : Fin (R+1) → ℕ) (extension : Fin (R+1) → Fin 81 → Word W),
          let pack := fun u => reader.packetAt (ReaderPlacement.inArena arena (valuation u) (entry u) (totals u) (extension u))
          AllocatedPacketModes eval lib mark geo L.header reader.packetBitCount pack ∧
          AllocatedPacketReady eval lib mark geo L.header reader.packetBitCount pack ∧
          AllocatedPacketRejects eval lib mark geo L.header reader.packetBitCount pack := by
  intro P physical ξ
  have τpos : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have positive : 0 < ξ := by dsimp [ξ]; positivity
  have small : ξ ≤ 1 := by dsimp [ξ]; linarith [s.tau_small,s.alpha_small]
  have eta : 2*(s.α:ℝ) ≤ 1-ξ := by dsimp [ξ]; linarith [s.tau_small,s.alpha_small]
  filter_upwards [b.eventually_chosen_packet_modes (aux:=aux) (q:=q) f hf c k eval he lib mark distinct,
    (tendsto_add_atTop_nat 1).eventually (eventually_allocatedPacketReady eval lib mark positive small eta),
    (tendsto_add_atTop_nat 1).eventually (b.eventually_lengths 0),
    (tendsto_add_atTop_nat 1).eventually (b.eventually_physical_arena (G:=G) (aux:=aux) (q:=q) f hf c k P lib physical)]
    with t offered checks sizes room
  intro n r H W R T e
  have hn : 1 ≤ n := Nat.succ_pos t
  have linkEq : H.link n = link ξ (R+1) n := by
    dsimp only [H,R,ξ]
    rw [(b.sizes hn).1]
    rfl
  obtain ⟨geo,modes⟩ := offered
  refine ⟨geo,?_⟩
  intro l size ord common chart prime alg reader charge L hdr free arena valuation entry totals extension pack
  have identity := modes chart reader charge L hdr valuation entry totals extension
  have three := L.three
  let edge : Routing.Block (R+1) := ⟨(⟨0,by omega⟩,⟨1,by omega⟩),Nat.zero_lt_one⟩
  have hcap : L.header ≤ r*H.link n := by have := L.fits edge; omega
  obtain ⟨copies,_,ceiling⟩ := room chart reader charge L.header hcap
  have allocated : arena.next+r*n < 2^W := by
    dsimp only [arena,programArena]
    rw [←linkEq]
    exact ceiling
  have ready := checks geo L.header reader.packetBitCount pack three sizes.teams.2 hdr
    (linkEq ▸ hcap) (fun u => (reader.packetAt_length _).le) copies
    ((Nat.le_add_right arena.next (r*n)).trans_lt allocated)
  exact ⟨identity,ready,ready.rejects eval lib mark geo L.header reader.packetBitCount pack he⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalFixedSignedSites
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open VPVNP BurstRAM Branch Crossing TeamScales TeamContraction TeamContraction.ProcessorSlots
open RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine TeamSite Filter _root_.OAI.Computability.BorderVNP.Cube
open FieldProcessor (Scale freeWidth)
open scoped Classical BigOperators

variable {D m : ℕ} {F K : Type*} [Field F] [Field K] (G : PaidIdentity F D m) (cube : FixedCube K)

local notation "entries" => TableEntry cube.pred cube.b cube.h cube.copies cube.width

set_option maxRecDepth 4500 in
/-- All sufficiently large lengths simultaneously support the genuine fixed
signed program, sparse private library and both checked startup modes.
The uniform cutoff precedes the common advice field and every later reader. -/
theorem JointSchedule.reductionHelper24d446f98de2 [NeZero D]
    {S : PackedHistoryCircuit.Normalized.SiteSchedule G} {extra E d Q A B j : ℕ}
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule s (E+1) d Q A B j)
    (φ : K →+* F) (q : ℕ) (f : ℕ → ℕ) (hf : PolynomiallyBounded f) (c k : ℕ) :
    ∀ᶠ t : ℕ in atTop, SignedSitesAt G cube b φ q f c k (t+1) := by
  exact b.eventually_chosen_packet_checks (G := G) (aux := φ ∘ cube.table) (q := q) f hf c k
    (signedBody (cube.cubeID G)) (signedBody_withoutAccept _) (siteLibrary SparseExterior.driver)
    (fun _ => some false) (fun _ => (by decide : (none : Option Bool) ≠ some false))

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
open VPVNP BurstRAM Branch Crossing TeamScales TeamContraction TeamContraction.ProcessorSlots
open RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine TeamSite Filter _root_.OAI.Computability.BorderVNP.Cube
open FieldProcessor (Scale freeWidth)
open scoped Classical BigOperators
variable {D m : ℕ} {F K : Type*} [Field F] [Field K] (G : PaidIdentity F D m) (cube : FixedCube K)
local notation "entries" => TableEntry cube.pred cube.b cube.h cube.copies cube.width
set_option maxRecDepth 4500 in
theorem solution [NeZero D]
    {S : PackedHistoryCircuit.Normalized.SiteSchedule G} {extra E d Q A B j : ℕ}
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule s (E+1) d Q A B j)
    (φ : K →+* F) (q : ℕ) (f : ℕ → ℕ) (hf : PolynomiallyBounded f) (c k : ℕ) :
    ∀ᶠ t : ℕ in atTop, SignedSitesAt G cube b φ q f c k (t+1) := by
  first
  | exact @OAI.Computability.BorderVNP.Diagonal.JointSchedule.reductionHelper24d446f98de2
  | apply OAI.Computability.BorderVNP.Diagonal.JointSchedule.reductionHelper24d446f98de2 <;> assumption
end
