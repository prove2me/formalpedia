-- Prove2me | solution 1 for OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.SelectedSchedule.eventually_native_seed
-- status  : ACCEPTED   (prove)
-- author  : @plainreed
-- created : 2026-12-08T19:30:50.769756+00:00
-- url     : https://prove2.me/submissions/74c6d284-9499-4052-ba57-eb27c7237e94

import Mathlib
import Definitions.hex_1e.hex_55.Def_BorderChosen433D01
import Definitions.hex_c2.hex_b1.Def_BorderChosen433D02
import Definitions.hex_0c.hex_29.Def_BorderChosen433D03
import Definitions.hex_e4.hex_fa.Def_BorderMachine433D01
import Definitions.hex_0a.hex_62.Def_BorderMachine433D02
import Definitions.hex_29.hex_51.Def_BorderPhysical433D01
import Definitions.hex_e5.hex_f7.Def_BorderPhysical433D02
import Definitions.hex_a9.hex_2e.Def_BorderSite433
import Definitions.hex_ff.hex_b6.Def_BorderStretchReader433
import Theorems.hex_82.hex_14.Thm_OAI_Computability_BorderVNP_PackedHistoryCircuit_Normalized_SelectedSchedule_eventually_measured_seed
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

-- OAI.Computability.VPVNP.CompressionParameters
section

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression

/-- Every positive choice of the block exponent yields arbitrarily many blocks
at sufficiently large input lengths. -/
theorem tendsto_blockCount {θ : ℝ} (hθ : 0 < θ) :
    Filter.Tendsto (blockCount θ) Filter.atTop Filter.atTop :=
  tendsto_nat_floor_atTop.comp (Filter.Tendsto.const_mul_atTop hθ
    ((Real.tendsto_logb_atTop (by norm_num : 1 < (2 : ℝ))).comp tendsto_natCast_atTop_atTop))

end Compression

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

/-- Choose the exponent of the admissible team size after fixing all logarithmic costs.
The estimate includes the rounding needed to store the words. In §7.1 one uses
`γ = Δ/100` and the largest of the finitely many total degrees of these costs. -/
theorem exists_polylog_budget (D : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r →
      (r : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ ω) → ((logWidth r n : ℝ) ^ D) ≤ (n : ℝ) ^ γ := by
  let ω : ℝ := γ / (2 * ((D : ℝ) + 1))
  have hω : 0 < ω := by dsimp [ω]; positivity
  have hbudget : 2 * ω * D ≤ γ := by
    have hden : 0 < 2 * ((D : ℝ) + 1) := by positivity
    have heq : ω * (2 * ((D : ℝ) + 1)) = γ := div_mul_cancel₀ γ hden.ne'
    linarith
  have hlog := ((isLittleO_log_rpow_atTop hω).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).def (Real.log_pos (by norm_num : 1 < (2 : ℝ)))
  refine ⟨ω, hω, ?_⟩
  filter_upwards [hlog, eventually_rpow_gap (show ω < 2 * ω by linarith) 4,
    eventually_ge_atTop 1] with n hl hlarge hn
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos := zero_lt_one.trans_le hn'
  have hnω : 1 ≤ (n : ℝ) ^ ω := Real.one_le_rpow hn' hω.le
  have hl' : Real.logb 2 n ≤ (n : ℝ) ^ ω := by
    apply (div_le_iff₀ (Real.log_pos (by norm_num : 1 < (2 : ℝ)))).mpr
    simpa only [Function.comp_apply, Real.norm_of_nonneg (Real.log_nonneg hn'),
      Real.norm_of_nonneg (Real.rpow_nonneg hnpos.le ω), mul_comm] using hl
  intro r hr hrmax
  have hr' : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  have hrpos := zero_lt_one.trans_le hr'
  have hrl : Real.logb 2 r ≤ (n : ℝ) ^ ω :=
    (Real.logb_le_iff_le_rpow (by norm_num : 1 < (2 : ℝ)) hrpos).mpr hrmax
  have hnn : 1 ≤ 2 * (n : ℝ) * r := by nlinarith
  have hlr := Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num : 1 < (2 : ℝ)) hnn)
  change (logWidth r n : ℝ) < Real.logb 2 (2 * (n : ℝ) * r) + 1 at hlr
  rw [Real.logb_mul (by positivity) hrpos.ne', Real.logb_mul (by norm_num) hnpos.ne',
    Real.logb_self_eq_one (by norm_num)] at hlr
  have hwidth : (logWidth r n : ℝ) ≤ (n : ℝ) ^ (2 * ω) := by linarith
  calc
    _ ≤ ((n : ℝ) ^ (2 * ω)) ^ D := pow_le_pow_left₀ (by positivity) hwidth D
    _ = (n : ℝ) ^ ((2 * ω) * D) := by
      rw [Real.rpow_mul hnpos.le (2 * ω) (D : ℝ), Real.rpow_natCast]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn' hbudget

end TeamScales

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
lengths satisfy the same depth formula for every positive team size. The last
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

-- OAI.Computability.BorderVNP.PackedResources
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing

open TeamScales Filter

/-- Cost per tile and reconstruction time in Proposition 7.2 (i)–(ii). The factor `n^(1/10+Δ)`
is the scale `s/V`. All fixed constants implicit in local routing, the site count, and the growth
of retained histories can be absorbed in `A`. The same choice of `ω` works for every `A`. -/
theorem eventually_sparse_resources_below {α τ C : ℝ} {K : ℕ}
    (hα' : α < 1 / 1000) (hτ : 0 < τ) (hτ' : τ < α / 100)
    (hK : 1 ≤ K) (hteams : τ * Real.logb 2 K ≤ α) (hC : 1 ≤ C)
    (hgrowth : τ * Real.logb 2 C ≤ α / 10) (D : ℕ) (γ : ℝ)
    (hγ : 2*α + 9/10 + 1/100 + τ/2000 < γ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ A : ℝ, 0 ≤ A →
      ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 2 ^ ((n : ℝ) ^ ω) →
      let L := (logWidth r n : ℝ)
      let T := epochs τ n
      A * C ^ T * width n α * (n : ℝ) ^ (1 / 10 + τ / 20) * L ^ D ≤ width n (1 / 5) ∧
      A * C ^ T * width n α ≤ width n (1 / 100) ∧
      A * T * teams α τ K n * (r * (n : ℝ) ^ (9 / 10 : ℝ)) * (n : ℝ) ^ (1 / 100 : ℝ) *
        L ^ D < r * (n : ℝ) ^ γ := by
  obtain ⟨ω, hω, hpoly⟩ := exists_polylog_budget (D + 1) (show 0 < τ / 2000 by positivity)
  refine ⟨ω, hω, fun A hA => ?_⟩
  have hw := eventually_le_rounded_width
    (show α / 10 + α + (1 / 10 + τ / 20) + τ / 2000 < 1 / 5 by linarith)
    (by norm_num) (by norm_num : (0 : ℝ) < 1) A
  have hd := eventually_le_rounded_width (show α / 10 + α < 1 / 100 by linarith)
    (by norm_num) (by norm_num : (0 : ℝ) < 1) A
  have ht := VPVNP.Compression.eventually_absorb_polylog A 0
    hγ
    (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [hw, hd, ht, hpoly, eventually_ge_atTop 2] with n hnw hnd hnt hp hn
  intro r hr hrmax
  dsimp only
  have hn1 : 1 ≤ n := by omega
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hr0 : 0 < (r : ℝ) := by exact_mod_cast hr
  let L := (logWidth r n : ℝ)
  have hL : 1 ≤ L := by
    have harg : 2 ≤ (2 * (n : ℝ) * r) := by
      have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
      have hr' : 1 ≤ (r : ℝ) := by exact_mod_cast hr
      nlinarith
    calc
      _ = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ _ := ((Real.logb_le_logb (by norm_num : 1 < (2 : ℝ)) (by norm_num) (by positivity)).mpr harg)
      _ ≤ _ := Nat.le_ceil _
  have hD : L ^ D ≤ (n : ℝ) ^ (τ / 2000) :=
    (pow_le_pow_right₀ hL (Nat.le_succ D)).trans (hp r hr hrmax)
  have he := epoch_growth_le hC hn1 hτ.le hgrowth
  have hb : (width n α : ℝ) ≤ (n : ℝ) ^ α := Nat.floor_le (Real.rpow_nonneg hn0.le _)
  have hpre : A * C ^ epochs τ n * width n α ≤ A * (n : ℝ) ^ (α / 10 + α) := by
    rw [Real.rpow_add hn0]
    calc
      _ ≤ A * (n : ℝ) ^ (α / 10) * (n : ℝ) ^ α := by gcongr
      _ = _ := by ring
  refine ⟨?_, hpre.trans (by simpa using hnd), ?_⟩
  · calc
      _ ≤ A * (n : ℝ) ^ (α / 10 + α) * (n : ℝ) ^ (1 / 10 + τ / 20) * (n : ℝ) ^ (τ / 2000) := by
        gcongr
      _ = A * (n : ℝ) ^ (α / 10 + α + (1 / 10 + τ / 20) + τ / 2000) := by
        rw [Real.rpow_add hn0 _ (τ / 2000), Real.rpow_add hn0 (α / 10 + α) _]; ring
      _ ≤ _ := by simpa using hnw
  · have hR := teams_le hK hn1 hτ.le hteams
    have hT := epoch_le_logWidth hτ.le (by linarith) hn1 hr
    have hTL : (epochs τ n : ℝ) * L ^ D ≤ (n : ℝ) ^ (τ / 2000) := by
      calc
        _ ≤ L * L ^ D := mul_le_mul_of_nonneg_right hT (by dsimp [L]; positivity)
        _ = L ^ (D + 1) := (pow_succ' L D).symm
        _ ≤ _ := hp r hr hrmax
    simp only [pow_zero, mul_one] at hnt
    calc
      _ = (r : ℝ) * (A * teams α τ K n * (n : ℝ) ^ (9 / 10 : ℝ) * (n : ℝ) ^ (1 / 100 : ℝ) *
          ((epochs τ n : ℝ) * L ^ D)) := by dsimp [L]; ring
      _ ≤ (r : ℝ) * (A * (n : ℝ) ^ (2 * α) * (n : ℝ) ^ (9 / 10 : ℝ) * (n : ℝ) ^ (1 / 100 : ℝ) *
          (n : ℝ) ^ (τ / 2000)) := by gcongr
      _ = (r : ℝ) * (A * (n : ℝ) ^ (2 * α + 9 / 10 + 1 / 100 + τ / 2000)) := by
        rw [Real.rpow_add hn0 _ (τ / 2000), Real.rpow_add hn0 _ (1 / 100), Real.rpow_add hn0 _ (9 / 10)]; ring
      _ ≤ (r : ℝ) * (1 / 2 * (n : ℝ) ^ γ) := mul_le_mul_of_nonneg_left hnt hr0.le
      _ < _ := by nlinarith [mul_pos hr0 (Real.rpow_pos_of_pos hn0 γ)]

end Packing

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryCircuitCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing

open Filter TeamScales

/-- An upper bound on the local compilation recurrence bounds the whole tree,
including depth zero and a unary tree. -/
theorem le_historyTreeCost {k leaf node : ℕ} (cost : ℕ → ℕ) (d : ℕ)
    (base : cost 0 ≤ leaf) (step : ∀ j < d, cost (j+1) ≤ k * cost j + node) :
    cost d ≤ historyTreeCost k leaf node d := by
  induction d with
  | zero => exact base
  | succ d ih =>
    exact (step d (Nat.lt_succ_self d)).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left k (ih (fun j hj => step j (by omega)))) node)

/-- There are `k^d` leaves and at most `d*k^d` internal nodes, including the root. -/
theorem historyTreeCost_le {k : ℕ} (hk : 0 < k) (leaf node d : ℕ) :
    historyTreeCost k leaf node d ≤ k^d * (leaf + d*node) := by
  induction d with
  | zero => simp [historyTreeCost]
  | succ d ih =>
    calc
      _ ≤ k * (k^d * (leaf + d*node)) + node :=
        Nat.add_le_add_right (Nat.mul_le_mul_left k ih) node
      _ ≤ k * (k^d * (leaf + d*node)) + k^(d+1)*node :=
        Nat.add_le_add_left (Nat.le_mul_of_pos_left node (pow_pos hk _)) _
      _ = _ := by rw [pow_succ]; ring

/-- Traversal of all subrounds uses exactly the epoch pack multiplicity in the leaf factor. -/
theorem historyTreeCost_epochs {k : ℕ} (hk : 0 < k) (b t leaf node : ℕ) :
    historyTreeCost k leaf node (b*t) ≤ (k^b)^t * (leaf + (b*t)*node) := by
  rw [← pow_mul]
  exact historyTreeCost_le hk leaf node (b*t)

/-- The strict Section 7.3 budget for a complete public traversal. The assumptions
on `leaf` and `node` are the sparse per-pack costs: tile count times maximum
descriptor count times a fixed power of the address width. The threshold is
independent of `r` and of the costs within those caps. -/
theorem eventually_historyTreeCost_below {α τ growth : ℝ} {k : ℕ} (b D : ℕ)
    (hα : α < 1/1000) (hτ : 0 < τ) (hτ' : τ < α/100) (hk : 0 < k)
    (hteams : τ * Real.logb 2 (k^b : ℕ) ≤ α) (hg : 1 ≤ growth)
    (hgrowth : τ * Real.logb 2 growth ≤ α/10) (γ : ℝ)
    (hγ : 2*α + 9/10 + 1/100 + τ/2000 < γ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ A : ℝ, 0 ≤ A →
      ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 2^((n : ℝ)^ω) →
      let T := epochs τ n
      let cap := A * (r * (n : ℝ)^(9/10 : ℝ)) * (growth^T * width n α) * (logWidth r n : ℝ)^D
      ∀ leaf node : ℕ, (leaf : ℝ) ≤ cap → (node : ℝ) ≤ cap →
        (historyTreeCost k leaf node (b*T) : ℝ) < r * (n : ℝ)^γ := by
  have hK : 1 ≤ k^b := pow_pos hk b
  obtain ⟨ω,hω,work⟩ := eventually_sparse_resources_below hα hτ hτ' hK hteams hg hgrowth D γ hγ
  refine ⟨ω,hω,fun A hA => ?_⟩
  have hT : ∀ᶠ n : ℕ in atTop, 1 ≤ epochs τ n :=
    (VPVNP.Compression.tendsto_blockCount hτ).eventually_ge_atTop 1
  filter_upwards [hT, eventually_ge_atTop 1, work 1 (by norm_num),
    work (((b:ℝ)+1)*A) (by positivity)] with n hTn hn hrow hcost
  intro r hr hmax T cap leaf node hleaf hnode
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have ht' : 1 ≤ (T : ℝ) := by exact_mod_cast hTn
  have hα' : 0 ≤ α := by linarith
  have hwidth : 1 ≤ width n α := Nat.le_floor (by simpa using Real.one_le_rpow hn' hα')
  have hteam : (k^b)^T ≤ teams α τ (k^b) n := Nat.le_mul_of_pos_left _ hwidth
  have htile : growth^T * (width n α : ℝ) ≤ (n : ℝ)^(1/100 : ℝ) :=
    (by simpa only [one_mul] using (hrow r hr hmax).2.1 :
      growth^T * (width n α : ℝ) ≤ width n (1/100)).trans
        (Nat.floor_le (Real.rpow_nonneg (by positivity) _))
  have ht := (hcost r hr hmax).2.2
  have hsum : (leaf : ℝ) + b*T*node ≤ (((b : ℝ)+1)*T)*cap := by
    calc
      _ ≤ cap + (b:ℝ)*T*cap := add_le_add hleaf (mul_le_mul_of_nonneg_left hnode (by positivity))
      _ ≤ T*cap + (b:ℝ)*T*cap := add_le_add_left
        (le_mul_of_one_le_left (hleaf.trans' (Nat.cast_nonneg leaf)) ht') _
      _ = _ := by ring
  have htree := historyTreeCost_epochs hk b T leaf node
  have htree' : (historyTreeCost k leaf node (b*T) : ℝ) ≤ ((k^b)^T : ℕ) *
      ((leaf : ℝ) + (b:ℝ)*T*node) := by exact_mod_cast htree
  calc
    _ ≤ _ := htree'
    _ ≤ (teams α τ (k^b) n : ℝ) * ((((b:ℝ)+1)*T)*cap) :=
      mul_le_mul (by exact_mod_cast hteam) hsum (by positivity) (by positivity)
    _ ≤ (teams α τ (k^b) n : ℝ) * ((((b:ℝ)+1)*T) *
          (A * (r * (n : ℝ)^(9/10 : ℝ)) * (n : ℝ)^(1/100 : ℝ) * (logWidth r n : ℝ)^D)) := by
      dsimp only [cap]
      gcongr
    _ = _ := by ring
    _ < _ := ht

end Packing

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryEquiv
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Shortening.Adaptive Packing

/-- The number of profile bits grows with the actual nodes, independently of the number of
mathematical histories. -/
theorem slot_card_le (k : ℕ) (G : ℕ → Type) [∀ n, Fintype (G n)] (d M : ℕ)
    (cap : ∀ n < d, Fintype.card (G n) ≤ M) :
    Fintype.card (Slot k G d) ≤ historyTreeCost k 0 M d := by
  apply le_historyTreeCost (fun j => Fintype.card (Slot k G j)) d
  · change Fintype.card Empty ≤ 0
    simp
  · intro j hj
    change Fintype.card ((Fin k × Slot k G j) ⊕ G j) ≤ _
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact Nat.add_le_add_left (cap j hj) _

variable {k b : ℕ} {A : ℕ → Type*} {G : ℕ → Type}

variable {S : System k b A} (C : Codec S G)

end PackedHistoryCircuit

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

-- OAI.Computability.BorderVNP.PackedHistoryNode
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP.VerifierNetwork ParseBatchVerifier
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {k : ℕ} {σ : Type*} [Fintype σ] {U V G : Type} [Fintype U] [Fintype V] [Fintype G]

private theorem node_size (f : Frame (LocalPins k U G) (Result V)) : (node f).size ≤ f.size + 2*k+3 := by
  have hh := every_size (fun i : Fin k => (StatementCircuit.Expr.input (.inl (.inl (i,.inr ()))) : Expr (NodePins k U G ⊕ Result V)))
    1 (fun _ => le_rfl)
  have hv : (validExpr (k := k) (U := U) (V := V) (G := G)).size ≤ 2*k+3 := by
    simp only [validExpr, StatementCircuit.Expr.size]
    omega
  have h := Frame.step_size_le (Frame.initial (id : NodePins k U G ⊕ Result V → _)) (fun _ : Unit => validExpr)
    _ (fun _ => hv)
  simp only [Frame.initial_size,zero_add,Fintype.card_unit,one_mul] at h
  simpa only [node, post, Frame.subst_size, Frame.withInput_size, Frame.select_size, Frame.initial_size,
    Nat.zero_add, Nat.add_assoc] using Nat.add_le_add_left h f.size

theorem gather_size (children : Fin k → Frame σ (Result U)) :
    (gather children).size ≤ 1 + ∑ i, (children i).size := by
  rw [gather,Frame.select_size]
  exact (Crossing.exists_parallelFrames children).choose_spec.1

theorem combine_size (f : Frame (LocalPins k U G) (Result V)) (children : Fin k → Frame σ (Result U))
    (guess : G → σ) : (combine f children guess).size ≤ (∑ i, (children i).size) + f.size + (2*k+4) := by
  rw [combine, Frame.subst_size, sources, Frame.select_size, Frame.withInput_size]
  have h₁ := gather_size children
  have h₂ := node_size f
  omega

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryCircuit
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Shortening.Adaptive Packing VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {n : ℕ} {σ : Type*} [Fintype σ] {k b : ℕ} {W G : ℕ → Type}
variable [∀ j, Fintype (W j)] [∀ j, Fintype (G j)]

variable (step : Steps k b W G)

/-- The per-node physical frames and initial bundles give the cost of the full DAG, with
no factor depending on the number of profile assignments. -/
theorem compile_size (n : ℕ) (hn : n ≤ b) (fs : Leaves k (Frame σ (W 0)) n) (L M : ℕ)
    (hl : everyLeaf (fun f : Frame σ (W 0) => f.size ≤ L) n fs)
    (hm : ∀ j (hj : j<n), (step j (lt_of_lt_of_le hj hn)).size + (2*k+4) ≤ M) :
    (compile step n hn fs).size ≤ historyTreeCost k (L+1) M n := by
  induction n with
  | zero =>
    change fs.size ≤ L at hl
    have hc := Frame.step_size_le (Frame.initial (id : σ ⊕ Slot k G 0 → _)) (fun _ : Unit => .const true) 1 (fun _ => le_rfl)
    simp only [Frame.initial_size, Fintype.card_unit, one_mul, zero_add] at hc
    let f : Frame σ (W 0) := fs
    change (leaf (k := k) (G := G) f).size ≤ L+1
    simp only [leaf,Crossing.parallelFrame_size,Frame.subst_size,Frame.initial_size,zero_add]
    exact Nat.add_le_add hl hc
  | succ n ih =>
    let hs (i : Fin k) := (compile step n (by omega) (fs i)).subst (Frame.initial (restrict n i))
    have hchild (i : Fin k) : (hs i).size ≤ historyTreeCost k (L+1) M n := by
      simpa [hs] using ih (by omega) (fs i) (hl i) (fun j hj => hm j (by omega))
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hchild i)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at hsum
    apply (combine_size (step n hn) hs (fun g => .inr (.inr g))).trans
    simp only [historyTreeCost, Nat.add_assoc]
    exact Nat.add_le_add hsum (hm n (by omega))

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryRetainedFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Retained

open VPVNP.VerifierNetwork

variable {σ Pre Geo Word : Type*} [Fintype σ] [Fintype Pre] [Fintype Geo] [Fintype Word]
    (source : Frame σ Pre) (geometry : Frame Pre (Geo ⊕ Unit))
    (emit : Frame (Pre ⊕ (Geo ⊕ Unit)) Word)

/-- The complete common front-end and selected geometry are each charged only once. -/
theorem joint_size : (joint source geometry emit).size = source.size + geometry.size + emit.size := by
  simp only [joint,Frame.subst_size,Frame.withInput_size,Frame.select_size]

variable {Old New : Type*} [Fintype Old] [Fintype New]

end PackedHistoryCircuit.Retained

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryEpoch
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Shortening.Adaptive Packing VPVNP.VerifierNetwork

variable {k b : ℕ} {A : ℕ → Type*} {W G : ℕ → Type}
variable [∀ j, Fintype (W j)] [∀ j, Fintype (G j)] {S : System k b A}

private theorem every_flat {T : Type*} (test : T → Prop) (n : ℕ) (t : Fin (k^n) → T) (ht : ∀ i, test (t i)) :
    everyLeaf test n (leavesEquiv k T n t) := by
  induction n with
  | zero => exact ht 0
  | succ n ih => exact fun i => ih (fun j => t (copyIndex k n (i,j))) (fun j => ht _)

theorem flatEpoch_size (step : Steps k b W G) (M : ℕ) (hm : ∀ j (hj : j<b), (step j hj).size + (2*k+4) ≤ M) :
    (flatEpoch step).size ≤ historyTreeCost k 1 M b :=
  compile_size step b le_rfl (leafFrames k b (W 0)) 0 M
    (every_flat (fun f : Frame (Fin (k^b) × W 0) (W 0) => f.size ≤ 0) b _ (fun _ => le_rfl)) hm

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryAdapters
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Shortening.Adaptive Crossing VPVNP.VerifierNetwork

variable {k b : ℕ} {W G : ℕ → Type} [∀ j, Fintype (W j)] [∀ j, Fintype (G j)]
variable {X V : Type} [Fintype X] [Fintype V]
variable (pre : Frame X (Fin (k^b) × W 0)) (step : Steps k b W G) (post : Frame (X ⊕ W b) V)

/-- The surrounding frames add exactly their individual gate counts. -/
theorem wrappedEpoch_size :
    (wrappedEpoch pre step post).size = pre.size + (flatEpoch step).size + post.size := by
  simp [wrappedEpoch,outputStage,inputStage,parallelFrame_size]

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenNativeTransport
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

open VPVNP.VerifierNetwork

/-- A change of arity along numerical equality adds no Boolean gates. -/
theorem resizeSteps_size {k b a c : ℕ} (h : a=c) (W : ℕ → ℕ → Type) (G : ℕ → Type)
    [∀ p i, Fintype (W p i)] [∀ i, Fintype (G i)] (f : Steps k b (W a) G) (i : Fin b) :
    (resizeSteps h W G f i.val i.isLt).size = (f i.val i.isLt).size := by subst c; rfl

end PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryNestedCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Filter Packing Shortening.Adaptive TeamScales VPVNP.VerifierNetwork

variable {k b T : ℕ} {O : ℕ → Type} {W G : ℕ → ℕ → Type}
    [∀ t, Fintype (O t)] [∀ t j, Fintype (W t j)] [∀ t j, Fintype (G t j)]
    (inner : ∀ t, t<T → Steps k b (W t) (G t))
    (pre : ∀ t, t<T → Frame (Fin (k^b) × O t) (Fin (k^b) × W t 0))
    (post : ∀ t, t<T → Frame ((Fin (k^b) × O t) ⊕ W t b) (O (t+1)))

theorem nestedSteps_size (hk : 0<k) (M : ℕ) (hM : 1≤M) (t : ℕ) (ht : t<T)
    (start : (pre t ht).size ≤ M) (finish : (post t ht).size ≤ M)
    (nodes : ∀ j (hj : j<b), (inner t ht j hj).size + (2*k+4) ≤ M) :
    (nestedSteps inner pre post t ht).size + (2*(k^b)+4) ≤ epochFactor k b*M := by
  have htree := (flatEpoch_size (inner t ht) M nodes).trans (historyTreeCost_le hk 1 M b)
  have hinner : (flatEpoch (inner t ht)).size ≤ (k^b)*((1+b)*M) :=
    htree.trans (Nat.mul_le_mul_left _ (by rw [Nat.add_mul,one_mul]; omega))
  have overhead : 2*(k^b)+4 ≤ (2*(k^b)+4)*M := Nat.le_mul_of_pos_right _ hM
  change (wrappedEpoch (pre t ht) (inner t ht) (post t ht)).size + _ ≤ _
  rw [wrappedEpoch_size]
  calc
    _ ≤ M + (k^b)*((1+b)*M) + M + (2*(k^b)+4)*M :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add start hinner) finish) overhead
    _ = _ := by unfold epochFactor; ring

/-- The outer node's true guess type is the disjoint union of its inner guesses,
with no rank, motion ordinal, padding or duplicate witnesses added by nesting. -/
theorem nestedSlots_size (k b M : ℕ) (hk : 0<k) (G : ℕ → Type) [∀ j, Fintype (G j)]
    («fields» : ∀ j<b, Fintype.card (G j) ≤ M) : Fintype.card (Slot k G b) ≤ epochFactor k b*M := by
  have h := (slot_card_le k G b M «fields»).trans (historyTreeCost_le hk 0 M b)
  refine h.trans ?_
  unfold epochFactor
  ring_nf
  omega

private theorem repeated_size {σ U : Type} [Fintype σ] [Fintype U] (k : ℕ) (f : Frame σ U) (n : ℕ) :
    everyLeaf (fun g : Frame σ U => g.size ≤ f.size) n (repeatLeaf k f n) := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact fun _ => ih

set_option maxHeartbeats 1200000 in
/-- Both kinds of public work on the actual epoch circuit fit the strict 0.92
exponent. The bound is uniform over the physical circuits for every absolute
level and over the number of processors in the specified range. -/
theorem eventually_nested_history_92 {α τ growth : ℝ} {k : ℕ} (b D Q : ℕ)
    (hα : α < 1/1000) (hτ : 0<τ) (hτ' : τ < α/100) (hk : 0<k)
    (hteams : τ*Real.logb 2 (k^b : ℕ) ≤ α) (hg : 1≤growth) (hgrowth : τ*Real.logb 2 growth ≤ α/10) :
    ∃ ω : ℝ, 0<ω ∧ ∀ A : ℝ, 0≤A → ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r → (r:ℝ) ≤ 2^((n:ℝ)^ω) →
      let T := epochs τ n
      let cap := A * (r*(n:ℝ)^(9/10:ℝ)) * (growth^T*width n α) * (logWidth r n:ℝ)^D
      ∀ (M : ℕ), (M:ℝ)≤cap →
      ∀ (σ : Type) [Fintype σ] (O : ℕ → Type) (W G : ℕ → ℕ → Type)
        [∀ t, Fintype (O t)] [∀ t j, Fintype (W t j)] [∀ t j, Fintype (G t j)]
        (f : Frame σ (O 0)) (inner : ∀ t, t<T → Steps k b (W t) (G t))
        (pre : ∀ t, t<T → Frame (Fin (k^b) × O t) (Fin (k^b) × W t 0))
        (post : ∀ t, t<T → Frame ((Fin (k^b) × O t) ⊕ W t b) (O (t+1))),
        f.size+1 ≤ M → (∀ t (ht : t<T), (pre t ht).size ≤ M ∧ (post t ht).size ≤ M) →
        (∀ t (ht : t<T) j (hj : j<b), (inner t ht j hj).size + (2*k+4) ≤ M) →
        (∀ t<T, ∀ j<b, Fintype.card (G t j) ≤ M) →
        ((Q*(compile (nestedSteps inner pre post) T le_rfl (repeatLeaf (k^b) f T)).size +
          Fintype.card (Slot (k^b) (fun t => Slot k (G t) b) T) : ℕ) : ℝ) < r*(n:ℝ)^(92/100:ℝ) := by
  have hteam : τ*Real.logb 2 ((k^b)^1 : ℕ) ≤ α := by simpa using hteams
  have hβ : 2*α+9/10+1/100+τ/2000 < (183:ℝ)/200 := by linarith
  obtain ⟨ω,hω,hwork⟩ := eventually_historyTreeCost_below 1 D hα hτ hτ' (pow_pos hk b) hteam hg hgrowth _ hβ
  refine ⟨ω,hω,fun A hA => ?_⟩
  let factor := epochFactor k b
  filter_upwards [hwork (factor*A) (by positivity),
    eventually_rpow_gap (show (183:ℝ)/200 < 92/100 by norm_num) (Q+1)] with n hb gap
  intro r hr hr' T cap M hM σ _ O W G _ _ _ f inner pre post hf hio hn hw
  have bound := hb r hr hr'
  dsimp only at bound
  simp only [Nat.one_mul] at bound
  have hcap : ((factor*M:ℕ):ℝ) ≤ (factor*A)*(r*(n:ℝ)^(9/10:ℝ))*(growth^T*width n α)*(logWidth r n:ℝ)^D := by
    push_cast
    calc
      _ ≤ factor*cap := mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg _)
      _ = _ := by dsimp [cap]; ring
  have hfac : 0<factor := by dsimp [factor,epochFactor]; omega
  have hleaf : ((f.size+1:ℕ):ℝ) ≤ (factor*M:ℕ) := by exact_mod_cast hf.trans (Nat.le_mul_of_pos_left M hfac)
  let steps := nestedSteps inner pre post
  let fs := repeatLeaf (k^b) f T
  have hg := compile_size steps T le_rfl fs f.size (factor*M) (repeated_size _ _ _)
    (fun t ht => nestedSteps_size inner pre post hk M (by omega) t ht (hio t ht).1 (hio t ht).2 (hn t ht))
  have hs := slot_card_le (k^b) (fun t => Slot k (G t) b) T (factor*M)
    (fun t ht => nestedSlots_size k b M hk (G t) (hw t ht))
  have gate : ((compile steps T le_rfl fs).size : ℝ) < r*(n:ℝ)^(183/200:ℝ) :=
    (by exact_mod_cast hg : ((compile steps T le_rfl fs).size : ℝ) ≤ historyTreeCost (k^b) (f.size+1) (factor*M) T).trans_lt
      (bound (f.size+1) (factor*M) (hleaf.trans hcap) hcap)
  have slots : (Fintype.card (Slot (k^b) (fun t => Slot k (G t) b) T):ℝ) < r*(n:ℝ)^(183/200:ℝ) :=
    (by exact_mod_cast hs : (Fintype.card (Slot (k^b) (fun t => Slot k (G t) b) T):ℝ) ≤
        historyTreeCost (k^b) 0 (factor*M) T).trans_lt
      (bound 0 (factor*M) (by simpa using (Nat.cast_nonneg (factor*M)).trans hcap) hcap)
  push_cast
  calc
    _ < (Q:ℝ)*(r*(n:ℝ)^(183/200:ℝ)) + r*(n:ℝ)^(183/200:ℝ) :=
      add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left gate.le (Nat.cast_nonneg _)) slots
    _ = r*((Q+1)*(n:ℝ)^(183/200:ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left gap (Nat.cast_nonneg _)

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDeckScoreCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckScore

/-- Sorting-and-scan overhead is cubic in the index and record widths per physical lane. -/
theorem queryCost_le (b k w : ℕ) : queryCost b k w ≤ 2^b * (150*(b+k+w+1)^3) := by
  unfold queryCost
  apply Nat.mul_le_mul_left
  ring_nf
  omega

end PackedDeckScore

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

-- OAI.Computability.BorderVNP.PackedInheritedLayerInputs
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Layer

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows CellAddressCircuit
open ParseBatchSort VPVNP.VerifierNetwork PackedHistogram
open scoped Classical

variable {D m s old np seeds C C' d d' k k' w : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {σ : Type*} [Fintype σ]

variable (oldF : CellAddressCircuit.Fields s old np C d k w σ)
variable (newF : CellAddressCircuit.Fields (siteCapacity e s seeds) (edgeCapacity e old seeds) np C' d' k' w σ)
variable (cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w))
variable (work extent : Fin s → Fin w → σ)

/-- Size is additive in the actual two scans, two lookups and the one clip pass. -/
theorem table_size : (table e oldF newF cut work extent).size =
    (Views.frame oldF).size + ((Views.frame newF).size + (cut.size + ((prefixFrame oldF work).size +
      (prefixFrame oldF extent).size))) := by simp [table]

variable (occupied : Fin old → σ) (portUsed : Fin np → Bool) (successor : Fin (edgeCapacity e old seeds) → σ)

end Packing.Inherited.Layer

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

-- OAI.Computability.BorderVNP.PackedHistoryRectangles
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Crossing Shortening.PublicCapacity Shortening.Adaptive Packing TeamScales Filter VPVNP.VerifierNetwork

variable {D m k b : ℕ} {K : Type*} [Field K] (paid : PaidIdentity K D m)

set_option maxHeartbeats 900000 in
/-- The entire realized rectangular epoch traversal, including its actual guess bank,
fits below exponent 0.92. The only size assumptions refer to individual public frames
and fields on the actual rectangles. The factor for reserved seeds and bands follows
from the concrete allocation recurrence. -/
theorem eventually_rectangular_history_92 {α τ : ℝ} (extra bins C exp Q : ℕ)
    (hα : α < 1/1000) (hτ : 0<τ) (hτ' : τ<α/100) (hk : 0<k)
    (hteams : τ*Real.logb 2 (k^b : ℕ) ≤ α)
    (growth : τ*Real.logb 2 (Shortening.PublicCapacity.epochFactor paid k b extra bins) ≤ α/10) :
    ∃ ω : ℝ, 0<ω ∧ ∀ A : ℝ, 0≤A → ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r → (r:ℝ) ≤ 2^((n:ℝ)^ω) →
      let T := epochs τ n
      ∀ (V : ℕ) (seeds : ℕ → ℕ → ℕ) (init : Shape),
        (∀ t j, seeds t j ≤ V*bins) → (init.volume V:ℝ) ≤ A*(r*(n:ℝ)^(9/10:ℝ)) →
      ∀ (σ : Type) [Fintype σ] (O : ℕ → Type) (W G : ℕ → ℕ → Type)
        [∀ t, Fintype (O t)] [∀ t j, Fintype (W t j)] [∀ t j, Fintype (G t j)]
        (f : Frame σ (O 0)) (inner : ∀ t, t<T → Steps k b (W t) (G t))
        (pre : ∀ t, t<T → Frame (Fin (k^b) × O t) (Fin (k^b) × W t 0))
        (post : ∀ t, t<T → Frame ((Fin (k^b) × O t) ⊕ W t b) (O (t+1))),
        RectangleWork paid extra V (logWidth r n) C exp seeds init f inner pre post →
        ((Q*(compile (nestedSteps inner pre post) T le_rfl (repeatLeaf (k^b) f T)).size +
          Fintype.card (Slot (k^b) (fun t => Slot k (G t) b) T) : ℕ) : ℝ) < r*(n:ℝ)^(92/100:ℝ) := by
  let g := Shortening.PublicCapacity.epochFactor paid k b extra bins
  have hg : 1≤g := epochFactor_pos paid hk b extra bins
  obtain ⟨ω,hω,work⟩ := eventually_nested_history_92 b exp Q hα hτ hτ' hk hteams
    (by exact_mod_cast hg : 1≤(g:ℝ)) growth
  refine ⟨ω,hω,fun A hA => ?_⟩
  filter_upwards [work (C*A) (by positivity), eventually_ge_atTop 1] with n hwork hn
  intro r hr hr' T V seeds init hseeds hinit σ _ O W G _ _ _ f inner pre post measured
  let L := logWidth r n
  let vol := g^T * init.volume V
  let M := C*vol*L^exp
  have hboundary (t : ℕ) (ht : t≤T) : (epochRows paid k b extra seeds init t).volume V ≤ vol :=
    (epochRows_le paid hk b extra V bins seeds hseeds init t).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hg ht))
  have hrow {s : Shape} (cap : s.volume V ≤ vol) : rowWork C V L exp s ≤ M :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ cap)
  have hw : (1:ℝ) ≤ width n α := by
    have hα0 : 0≤α := by linarith
    have hnat : 1 ≤ width n α := Nat.le_floor (by simpa using Real.one_le_rpow (by exact_mod_cast hn : 1≤(n:ℝ)) hα0)
    exact_mod_cast hnat
  have cap : (M:ℝ) ≤ C*A*(r*(n:ℝ)^(9/10:ℝ))*((g:ℝ)^T*width n α)*(logWidth r n:ℝ)^exp := by
    dsimp [M,vol,L]
    push_cast
    calc
      _ ≤ (C:ℝ)*((g:ℝ)^T*(A*(r*(n:ℝ)^(9/10:ℝ))))*(logWidth r n:ℝ)^exp := by gcongr
      _ ≤ (C:ℝ)*((g:ℝ)^T*(A*(r*(n:ℝ)^(9/10:ℝ))))*(width n α:ℝ)*(logWidth r n:ℝ)^exp := by
        exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hw) (by positivity)
      _ = _ := by ring
  apply hwork r hr hr' M cap σ O W G f inner pre post
  · exact measured.leaf.trans (hrow (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega : 0<g))))
  · intro t ht
    exact ⟨(measured.start t ht).trans (hrow (hboundary t ht.le)),
      (measured.finish t ht).trans (hrow (hboundary (t+1) ht))⟩
  · intro t ht j hj
    exact (measured.round t ht j hj).1.trans (hrow (joinedRows_le paid hk b extra V bins seeds hseeds init ht hj))
  · intro t ht j hj
    exact (measured.round t ht j hj).2.trans (hrow (joinedRows_le paid hk b extra V bins seeds hseeds init ht hj))

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenTapeAssembly
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open ParseBatchSort VPVNP.VerifierNetwork Crossing
open scoped Classical

variable {R B R' B' σ : Type*} {d k : ℕ} (S : Schema R B) (T : Schema R' B')

variable [Fintype R] [Fintype B] [Fintype R'] [Fintype B'] [Fintype σ]

/-- No gate rewrites an existing row while assembling the two output blocks. -/
theorem appendFrame_size (f : Frame σ (Pins R B d)) (g : Frame σ (Pins R' B' d)) :
    (appendFrame f g).size = f.size+g.size := by simp [appendFrame]

end Packing.Inherited.FrozenTape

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

/-- Gate count stays two; all published addresses are charged separately as pins. -/
theorem frame_size {σ : Type*} [Fintype σ] : (frame (σ := σ) rows holes width id).size ≤ 2 := by
  have h := Frame.step_size_le (Frame.initial (_root_.id : σ → σ)) (fun b : Bool => .const b) 1
    (fun _ => le_rfl)
  simpa only [frame,Frame.select_size,Frame.initial_size,Fintype.card_bool,Nat.zero_add,Nat.mul_one] using h

/-- Number of frozen slots in the padded static representation. -/
theorem card_rows : Fintype.card (Row rows holes) = (∑ v, (rows v).length)+holes := by
  simp [Row]

end Packing.Inherited.FrozenTape.Bottom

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

-- OAI.Computability.BorderVNP.PackedInheritedWorkBottom
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing BottomRepeat BottomReports InheritedBank CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork
open Diagonal.ExternalSew.FieldExport
open scoped Classical

variable {D s m n C d k w : ℕ} {A : Type} [Fintype A] {bits : A → ℕ} (N : Network D A bits)

variable {σ : Type*} [Fintype σ] (occupied : Fin s → Bool)

theorem bottomPad_size (amount : ℕ) : (bottomPad (σ := σ) occupied w amount).size ≤ 2 := by
  simpa only [bottomPad,Frame.select_size] using constants_size σ

variable (F : Fields s m n C d k w σ) (site : N.Site ↪ Fin s) (edge : N.Edge ↪ Fin m) (port : A ↪ Fin n)
variable (copies capFine capReport : ℕ)


local notation3 (prettyPrint := false) "stride" v => bottomStride (capFine+incoming N v) capReport

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedHookQuery
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedHook

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open InheritedProfile BankSite BankJoint ParseBatchSort VPVNP.VerifierNetwork CellAddressCircuit CellAddressPhysical
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {S : Type} [Fintype S] {n old sites np C d h w : ℕ} (seed : S ↪ Fin n)
variable {σ : Type*} [Fintype σ] (F : Fields (siteCapacity e sites n) (edgeCapacity e old n) np C d h w σ)
variable (counts : Frame σ (S × Option (Fin e.count) × Fin w))

/-- The lookup cost is quasilinear in terminal/candidate count and polynomial in word lengths. -/
theorem matched_size :
    (matched e seed F counts).size ≤ counts.size + PackedDeckScore.queryCost
      (PackedDeckScore.batchBits (S × (Fin D × Bool)) (Row old D)) d w := by
  rw [matched,Frame.subst_size,Frame.withInput_size]
  apply Nat.add_le_add_left
  simpa only [PackedLookup.lookup,PackedDeckScore.queryCost,PackedDeckScore.batchBits,Nat.mul_one] using
    PackedHistogram.queries_size (PackedHistogram.layout (S × (Fin D × Bool)) (Row old D))
      (fun t => PackedHistogram.fixed ((terminalIndex e seed F) t)) (table (σ := σ) (S := S) e)
      (query (S := S) e F) 1 le_rfl (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)

variable [NeZero D] {P : Type} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K) (bin : p.layout.Edge → Option S)
variable (perm : Fin D → Equiv.Perm S) (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

variable (oldSite : p.layout.Site ↪ Fin sites) (oldEdge : p.layout.Edge ↪ Fin old) (portID : P ↪ Fin np)
variable (cell : (G_C304 e p bin perm positive first q).Site → Fin C) (aux : (G_C304 e p bin perm positive first q).Site → ℕ)

end Packing.InheritedHook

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

-- OAI.Computability.BorderVNP.PackedInheritedHookFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedHook

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Inherited InheritedProfile BankSite BankJoint BankCircuit BankPacket CellSparse Word
open ParseBatchSort VPVNP.VerifierNetwork CellAddressCircuit CellAddressPhysical
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {S : Type} [Fintype S] {n old sites np C d h w : ℕ} (seed : S ↪ Fin n)
variable {σ : Type*} [Fintype σ] (F : Fields (siteCapacity e sites n) (edgeCapacity e old n) np C d h w σ)
variable (counts : Frame σ (S × Option (Fin e.count) × Fin w))
variable (cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w))

omit [NeZero D] in
/-- The live cut and virtual address passes occur once in the hook operand frame. -/
theorem operands_size : (operands e seed F counts cut).size =
    (matched e seed F counts).size+cut.size+(Views.frame F).size := by
  simp [operands,parallelFrame_size,Nat.add_assoc]

variable (occupied : Fin (edgeCapacity e old n) → σ)

end Packing.InheritedHook

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSubdivisionGateSource
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision.Gates

open CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {m np extra d d' w : ℕ} {σ : Type*} [Fintype σ] (F : Fields m np extra d d' w σ)

/-- The fixed rowwise selectors and width tests have linear word cost per output pin. -/
theorem source_size : (source F).size ≤
    Fintype.card (Row m np extra)*(1+d'+6*w)*(30*(d+w)+18) := by
  have hp (r : Old m np) : (positive F r).size ≤ 30*w+4 := by
    have h := OAI.Computability.BorderVNP.ParseRecords.eqWord_size (fun j => StatementCircuit.Expr.input (widthPins F r j))
      (fun _ => .const false) (fun _ => le_rfl) (fun _ => le_rfl)
    simp only [positive,StatementCircuit.Expr.size]; omega
  have hd (i : Fin m) : (distinct F i).size ≤ 30*d+4 := by
    have h := OAI.Computability.BorderVNP.ParseRecords.eqWord_size (fun j => StatementCircuit.Expr.input (F.oldPtr (Layer.edgeEnd i true) j))
      (fun j => .input (F.oldPtr (Layer.edgeEnd i false) j)) (fun _ => le_rfl) (fun _ => le_rfl)
    simp only [distinct,StatementCircuit.Expr.size]; omega
  have bound (i : Row m np extra × Layer.Column d' w) : (expr F i).size ≤ 30*(d+w)+18 := by
    rcases i with ⟨(⟨e,side⟩ | p) | ⟨e,k⟩,c⟩
    all_goals rcases c with u | j | ⟨a,j⟩
    all_goals try cases u
    all_goals first | cases side <;> cases a | cases side | cases a | skip
    all_goals simp only [expr,enable,args,fetch,mux,StatementCircuit.Expr.size]
    all_goals try (have hf := hp (.inl (e,false)); have ht := hp (.inl (e,true)); have he := hd e; omega)
    all_goals try (have hh := hp (.inr p); omega)
  have h := Frame.step_size_le (Frame.initial (id : σ → σ)) (expr F) (30*(d+w)+18) bound
  have ha : Fintype.card Layer.Arg = 6 := by decide
  simpa only [source,Frame.initial_size,Nat.zero_add,Layer.Column,Fintype.card_prod,Fintype.card_sum,
    Fintype.card_unit,Fintype.card_fin,ha,Nat.add_assoc] using h

end Packing.Inherited.Subdivision.Gates

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSubdivisionGateFields
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision.Gates

open Crossing CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork

variable {s m np extra C C' d d' k k' w : ℕ} {σ : Type*} [Fintype σ]
variable (old : CellAddressCircuit.Fields s m np C d k w σ)
variable (new : CellAddressCircuit.Fields (s+extra*m) ((extra+1)*m) np C' d' k' w σ)
variable (work extent : Fin s → Fin w → σ) (present : Fin ((extra+1)*m) → σ)

/-- Explicit additive charge of the two scans, two batched lookups, and sparse row selectors. -/
theorem inputs_size : (inputs old new work extent present).size ≤
    (Views.frame old).size+((Views.frame new).size+
      ((Layer.prefixFrame old work).size+(Layer.prefixFrame old extent).size))+
    Fintype.card (Row m np extra)*(1+d'+6*w)*(30*(d+w)+18) := by
  simpa [inputs,table,Frame.subst_size] using
    Nat.add_le_add_left (source_size (tableFields old new present)) (table old new work extent).size

end Packing.Inherited.Subdivision.Gates

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenTapeRound
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open CellSparse Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open BankJoint InheritedBank InheritedProfile
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P A : Type} [Fintype P] {bits : P → ℕ} [Fintype A] (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool)
variable (first : Fin D × Bool) (q : Counts e p bin perm) (binName : A → ℕ) (position : e.Entry → ℕ)

variable {ns ne np : ℕ} (siteID : (G e p bin perm positive first q).Site ↪ Fin ns)
variable (edgeID : (G e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)
variable (old : p.layout.Site → Site) (cuts : p.layout.Site → List Slice)



section Joint

variable {R₀ R₁ R₂ R₃ B₀ B₁ B₂ B₃ σ : Type*} [Fintype σ]
variable [Fintype R₀] [Fintype R₁] [Fintype R₂] [Fintype R₃]
variable [Fintype B₀] [Fintype B₁] [Fintype B₂] [Fintype B₃]
variable (S₀ : Schema R₀ B₀) (S₁ : Schema R₁ B₁) (S₂ : Schema R₂ B₂) (S₃ : Schema R₃ B₃)
variable {d : ℕ} (f₀ : Frame σ (Pins R₀ B₀ d)) (f₁ : Frame σ (Pins R₁ B₁ d))
variable (f₂ : Frame σ (Pins R₂ B₂ d)) (f₃ : Frame σ (Pins R₃ B₃ d))

/-- Each component gate list is charged once. Chronological wiring adds no gates. -/
theorem nodeFrame_size : (nodeFrame f₀ f₁ f₂ f₃).size = f₀.size + (f₁.size + (f₂.size+f₃.size)) := by
  simp only [nodeFrame,appendFrame_size]

end Joint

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

/-- At a physical cover of depth z the true level and the sort addresses fit the
same logarithmic bound at both ends of each epoch. The fixed offset accounts
for a bounded number of extra congruence levels in a relative motion table. -/
theorem boundary_width (I : Type*) [Fintype I] [Nonempty I] {r n z d w : ℕ}
    (s : Shape) (extra factor : ℕ) (hr : 1≤r) (hn : 1≤n)
    (hvol : s.volume (Fintype.card (I → Deck z)) ≤ r*n) (hd : d ≤ z+extra)
    (hw : w ≤ factor*logWidth r n) :
    d+w+Nat.clog 2 (s.sites+2*s.edges+1)+3 ≤ (factor+extra+7)*logWidth r n := by
  let L := logWidth r n
  have hl : 1≤L := by
    change 1 ≤ logWidth r n
    rw [public_logWidth]
    exact (Nat.clog_mono_right 2 (by nlinarith [Nat.mul_le_mul hn hr] : 2≤2*n*r)).trans' (by decide)
  change s.sites+s.edges+Fintype.card (I → Deck z)+1 ≤ r*n at hvol
  have hsort : Nat.clog 2 (s.sites+2*s.edges+1) ≤ L := by
    rw [show L = Nat.clog 2 (2*n*r) from public_logWidth n r]
    exact Nat.clog_mono_right 2 (by nlinarith only [hvol])
  have htile : Nat.clog 2 (Fintype.card (I → Deck z)) ≤ L := by
    rw [show L = Nat.clog 2 (2*n*r) from public_logWidth n r]
    exact Nat.clog_mono_right 2 (by nlinarith only [hvol])
  have hz := depth_le_clog_tiles I z
  have he := Nat.le_mul_of_pos_right extra hl
  change w ≤ factor*L at hw
  change _ ≤ (factor+extra+7)*L
  rw [Nat.add_mul,Nat.add_mul]
  omega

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

-- OAI.Computability.BorderVNP.PackedInheritedWorkBoundary
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening Shortening.PublicCapacity Shortening.PublicParallel ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

open scoped Classical

variable {σ : Type*} [Fintype σ] {s : Shape} {w : ℕ}

theorem subdivision_size (extra : ℕ) (prev : Frame σ (Fin s.sites × Fin w)) :
    (subdivision extra prev).size ≤ prev.size+1 := by
  simpa [subdivision] using Nat.add_le_add_left (OAI.Computability.BorderVNP.Packing.BankJoint.zero_size (σ := σ)) prev.size

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedHookPhysical
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedHook

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Inherited InheritedProfile BankSite BankJoint BankCircuit BankPacket CellSparse Word
open ParseBatchSort VPVNP.VerifierNetwork CellAddressCircuit CellAddressPhysical
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {S : Type} [Fintype S] {n old sites np C d h w : ℕ} (seed : S ↪ Fin n)
variable {σ : Type*} [Fintype σ] (F : Fields (siteCapacity e sites n) (edgeCapacity e old n) np C d h w σ)
variable (counts : Frame σ (S × Option (Fin e.count) × Fin w))
variable (cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w)) (occupied : Fin (edgeCapacity e old n) → σ)

omit [NeZero D] in
/-- Number of gates in the fixed hook frame, with the dynamic count join, cut pass,
virtual endpoint pass and arithmetic serialization all charged. -/
theorem native_size : (native e seed F counts cut occupied).size ≤ counts.size +
    PackedDeckScore.queryCost (PackedDeckScore.batchBits (S × (Fin D × Bool)) (Row old D)) d w +
    cut.size + (Views.frame F).size + 1 + Fintype.card (Row old D)*(nodes e*(100*(w+1)^2)) := by
  have hf := (exists_frame e seed F counts cut occupied).choose_spec.1
  have hsize := operands_size e seed F counts cut
  have hm := matched_size e seed F counts
  exact hf.trans (by omega)

variable {P : Type} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K) (bin : p.layout.Edge → Option S)
variable (perm : Fin D → Equiv.Perm S) (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

variable (oldSite : p.layout.Site ↪ Fin sites) (oldEdge : p.layout.Edge ↪ Fin old) (portID : P ↪ Fin np)
variable (cell : (G_C324 e p bin perm positive first q).Site → Fin C) (aux : (G_C324 e p bin perm positive first q).Site → ℕ)



variable {x : σ → Bool} (rep : Represents (G_C324 e p bin perm positive first q) cell aux (siteRows e p oldSite seed)
  (outputRows e p bin perm positive first q oldEdge seed) portID F x)
variable (room : ∀ v, incoming (G_C324 e p bin perm positive first q) v < 2^w)
variable (names : S → ℕ) (a : S) (i : Fin D) (z : {z : p.layout.Edge // bin z = some (perm i a)}) (src : Bool)






variable (hcount : value (fun j => counts.eval x (a,none,j)) = blocks p.layout bin perm m a)
variable (hcut : ∀ field, value (fun j => cut.eval x ((oldEdge z.val,some (i,true)),field,j)) =
  CutCircuit.Result.read (descriptor p.layout bin perm m names z (some (i,true))) field)

end Packing.InheritedHook

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenOperands
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open Crossing Cover Epoch Shortening Shortening.PublicDenseReceipt Shortening.SeedIntervals
open DirectoryCircuit PackedHistoryCircuit.Normalized ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube

variable {D m M w : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {I A σ : Type} [Fintype I] [Fintype A] [Fintype σ] (O : Operands I A D M w)
variable (selectPin : O.Pin → σ) (guess : A → Fin e.count → Fin w → σ)

/-- Uniform size bound of the same two circuits returned by `selectedPass`. -/
theorem selectedPass_size (hm : 0 < m) {L : ℕ} (positive : 1≤L)
    (keys : Nat.clog 2 (Fintype.card A+M)+O.keyBits+w+1 ≤ L)
    (terms : w+Nat.clog 2 (e.count+1)+1 ≤ L) :
    (selectedPass e O selectPin guess hm).cut.size+(selectedPass e O selectPin guess hm).counts.size ≤
      (M+Fintype.card A+1)*passCoefficient e hm*L^(passDegree e hm) :=
  ((exists_operandPass e hm).choose_spec.choose_spec O selectPin guess).choose_spec L positive keys terms

variable {D' lev prior copies sites rows seeds w' : ℕ} [NeZero D']
variable {e' : PaidIdentity K D' m} {B Input Shared : Type} [Fintype B] [Fintype Input] [Fintype Shared]
variable {P : Type} {bits : P → ℕ} {child : Fin copies → PlacedPack D' P bits K (Cube D') prior}
variable {op : Operands Input ((Cube D' → Deck (lev+1)) × B) D' rows w'}
variable {pins : op.Pin → Shared} {histogramPins : ((Cube D' → Deck (lev+1)) × B) → Fin e'.count → Fin w' → Shared}
variable (run : OperandPass e' op pins histogramPins) (s : Stage m B lev child)
variable (old : (raw child).layout.Site ↪ Fin sites) (slot : (raw child).layout.Edge ↪ Fin rows)
variable (seed : ((Cube D' → Deck (lev+1)) × B) ≃ Fin seeds) (y : Input → Bool) (x : Shared → Bool)
variable (selected : op.OnStage e' s old slot seed y) (assigned : x ∘ pins = op.frame.eval y)

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistorySubdivisionCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.RouteRows

open Shortening.PublicCapacity Cover.AddressCircuit StackFrame

/-- The complete gate bound for all geodesic subdivisions is linear in the number
of reserved site and cable rows, with polynomial dependence on level and public
word length. Both the catalog and subdivision length are fixed before the inputs. -/
theorem subdivision_work_le (q extra A a copies : ℕ) :
    ∃ C e : ℕ, ∀ (d w : ℕ) (s : Shape),
      1+copies*(300*(s.sites+2*s.edges+1)*
        (Nat.clog 2 (s.sites+2*s.edges)+w+Fintype.card (ProductSlots q (d+1))+1)^3 +
        1+(s.subdivide extra).sites*A*(d+2)^a+(s.subdivide extra).edges*(2+3*w)*8) ≤
      C*(s.sites+s.edges+1)*(d+w+Nat.clog 2 (s.sites+2*s.edges+1)+3)^e := by
  let coeff := 600*(3+90*q)^3 + 1 + (2*extra+1)*A + (2*extra+1)*5*8
  let e := max 3 a
  refine ⟨1+copies*coeff,e,?_⟩
  intro d w s
  let N := s.sites+s.edges+1
  let W := d+w+Nat.clog 2 (s.sites+2*s.edges+1)+3
  have hW : 1≤W := by dsimp [W]; omega
  have hd : d+2 ≤ W := by dsimp [W]; omega
  have hw : w ≤ W := by dsimp [W]; omega
  have hcl : Nat.clog 2 (s.sites+2*s.edges) ≤ W :=
    (Nat.clog_mono_right 2 (Nat.le_succ _)).trans (by dsimp [W]; omega)
  have hfield : Fintype.card (ProductSlots q (d+1)) = 90*q*(d+2) := by simp [ProductSlots,Slots,Cover.AddressCircuit.width]; ring
  have hwires : Nat.clog 2 (s.sites+2*s.edges)+w+Fintype.card (ProductSlots q (d+1))+1 ≤ (3+90*q)*W := by
    rw [hfield,Nat.add_mul]
    have h := Nat.mul_le_mul_left (90*q) hd
    omega
  have vol := s.subdivide_volume extra 0
  have hvol : (s.subdivide extra).sites+(s.subdivide extra).edges+1 ≤ (2*extra+1)*N := by
    simpa only [Shape.volume,N,Nat.add_zero] using vol
  have hn : 1 ≤ N := by dsimp [N]; omega
  have hsites : (s.subdivide extra).sites ≤ (2*extra+1)*N := by omega
  have hedges : (s.subdivide extra).edges ≤ (2*extra+1)*N := by omega
  have haddr : s.sites+2*s.edges+1 ≤ 2*N := by dsimp [N]; omega
  have hpow : W^3 ≤ W^e := Nat.pow_le_pow_right hW (le_max_left ..)
  have hpowa : (d+2)^a ≤ W^e := (Nat.pow_le_pow_left hd a).trans (Nat.pow_le_pow_right hW (le_max_right ..))
  have hlinear : W ≤ W^e := (Nat.le_self_pow (by dsimp [e]; omega) W)
  have hcost : 2+3*w ≤ 5*W^e := by omega
  have hrow : 1 ≤ N*W^e := Nat.mul_pos hn (Nat.pow_pos hW)
  have hjoin : 300*(s.sites+2*s.edges+1)*(Nat.clog 2 (s.sites+2*s.edges)+w+Fintype.card (ProductSlots q (d+1))+1)^3 ≤
      600*(3+90*q)^3*N*W^e := by
    calc
      _ ≤ 300*(2*N)*(((3+90*q)*W)^3) := Nat.mul_le_mul (Nat.mul_le_mul_left _ haddr) (Nat.pow_le_pow_left hwires 3)
      _ = 600*(3+90*q)^3*N*W^3 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hpow
  have hsites' := Nat.mul_le_mul (Nat.mul_le_mul_right A hsites) hpowa
  have hedges' := Nat.mul_le_mul_right 8 (Nat.mul_le_mul hedges hcost)
  have hsum := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hjoin hrow) hsites') hedges'
  calc
    _ ≤ N*W^e+copies*(600*(3+90*q)^3*N*W^e + N*W^e + ((2*extra+1)*N)*A*W^e + ((2*extra+1)*N)*(5*W^e)*8) :=
      Nat.add_le_add hrow (Nat.mul_le_mul_left copies hsum)
    _ = _ := by change _ = (1+copies*coeff)*N*W^e; dsimp [coeff]; ring

end PackedHistoryCircuit.RouteRows

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryBoundaryBudget
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Shortening.PublicCapacity Crossing Cover Packing TeamScales
open scoped Classical

/-- The logarithmic factors in both boundary compilers are bounded in the same
processor range. The constant includes the fixed multiplier of the machine word. -/
theorem boundary_rowWork (I : Type*) [Fintype I] [Nonempty I] {n r z d w : ℕ}
    (s : Shape) (factor C e : ℕ) (hr : 1 ≤ r) (hn : 1 ≤ n)
    (volume : s.volume (Fintype.card (I → Deck z)) ≤ r*n) (depth : d≤z)
    (word : w≤factor*logWidth r n) :
    C*(s.sites+s.edges+1)*(d+w+Nat.clog 2 (s.sites+2*s.edges+1)+3)^e ≤
      rowWork (C*(factor+7)^e) (Fintype.card (I → Deck z)) (logWidth r n) e s := by
  have h := boundary_width I (r:=r) (n:=n) (z:=z) (d:=d) (w:=w) s 0 factor hr hn volume (by simpa using depth) word
  have h' : d+w+Nat.clog 2 (s.sites+2*s.edges+1)+3 ≤ (factor+7)*logWidth r n := by simpa using h
  have hx : s.sites+s.edges+1 ≤ s.volume (Fintype.card (I → Deck z)) := by dsimp [Shape.volume]; omega
  calc
    _ ≤ C*s.volume (Fintype.card (I → Deck z))*((factor+7)*logWidth r n)^e :=
      Nat.mul_le_mul (Nat.mul_le_mul_left C hx) (Nat.pow_le_pow_left h' e)
    _ = _ := by unfold rowWork; rw [mul_pow]; ring

/-- Uniform rate for the exact bounds of the two compiled boundary gate lists. -/
theorem boundary_costs (I : Type*) [Fintype I] [Nonempty I] (factor q interiors A a B b copies : ℕ) :
    ∃ C e, ∀ {n r z d w : ℕ} (s : Shape), 1 ≤ r → 1 ≤ n →
      s.volume (Fintype.card (I → Deck z)) ≤ r*n → d≤z → w≤factor*logWidth r n →
      startCost q interiors A a copies d w s ≤ rowWork C (Fintype.card (I → Deck z)) (logWidth r n) e s ∧
      finishCost B b d w s ≤ rowWork C (Fintype.card (I → Deck z)) (logWidth r n) e s := by
  obtain ⟨J,j,pre⟩ := RouteRows.subdivision_work_le q interiors A a copies
  refine ⟨J*(factor+7)^j+B*(factor+7)^b,max j b,?_⟩
  intro n r z d w s hr hn vol hd hw
  have hL : 1 ≤ logWidth r n := by
    rw [public_logWidth]
    exact (Nat.clog_mono_right 2 (by nlinarith [Nat.mul_le_mul hn hr] : 2 ≤ 2*n*r)).trans' (by decide)
  have lift {u U C' C : ℕ} (hu : u≤U) (hC : C'≤C) : rowWork C' (Fintype.card (I → Deck z)) (logWidth r n) u s ≤
      rowWork C (Fintype.card (I → Deck z)) (logWidth r n) U s :=
    Nat.mul_le_mul (Nat.mul_le_mul_right _ hC) (Nat.pow_le_pow_right hL hu)
  refine ⟨(pre d w s).trans ?_,?_⟩
  · exact (boundary_rowWork I s factor J j hr hn vol hd hw).trans (lift (le_max_left ..) (Nat.le_add_right ..))
  · unfold finishCost
    rw [Nat.mul_comm (s.sites+s.edges+1) B]
    exact (boundary_rowWork I s factor B b hr hn vol hd hw).trans (lift (le_max_right ..) (Nat.le_add_left ..))

end PackedHistoryCircuit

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

local notation "rs₀" => rows n r order position channels groups copies


/-- Total number of real frozen birth records across the grid, including any
explicit disabled reservations supplied by the caller. -/
theorem row_slots (holes : ℕ) : Fintype.card (Bottom.Row rs₀ holes) ≤
    T₀*(2+2*Fintype.card (Direction q))+holes := by
  rw [Bottom.card_rows]
  apply Nat.add_le_add_right
  apply (Finset.sum_le_sum (fun c _ => rows_length_le n r order position channels groups copies c)).trans_eq
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id]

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

-- OAI.Computability.BorderVNP.ShortenEnrichedKernelPins
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.NamedKernel

open Crossing Cover Cover.Frame Cover.AddressCircuit Epoch Packing Shortening Shortening.Adaptive
open Shortening.PublicRelative Shortening.PublicSegments Shortening.PreparedBins Shortening.StaticRows Physical
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube

variable {X Y G T T' : Type} [Fintype X] [Fintype Y] [Fintype G] [Fintype T] [Fintype T']

/-- The complete literal native gate count is preserved. -/
theorem scheduled_size (f : Frame (X ⊕ Y) (T ⊕ Unit)) (guess : Y → G) (out : T' → T) :
    (scheduled f guess out).size = f.size := by simp [scheduled]

variable {D m b k : ℕ} [NeZero D] {K : Type*} [Field K] {P : Type} {bits : P → ℕ}
    {e : PaidIdentity K D m} {B : Fin b → Type} [∀ i, Fintype (B i)] {lev w : ℕ → ℕ}

end PackedHistoryCircuit.Normalized.NamedKernel

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEnrichedNamedPath
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath

open Crossing Cover Cover.Frame Epoch Epoch.Round Shortening Shortening.Adaptive Packing Physical
open Shortening.PublicRelative Shortening.PreparedBins NamedKernel
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u v
variable {D m b k : ℕ} [NeZero D] {K : Type u} [Field K] {P : Type} {bits : P → ℕ}
    {e : PaidIdentity K D m} {h H ν : ℝ} (p : SourcePath b e h H ν) (last high : ℕ) (V E : ℕ → ℕ) (w : ℕ)

variable [Fintype P] {Extra : ℕ → Type v} (cap : ℕ → ℕ)

omit [Fintype P] in
/-- Reindexing a physical node to the public history preserves its entire gate count. -/
theorem namedKernels_size (nodes : ∀ i : Fin b, p.Node last high V E w k i) (i : Fin b) :
    (p.namedKernels last high V E w nodes i.val i.isLt).size = (nodes i).size := scheduled_size ..

end PackedHistoryCircuit.Normalized.SourcePath

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedWorkStep
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening Shortening.StaticRows Shortening.PublicParallel Shortening.PublicEndpoints
open Epoch Cover PackedHistoryCircuit PackedHistoryCircuit.Normalized
open Diagonal.ExternalSew.FieldExport ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube

variable {D m k V E n np w : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {A B σ : Type} [Fintype A] [Fintype σ] (seed : A ↪ Fin n)
local notation3 (prettyPrint := false) "sites" => siteCapacity e (k*V) n

variable (a : NodeFields (A := A) (k := k) (V := V) (E := E) (n := n) (np := np) (w := w) e B σ)

/-- Only one copy of the work circuit and the virtual incidence scan is charged. -/
theorem node_size : (node e seed a).size ≤ 7 +
    Fintype.card A*((2*e.count+1) + birthNodes e)*(100*(w+1)^2) +
    (Views.frame (physical e a)).size + sites*3*(100*(w+1)^2) := by
  have hc := (exists_counts (guesses e a)).choose_spec.1
  have hw := (exists_round e seed (parallelRows (childRows e a)) (counts e a)).choose_spec.1
  have he := (exists_directory (physical e a) (work e seed a)).choose_spec.1
  have hz := constants_size σ
  change (counts e a).size ≤ _ at hc
  change (work e seed a).size ≤ _ at hw
  change (words e seed a).size ≤ _ at he
  simp only [guesses,childRows,parallelRows,Frame.initial_size,Frame.select_size,zero_add] at hc hw
  rw [Nat.mul_add (Fintype.card A) (2*e.count+1) (birthNodes e),Nat.add_mul]
  simp only [node,Frame.subst_size]
  omega

set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
variable {lev d : ℕ} {Bin P : Type} [Fintype Bin] [Fintype P] {bits : P → ℕ}
variable {child : Fin k → PlacedPack D P bits K (Cube D) d}

variable (s : Stage m Bin lev child) (names : ∀ i, (child i).pack.layout.Site ↪ Fin V)
variable (q : s.Index e) (pdir : Directory (s.result e q) (siteCapacity e (k*V) n) E)
variable (seedID : ((Cube D → Deck (lev+1)) × Bin) ↪ Fin n)
variable (src : NodeFields (A := ((Cube D → Deck (lev+1)) × Bin)) (k := k) (V := V) (E := E)
    (n := n) (np := np) (w := w) e B σ)
variable (port : (Fin k × P) ↪ Fin np) (position : e.Entry → ℕ) (binName : ((Cube D → Deck (lev+1)) × Bin) → ℕ)
variable (old : ∀ i, (child i).pack.layout.Site → Site) (cuts : s.input.layout.Site → List Slice)





end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedWorkJoint
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening.StaticRows Shortening.PublicSegments
open PackedHistoryCircuit VPVNP.VerifierNetwork
open scoped Classical

variable {D m k V E n np w : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {A B Old : Type} [Fintype A] [Fintype B] [Fintype Old]





variable (seed : A ↪ Fin n) (host width : Fin np → ℕ) (fit : siteCapacity e (k*V) n ≤ 2^w)

variable (geom : Frame ((Fin k × Old) ⊕ (A × Fin e.count × Fin w)) (SavedPins B (siteCapacity e (k*V) n) E w ⊕ Unit))

theorem jointNode_size : (jointNode e seed host width fit geom).size =
    geom.size + (node e seed (jointFields (Old := Old) (B := B) (E := E) e host width fit)).size := by
  simp [jointNode,Retained.joint_size,shape]

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedWorkReturn
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening Shortening.PublicCapacity PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] {k oldV rootV newV w : ℕ}

variable (geom : Frame ((Fin k × X) ⊕ Y) Z) (h : newV = rootV)

/-- Passing the two arrays through the post-frame has zero additional gate cost. -/
theorem returnFrame_size : (returnFrame (oldV := oldV) (w := w) geom h).size = geom.size := by simp [returnFrame]

variable (x : Fin k × WithWidths X oldV w → Bool) (y : WithWidths Y rootV w → Bool)

end Packing.Inherited.WorkWords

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

/-- On the fixed site schedule the actual calibrated copy and rectangular
growth rates pay for the entire accepted-word circuit and all of its count
pins, including every boundary pass and every repeated bottom input. -/
theorem eventually_schedule_history {a x : ℕ} (s : EpochScales S a x) (C exponent Q : ℕ) :
    ∃ ω : ℝ, 0<ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r → (r:ℝ) ≤ 2^((n:ℝ)^ω) →
      let T := epochs s.τ n
      let start := CoverScale.initialDepth (Cube D) r n
      let V := CoverScale.sites (Cube D) start
      ∀ (σ : Type) [Fintype σ] (O : ℕ → Type) (W G : ℕ → ℕ → Type)
        [∀ t, Fintype (O t)] [∀ t j, Fintype (W t j)] [∀ t j, Fintype (G t j)]
        (f : Frame σ (O 0)) (inner : ∀ t, t<T → Steps S.fanIn S.rounds (W t) (G t))
        (pre : ∀ t, t<T → Frame (Fin (S.fanIn^S.rounds) × O t) (Fin (S.fanIn^S.rounds) × W t 0))
        (post : ∀ t, t<T → Frame ((Fin (S.fanIn^S.rounds) × O t) ⊕ W t S.rounds) (O (t+1))),
        RectangleWork e (interiors S) V (logWidth r n) C exponent (seedCount S start) (bottom (D:=D) start) f inner pre post →
        ((Q*(compile (nestedSteps inner pre post) T le_rfl (repeatLeaf (S.fanIn^S.rounds) f T)).size +
          Fintype.card (Slot (S.fanIn^S.rounds) (fun t => Slot S.fanIn (G t) S.rounds) T) : ℕ) : ℝ) <
          r*(n:ℝ)^(92/100:ℝ) := by
  have hτ : 0<(s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have copies := s.rate (epochCopies_pos S) (epochGrowth_bounds S x).2.1
  have growth := s.rate (epochFactor_pos e S.positiveFanIn S.rounds (interiors S) (bins S))
    (epochGrowth_bounds S x).2.2.2.2.1
  have ht : (s.τ:ℝ)*Real.logb 2 (S.fanIn^S.rounds : ℕ) ≤ (s.α:ℝ) :=
    copies.trans (by linarith [show 0 < (s.α:ℝ) by exact_mod_cast s.alpha_pos])
  obtain ⟨ω,hω,work⟩ := eventually_rectangular_history_92 e (interiors S) (bins S) C exponent Q
    s.alpha_small hτ s.tau_small S.positiveFanIn ht growth
  let dirs := Fintype.card (DeckGrid.Direction (Fintype.card (Cube D)))
  refine ⟨ω,hω,?_⟩
  filter_upwards [work (dirs+3) (by positivity),eventually_grid_volume (Cube D) dirs,
    eventually_ranges S s (fun _ => 0) (fun _ => 0)] with n bound bottomBound ranges
  intro r hr hr' T start V
  exact bound r hr hr' V (seedCount S start) (bottom (D:=D) start) (ranges r hr).1 (bottomBound r hr)

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryNormalizedCompilation
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Packing Catalog Adaptive PublicCapacity
open Shortening.PreparedBins Shortening.PublicRelative Shortening.PublicSegments
open VPVNP.VerifierNetwork (Frame)
open scoped Classical
attribute [local instance] portFintype

universe u
variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {start T t : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {shape : ℕ → Shape}
    (deep : S.floor+1+S.drop*T ≤ start) (ht : t<T) (budget V E cap : ℕ → ℕ) (w : ℕ)
    (endShape : shape (t+1) = ⟨V S.rounds,E S.rounds⟩)

local notation "high" => S.high (offset S start t)




variable {deep ht budget V E cap w endShape}

open scoped BorderVNP.Epoch.Cube in
set_option maxHeartbeats 800000 in
/-- Scheduling the inner histogram coordinates retains the actual node gate count. -/
theorem Compilation.step_size
    {nodes : ∀ i : Fin S.rounds, S.source.Node S.last (S.high (offset S start t)) V E w S.fanIn i}
    (A : Compilation (bits := bits) deep ht budget V E cap w endShape nodes) (i : Fin S.rounds) : (A.epoch.step i.val i.isLt).size = (nodes i).size :=
  S.source.namedKernels_size S.last high V E w nodes i

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryNormalizedProcessor
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Adaptive Packing PublicCapacity
open Diagonal TeamScales Filter EnrichedOuter
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u
variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- The two boundary rectangles both fit the chosen processor word width.
The first and last actual inner stages witness these two inequalities. -/
theorem boundary_fits {r n start t : ℕ} {den cut : Fin S.rounds → ℕ}
    (range : ∀ i : Fin S.rounds, Ranges S r n start t i (den i) (cut i)) :
    ((boundaryShape S start t).subdivide (interiors S)).sites ≤ 2^(60*logWidth r n) ∧
      (boundaryShape S start (t+1)).sites ≤ 2^(60*logWidth r n) := by
  let first : Fin S.rounds := ⟨0,S.rounds_pos⟩
  let last : Fin S.rounds := ⟨S.rounds-1,by have := S.rounds_pos; omega⟩
  have hfirst := (range first).words.2.2.2.1
  have hlast := (range last).words.2.2.2.2.2.2.1
  constructor
  · exact (Nat.le_mul_of_pos_left _ S.positiveFanIn).trans hfirst
  · have h : last.val+1 = S.rounds := by change S.rounds-1+1 = S.rounds; have := S.rounds_pos; omega
    change (before S start t (last.val+1)).sites ≤ _ at hlast
    rw [h] at hlast
    exact hlast

variable {S} {P : Type} [Fintype P] (bits : P → ℕ) {start T : ℕ}
    (deep : S.floor+1+S.drop*T ≤ start) (budget : ℕ → ℕ) (cap : ℕ → ℕ → ℕ) (w : ℕ)






variable {bits deep budget cap w} (C : Compiled bits deep budget cap w)

/-- The inner guard and pin allocation of the actual selected outer machine
use exactly the gates of the measured native source node. -/
theorem Compiled.node_size (t : ℕ) (ht : t<T) (i : Fin S.rounds) :
    ((C.machine t ht).step i.val i.isLt).size = (C.nodes t ht i).size :=
  (C.atLevel t ht).step_size i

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

/-- Stage data are the fixed retained, seed and hook rows on the full parallel old rectangle. -/
theorem actual_roundSlots (start t j w : ℕ) (A : Type*) [Fintype A] (arity : Fintype.card A = seedCount S start t j) :
    let old := (before S start t j).parallel S.fanIn
    let np := portSlots S start t (j+1)
    let next := physicalRows (before S start t (j+1))
    Fintype.card (RoundRows e (0,false) A old.edges np) ≤ roundSlots e (0,false)*next ∧
      Fintype.card (RoundData e (0,false) A old.edges np w) ≤ roundSlots e (0,false)*next*w := by
  intro old np next
  have room : np ≤ old.sites := by
    change S.fanIn^(j+1)*_ ≤ S.fanIn*_
    rw [pow_succ',Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ ((ports_fit S start).2 t j)
  exact round_cards e (0,false) old np w _ A room arity

/-- Static endpoint/port/relay rows of the physical subdivision on the original grouped ports. -/
theorem actual_subdivisionSlots (start t : ℕ) :
    let s := boundary S start t
    Fintype.card (Subdivision.Gates.Row s.edges (portSlots S start t 0) (interiors S)) ≤
      2*physicalRows (before S start t 0) := by
  intro s
  exact subdivision_card s _ _ (by simpa only [portSlots,pow_zero,one_mul] using (ports_fit S start).1 t)

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedWorkCompilationReturn
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary.Compilation

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.Inherited.WorkWords
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2000000

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : SiteSchedule e} {shape : ℕ → Shape}
    {start T t w : ℕ} {budget V E cap : ℕ → ℕ}
    {deep : S.floor+1+S.drop*T ≤ start} {ht : t<T} {endShape : shape (t+1) = ⟨V S.rounds,E S.rounds⟩}
    {nodes : ∀ i : Fin S.rounds, S.source.Node S.last (S.high (offset S start t)) V E w S.fanIn i}
    (A : Compilation (bits := bits) deep ht budget V E cap w endShape nodes)






theorem widthPost_size : A.widthPost.size = A.post.size := returnFrame_size ..

variable (rows : A.epoch.F.SiteRows)
    (c : Fin (fan S) → Admissible (Good (S := S) (start := start) (bits := bits) (shape := shape) (w := w) budget) t)
    (old : ∀ i, Site.Programs (c i).val.pack.layout) (number : e.Entry → ℕ) (q : A.epoch.F.Hist (A.epoch.run c).flat)

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary.Compilation

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenScheduledRange
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open Cover Cover.AddressCircuit Epoch Crossing Shortening Shortening.StaticRows Shortening.PublicDenseReceipt
open PackedHistoryCircuit PackedHistoryCircuit.Normalized.SelectedSchedule PublicCapacity TeamScales
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : Normalized.SiteSchedule e)

/-- The immutable writer's lookup keys, cut and count pass widths, and actual
successor rectangle sorting width all fit the same fixed multiple of the public word. -/
theorem writer_ranges {r n start t : ℕ} {i : Fin S.rounds} {den cut : ℕ}
    (ready : Ranges S r n start t i den cut) (hn : 1≤n) (hr : 1≤r) :
    let lev := stageLevel S start t (i.val+1)
    let M := S.fanIn*(before S start t i).edges
    let A := seedCount S start t i
    let w := 60*logWidth r n
    let L := writerWidth S*logWidth r n
    let next := before S start t (i.val+1)
    1≤L ∧ w≤L ∧ Nat.clog 2 (A+M)+operandBits D (S.source.pattern i).bins.Bin lev+w+1 ≤ L ∧
      w+Nat.clog 2 (e.count+1)+1 ≤ L ∧ Nat.clog 2 (12*(next.sites+next.edges+1)) ≤ L := by
  intro lev M A w L next
  let l := logWidth r n
  have hl : 1≤l := by
    rw [show l=Nat.clog 2 (2*n*r) from public_logWidth n r]
    exact (by decide : 1≤Nat.clog 2 2).trans (Nat.clog_mono_right 2 (by nlinarith [Nat.mul_le_mul hn hr]))
  let T := 2^w
  obtain ⟨_,_,_,_,rows,seeds,sites,edges,_,_,logs⟩ := ready.words
  change M ≤ T at rows
  change A ≤ T at seeds
  change next.sites ≤ T at sites
  change next.edges ≤ T at edges
  have sort : Nat.clog 2 (A+M) ≤ w+1 := Nat.clog_le_of_le_pow (by rw [pow_succ]; change A+M ≤ T*2; omega)
  have hT : 1 ≤ T := Nat.one_le_two_pow
  have high : Nat.clog 2 (12*(next.sites+next.edges+1)) ≤ w+6 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add]
    change 12*(next.sites+next.edges+1) ≤ T*64
    omega
  let vol := CoverScale.sites (Cube D) lev
  change Nat.clog 2 (T+vol+2)+1 ≤ 63*l at logs
  have v := Nat.clog_mono_right 2 (show vol ≤ T+vol+2 by omega)
  have depth := PublicPopulation.depth_le_clog_tiles (Cube D) (lev+1)
  change lev+1 ≤ Nat.clog 2 vol+2 at depth
  have dl : lev+2 ≤ 66*l := by omega
  let B := Nat.clog 2 (bins S)
  let q := Fintype.card (Cube D)
  have bin : Nat.clog 2 (Fintype.card (S.source.pattern i).bins.Bin) ≤ B :=
    Nat.clog_mono_right 2 (Finset.le_sup (f := fun j => Fintype.card (S.source.pattern j).bins.Bin) (Finset.mem_univ i))
  have key : operandBits D (S.source.pattern i).bins.Bin lev ≤ (B+90*q*66)*l := by
    change Nat.clog 2 (Fintype.card (S.source.pattern i).bins.Bin)+q*(30*((lev+1)+1)*3) ≤ _
    nlinarith only [bin,Nat.le_mul_of_pos_right B hl,Nat.mul_le_mul_left (90*q) dl]
  have total : (140+B+90*q*66+Nat.clog 2 (e.count+1))*l = L := rfl
  have term := Nat.le_mul_of_pos_right (Nat.clog 2 (e.count+1)) hl
  have word : w=60*l := rfl
  rw [←total]
  constructor
  · nlinarith only [hl]
  constructor
  · nlinarith only [word]
  constructor
  · nlinarith only [sort,key,word,hl]
  constructor
  · nlinarith only [word,hl,term]
  · nlinarith only [high,word,hl]

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenNodeProgram
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Node

open CellSparse Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open DirectoryCircuit InheritedBank CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D m n s old np C C' d d' k k' w binBits : ℕ} [NeZero D] {K : Type*} [Field K]
variable (e : PaidIdentity K D m) (first : Fin D × Bool) (hm : 0 < m)
variable {A : Type} [Fintype A] (seed : A ↪ Fin n)
variable {σ R B : Type*} [Fintype σ] [Fintype R] [Fintype B] (S : Schema R B)
variable (carried : Frame σ (Pins R B d'))
variable (oldF : Fields s old np C d k w σ)
variable (newF : Fields (siteCapacity e s n) (edgeCapacity e old n) np C' d' k' w σ)
variable (cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w))
variable (counts : Frame σ (A × Option (Fin e.count) × Fin w))
variable (work extent : Fin s → Fin w → σ) (occupied : Fin old → σ) (ports : Fin np → Bool)
variable (successor : Fin (edgeCapacity e old n) → σ)



local notation3 (prettyPrint := false) "hf" => hook e seed newF cut counts successor

/-- Complete size bound of the uniform node emitter, charging every actual gate list. -/
theorem frame_size : (frame e first hm seed carried oldF newF cut counts work extent occupied ports successor).size ≤
    carried.size +
      ((LayerRows.budget e oldF newF cut work extent + lookupCost s (Fintype.card (Layer.Row old D np)) d d') +
      ((Fintype.card (Birth.Row e first A)*(1+d') + (counts.size+(Views.frame newF).size+6+
          Fintype.card A*((InheritedProfile.adjustNodes e + BankCircuit.headerNodes D e.count m + PaidBox.nodeBound e +
            BankJoint.nodes e first)*(100*(w+1)^2)))) +
        (counts.size+PackedDeckScore.queryCost (PackedDeckScore.batchBits (A × (Fin D × Bool)) (InheritedHook.Row old D)) d' w+
         cut.size+(Views.frame newF).size+1+Fintype.card (InheritedHook.Row old D)*(InheritedHook.nodes e*(100*(w+1)^2))))) := by
  simp only [frame,nodeFrame_size]
  have hl := (LayerRows.exists_successor_layer.{_,_,0} e oldF newF cut work extent occupied ports successor).choose_spec.1
  have hb := (Birth.exists_mainSection e first seed newF counts hm).choose_spec.1
  have hh := InheritedHook.native_size e seed newF counts cut successor
  rw [show (hf).size = (InheritedHook.native e seed newF counts cut successor).size from rfl]
  exact Nat.add_le_add_left (Nat.add_le_add hl (Nat.add_le_add hb hh)) _

variable (pop : PublicPopulation.Pins (Fin old) σ binBits w) (code : A ↪ Fin (2^binBits))
variable (perm : Fin D → Equiv.Perm A) (cuts : InheritedHook.ComputesCuts (m := m) pop code perm cut)
variable {P : Type} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K) (slot : p.layout.Edge ↪ Fin old)
variable (bin : p.layout.Edge → Option A) (positive : p.layout.Edge → Bool)
variable (q : Counts e (densePack p slot) (CutCircuit.denseBin p.layout slot bin) perm)
variable (siteID : p.layout.Site ↪ Fin s) (portID : P ↪ Fin np) (states : p.layout.Site → Site)
variable (prior payload : p.layout.Site → ℕ) (position : e.Entry → ℕ)

variable (cell : (G e first perm p slot bin positive q).Site → Fin C') (aux : (G e first perm p slot bin positive q).Site → ℕ)
local notation3 (prettyPrint := false) "p₀" => packed p slot
local notation3 (prettyPrint := false) "bin₀" => labels p slot bin
local notation3 (prettyPrint := false) "or₀" => orient p slot positive
local notation3 (prettyPrint := false) "oldID" => CutCircuit.denseRows p.layout slot

local notation3 (prettyPrint := false) "eID" => outputRows e p₀ bin₀ perm or₀ first q oldID seed


local notation3 (prettyPrint := false) "pieces" name => (fun v => Layer.orderedCuts p₀ oldID portID v e bin₀ perm name or₀ first q eID)

end Packing.Inherited.FrozenTape.Node

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSubdivisionGateFrozen
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision.Gates

open Crossing Shortening Shortening.PublicCapacity ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D np extra C C' d d' k k' w : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    {N : Network D P bits} {s : Shape} {σ : Type*} [Fintype σ]
variable (old : Rows s N) (route : N.WireRoutes) (fit : ∀ e, route.interior e ≤ extra)
variable (portID : P ↪ Fin np)
variable (oldF : CellAddressCircuit.Fields s.sites s.edges np C d k w σ)
variable (newF : CellAddressCircuit.Fields (s.sites+extra*s.edges) ((extra+1)*s.edges) np C' d' k' w σ)
variable (work extent : Fin s.sites → Fin w → σ) (present : Fin ((extra+1)*s.edges) → σ)


variable {x : σ → Bool}


variable (prior : N.Site → Site)
variable (oldData : Views.EndpointData N oldF old.site old.edge portID x)
variable (newData : Views.EndpointData (N.subdivide route) newF (old.subdivide route extra fit).site
  (old.subdivide route extra fit).edge portID x)
variable (oldFit : ∀ v, incoming N v < 2^w) (newFit : ∀ v, incoming (N.subdivide route) v < 2^w)
variable (live : ∀ i, x (present i) = true ↔ i ∈ Set.range (old.subdivide route extra fit).edge)
variable (shape : ∀ e, route.interior e = 0 ∨ route.interior e = extra)
variable (hw : ∀ v, value (x ∘ work (old.site v)) = (prior v).work)
variable (he : ∀ v, value (x ∘ extent (old.site v)) = (prior v).size)

/-- Gate charge of the frozen subdivision packet source. -/
theorem frozen_size : (frozen oldF newF work extent present).size ≤
    (inputs oldF newF work extent present).size+1+Fintype.card (Row s.edges np extra)*(4500*(w+1)^2) :=
  (Classical.choose_spec (emit_subdivision oldF newF work extent present)).1



end Packing.Inherited.Subdivision.Gates

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenSubdivisionTape
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision.Gates

open Crossing Shortening Shortening.PublicCapacity ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D np extra C C' d d' k k' w : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    {N : Network D P bits} {s : Shape} {σ : Type*} [Fintype σ]
variable (old : Rows s N) (route : N.WireRoutes) (fit : ∀ e, route.interior e ≤ extra)
variable (portID : P ↪ Fin np)
variable (oldF : CellAddressCircuit.Fields s.sites s.edges np C d k w σ)
variable (newF : CellAddressCircuit.Fields (s.sites+extra*s.edges) ((extra+1)*s.edges) np C' d' k' w σ)
variable (work extent : Fin s.sites → Fin w → σ) (present : Fin ((extra+1)*s.edges) → σ)


variable {x : σ → Bool}


variable (prior : N.Site → Site)
variable (oldData : Views.EndpointData N oldF old.site old.edge portID x)
variable (newData : Views.EndpointData (N.subdivide route) newF (old.subdivide route extra fit).site
  (old.subdivide route extra fit).edge portID x)
variable (oldFit : ∀ v, incoming N v < 2^w) (newFit : ∀ v, incoming (N.subdivide route) v < 2^w)
variable (live : ∀ i, x (present i) = true ↔ i ∈ Set.range (old.subdivide route extra fit).edge)
variable (shape : ∀ e, route.interior e = 0 ∨ route.interior e = extra)
variable (hw : ∀ v, value (x ∘ work (old.site v)) = (prior v).work)
variable (he : ∀ v, value (x ∘ extent (old.site v)) = (prior v).size)

open FrozenTape

/-- Relocation adds no gates to the original fixed nine-field emitter. -/
theorem tapeFrame_size : (tapeFrame oldF newF work extent present).size =
    (frozen oldF newF work extent present).size := NineWords.adapt_size _

end Packing.Inherited.Subdivision.Gates

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenSubdivisionImage
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision.Gates

open Crossing Shortening Shortening.PublicCapacity ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D np extra C C' d d' k k' w : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    {N : Network D P bits} {s : Shape} {σ : Type*} [Fintype σ]
variable (old : Rows s N) (route : N.WireRoutes) (fit : ∀ e, route.interior e ≤ extra)
variable (portID : P ↪ Fin np)
variable (oldF : CellAddressCircuit.Fields s.sites s.edges np C d k w σ)
variable (newF : CellAddressCircuit.Fields (s.sites+extra*s.edges) ((extra+1)*s.edges) np C' d' k' w σ)
variable (work extent : Fin s.sites → Fin w → σ) (present : Fin ((extra+1)*s.edges) → σ)


variable {x : σ → Bool}


variable (prior : Site.Programs N)
variable (oldData : Views.EndpointData N oldF old.site old.edge portID x)
variable (newData : Views.EndpointData (N.subdivide route) newF (old.subdivide route extra fit).site
  (old.subdivide route extra fit).edge portID x)
variable (oldFit : ∀ v, incoming N v < 2^w) (newFit : ∀ v, incoming (N.subdivide route) v < 2^w)
variable (live : ∀ i, x (present i) = true ↔ i ∈ Set.range (old.subdivide route extra fit).edge)
variable (shape : ∀ e, route.interior e = 0 ∨ route.interior e = extra)
variable (hw : ∀ v, value (x ∘ work (old.site v)) = (prior v).program.work)
variable (he : ∀ v, value (x ∘ extent (old.site v)) = (prior v).program.size)

open FrozenTape
variable {R B : Type*} [Fintype R] [Fintype B] (S : Schema R B) (previous : Frame σ (FrozenTape.Pins R B d))

/-- The complete tape charges the previous block, the one sparse owner-key translation,
and the subdivision's own nine-field frame, without expanding private factor entries. -/
theorem completeTape_size :
    (completeTape oldF newF work extent present previous).size =
      previous.size + (FrozenTape.rekey (R:=R) (B:=B) oldF.sites (retainedCodes newF)).size +
        (frozen oldF newF work extent present).size := by
  simp [completeTape,appendFrame_size,Frame.subst_size,tapeFrame_size]

end Packing.Inherited.Subdivision.Gates

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedWorkHorizon
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.StaticRows
open Packing PublicCapacity EnrichedOuter InheritedBank TeamScales
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
variable {start T w : ℕ}

/-- The actual selected range certificate supplies the site word fits. -/
theorem WidthRanges.of_ranges {r n : ℕ} {den cut : Fin S.rounds → ℕ}
    (ranges : ∀ t, t<T → ∀ i : Fin S.rounds, Ranges S r n start t i (den i) (cut i)) :
    WidthRanges S start T (60*logWidth r n) :=
  ⟨fun t ht => (boundary_fits S (ranges t ht)).1,
   fun t ht i => (ranges t ht i).words.2.2.2.2.2.2.1⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule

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

-- OAI.Computability.BorderVNP.PackedInheritedWorkPrepFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords.Prep

open Crossing Shortening Shortening.PublicCapacity Shortening.PublicEndpoints
open PackedHistoryCircuit Diagonal.ExternalSew.FieldExport VPVNP.VerifierNetwork
open CellAddressCircuit CellAddressViews
open scoped Classical

variable {s : Shape} {V E w n : ℕ} (extra : ℕ) (hv : V = (s.subdivide extra).sites)
variable {σ B : Type} [Fintype σ]
variable (previous : Fin s.sites × Fin w → σ) (endpoint : Inputs B V E w w → σ)
variable (p : Ports n) (fit : V ≤ 2^w)

theorem cell_size : (cell extra hv previous endpoint p fit).size ≤ charge V E n w := by
  have hwork := subdivision_size extra (Frame.initial (Sum.inl ∘ previous : _ → σ ⊕ Bool))
  have hs := (exists_directory (fields endpoint p fit) (workTable extra hv previous)).choose_spec.1
  have hg := Views.frame_size (fields endpoint p fit)
  have hc := constants_size σ
  simp only [Frame.initial_size,zero_add] at hwork
  have h₀ : (workTable extra hv previous).size ≤ 1 := hwork
  simp only [cell,Frame.subst_size,charge]
  exact (Nat.add_le_add hc hs).trans (by omega)

variable {D : ℕ} {Q : Type} [Fintype Q] {bits : Q → ℕ} (N : Network D Q bits)
variable (sites : N.Site ↪ Fin V) (edges : N.Edge ↪ Fin E) (dummy : Fin E → N.Site) (ports : Q ↪ Fin n)
variable (x : σ → Bool) (programs : Site.Programs N)

variable {k : ℕ} {Old : Type} [Fintype Old] [Fintype B]




variable (g : Frame (Fin k × Old) (Fin k × SavedPins B V E w))

theorem batch_size : (batch extra hv p fit g).size ≤ g.size + 1 + k*charge V E n w := by
  let f := children (Old := Old) (B := B) (E := E) (k := k) extra hv p fit
  have h := (exists_parallelFrames f).choose_spec.1
  have each (i : Fin k) : (f i).size ≤ charge V E n w := cell_size ..
  have total : ∑ i, (f i).size ≤ k*charge V E n w := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i)
  change ((exists_parallelFrames f).choose.withInput.select _ |>.subst (shapePass g).withInput).size ≤ _
  simp only [shapePass,Frame.subst_size,Frame.withInput_size,Frame.select_size,Frame.initial_size,zero_add]
  omega

variable (x' : Fin k × WithWidths Old s.sites w → Bool)

end Packing.Inherited.WorkWords.Prep

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenPrepBatch
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.PrepBatch

open Crossing Shortening Shortening.PublicCapacity Shortening.PublicEndpoints
open PackedHistoryCircuit WorkWords Subdivision Diagonal.ExternalSew.FieldExport
open VPVNP.VerifierNetwork ParseBatchSort

variable {k w np extra : ℕ} {s : Shape} (T : Format)
    {Old A B : Type} [Fintype Old] [Fintype B]





variable (prior : Inputs A s.sites s.edges w w → Old) (ports : WorkWords.Ports np) (fit : (s.subdivide extra).sites ≤ 2^w)

local notation3 (prettyPrint := false) "F0" => oldFields (B := B) T prior ports fit
local notation3 (prettyPrint := false) "F1" => newFields (B := B) (Old := Old) T ports fit
local notation3 (prettyPrint := false) "words" => siteWord (B := B) (Old := Old) (extra := extra) T
local notation3 (prettyPrint := false) "present" => hopPresent (B := B) (Old := Old) (s := s) (extra := extra) (w := w) T
local notation3 (prettyPrint := false) "initial" => earlier (B := B) (Old := Old) (s := s) (extra := extra) (w := w) T


theorem leaf_size (i : Fin k) : (leaf (B := B) T prior ports fit i).size ≤ leafCharge (B := B) T prior ports fit i := by
  have h := Gates.completeTape_size (s := s) (extra := extra) (F0 i) (F1 i)
    (words i false) (words i true) (present i) (initial i)
  simp only [earlier,Frame.initial_size,Nat.zero_add] at h
  exact h.trans_le (Nat.add_le_add (rekey_size ..) (Gates.frozen_size ..))

variable (pre : Frame (Fin k × WithWidths Old s.sites w) (Fin k × WithWidths (SavedPins B (s.subdivide extra).sites (s.subdivide extra).edges w) (s.subdivide extra).sites w))

/-- The gate list charges the shared width-bearing pass once, and each original child once. -/
theorem batch_size : (batch T prior ports fit pre).size ≤ pre.size + 3 +
    ∑ i : Fin k, leafCharge (B := B) T prior ports fit i := by
  have hj : (joint T pre).size ≤ pre.size + 2 := by
    simp only [joint,Frame.subst_size,Frame.withInput_size,Frame.initial_size,Nat.zero_add]
    exact Nat.add_le_add_left (constants_size _) _
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin k) _ => leaf_size (B := B) T prior ports fit i)
  have hf := (exists_parallelFrames (leaf (k := k) (B := B) T prior ports fit)).choose_spec.1
  simp only [batch,Frame.subst_size,Frame.select_size,Frame.withInput_size,copies]
  omega

variable (x : Fin k × T.Output Old s.sites w w → Bool)

end Packing.Inherited.FrozenTape.PrepBatch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenCarryCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open Crossing Cover Epoch Shortening Shortening.PublicCapacity Diagonal Filter TeamScales
open PackedHistoryCircuit PackedHistoryCircuit.Normalized.SelectedSchedule VPVNP.VerifierNetwork
open CellPacketGeometry.LiveWords

open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : Normalized.SiteSchedule e)

/-- The real cumulative public slots, including all padded candidates, occupy
at most a linear number of physical rows per preceding stage. -/
theorem priorSlots_le (start base C : ℕ) (hb : base ≤ C*physicalRows (bottom (D := D) start))
    (hsub : 2≤C) (hf : roundSlots e (0,false) ≤ C) (t j : ℕ) :
    priorSlots S start base t j ≤ ((t*(S.rounds+1)+j+2)*C)*physicalRows (before S start t j) := by
  have sub (t : ℕ) := (actual_subdivisionSlots S start t).trans (Nat.mul_le_mul_right _ hsub)
  have fresh (t j : ℕ) :=
    ((actual_roundSlots S start t j 0 (Fin (seedCount S start t j)) (Fintype.card_fin _)).1).trans
      (Nat.mul_le_mul_right _ hf)
  exact (historySlots_le S start base C (subdividedSlots S start) (freshSlots S start) hb sub fresh).2 t j

private theorem logRows (slots L C : ℕ) (hL : 1≤L) (fit : slots ≤ C*L*2^(60*L)) :
    Nat.clog 2 slots ≤ (Nat.clog 2 C+61)*L := by
  apply Nat.clog_le_of_le_pow
  have hC : C ≤ 2^(Nat.clog 2 C*L) := (Nat.le_pow_clog (by decide) C).trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ hL))
  have hL' : L ≤ 2^L := (Nat.lt_two_pow_self (n := L)).le
  exact fit.trans ((Nat.mul_le_mul_right _ (Nat.mul_le_mul hC hL')).trans_eq (by
    rw [←pow_add,←pow_add]; congr 1; ring))

/-- The public numerical lookup cost at every attained height, including all prior row slots. -/
theorem eventually_carry_cost {a x : ℕ} (s : EpochScales S a x) (C₀ : ℕ) :
    ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r →
      let start := CoverScale.initialDepth (Cube D) r n
      let V := CoverScale.sites (Cube D) start
      let w := 60*logWidth r n
      ∀ base : ℕ, base ≤ C₀*physicalRows (bottom (D := D) start) →
      ∀ t < epochs s.τ n, ∀ j : Fin S.rounds,
        let shape := before S start t j
        ∀ requests ≤ priorSlots S start base t j,
          1+S.fanIn*lookupCost shape.sites requests w w ≤ rowWork C V (logWidth r n) 4 (shape.parallel S.fanIn) := by
  let C := max C₀ (max 2 (roundSlots e (0,false)))
  let Z := (2*S.rounds+3)*C
  let F := 2*(Z+1)
  let Y := Nat.clog 2 F+62
  let A := 1+1000*(Z+2)*(Y+1)^3*S.fanIn
  refine ⟨A,?_⟩
  have τ : 0 ≤ (s.τ:ℝ) := by exact_mod_cast s.tau_pos.le
  have τ1 : (s.τ:ℝ) ≤ 1 := by linarith [s.tau_small,s.alpha_small]
  filter_upwards [eventually_ranges S s (fun _ => 0) (fun _ => 0),eventually_ge_atTop 1] with n rang hn
  intro r hr start V w base hb t ht j shape requestCount count
  let L := logWidth r n
  let N := physicalRows shape
  let joined := shape.parallel S.fanIn
  have hL : 1 ≤ L := by
    rw [show L=Nat.clog 2 (2*n*r) from public_logWidth n r]
    exact (by decide : 1 ≤ Nat.clog 2 2).trans (Nat.clog_mono_right 2 (by nlinarith [Nat.mul_le_mul hn hr]))
  have et : epochs s.τ n ≤ L := by exact_mod_cast OAI.Computability.BorderVNP.Packing.epoch_le_logWidth τ τ1 hn hr
  have stage : t*(S.rounds+1)+j.val+2 ≤ (2*S.rounds+3)*L := by
    have hi := Nat.mul_le_mul_right (S.rounds+1) (ht.le.trans et)
    have hj := j.isLt.le.trans (Nat.le_mul_of_pos_right S.rounds hL)
    nlinarith only [hi,hj,hL]
  have hc := priorSlots_le S start base C (hb.trans (Nat.mul_le_mul_right _ (le_max_left ..)))
    ((le_max_left ..).trans (le_max_right ..)) ((le_max_right ..).trans (le_max_right ..)) t j
  have query : requestCount ≤ Z*L*N := count.trans (hc.trans (by
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ stage)).trans_eq (by dsimp only [Z]; ring)))
  have small : shape.sites ≤ N := Nat.le_add_right _ _
  have small' : N ≤ 2*2^(60*L) := by
    have q := (rang r hr).2 t ht j
    have hs := (Nat.le_mul_of_pos_left shape.sites S.positiveFanIn).trans q.words.2.2.2.1
    have he := (Nat.le_mul_of_pos_left shape.edges S.positiveFanIn).trans q.words.2.2.2.2.1
    change shape.sites ≤ 2^(60*L) at hs
    change shape.edges ≤ 2^(60*L) at he
    change shape.sites+shape.edges ≤ _
    omega
  have requests : shape.sites+requestCount ≤ (Z+1)*L*N := by
    have nL := Nat.le_mul_of_pos_left N hL
    nlinarith only [small,query,nL]
  have index : Nat.clog 2 (shape.sites+requestCount) ≤ Y*L := by
    apply (logRows _ L F hL (requests.trans ((Nat.mul_le_mul_left _ small').trans_eq (by dsimp only [F]; ring)))).trans
    exact Nat.mul_le_mul_right L (by dsimp only [Y]; omega)
  have code : w ≤ Y*L := by
    change 60*L ≤ _
    exact Nat.mul_le_mul_right L (by dsimp only [Y]; omega)
  have lookup := lookupCost_cubic shape.sites (requestCount) w w (Y*L) index code code
  have joint : N ≤ joined.volume V := by
    have hr : N ≤ physicalRows joined := (Nat.le_mul_of_pos_left N S.positiveFanIn).trans_eq (parallel_physicalRows shape S.fanIn).symm
    exact hr.trans (by unfold physicalRows Shape.volume; omega)
  have one : 1 ≤ joined.volume V := by unfold Shape.volume; omega
  have req : shape.sites+requestCount+1 ≤ (Z+2)*L*joined.volume V := by
    have r₁ := requests.trans (Nat.mul_le_mul_left _ joint)
    have c := Nat.mul_pos hL one
    nlinarith only [r₁,c]
  have cap : Y*L+1 ≤ (Y+1)*L := by nlinarith only [hL]
  have unit : 1 ≤ joined.volume V*L^4 := Nat.mul_pos one (Nat.one_le_pow _ _ hL)
  apply (Nat.add_le_add_left (Nat.mul_le_mul_left S.fanIn lookup) 1).trans
  change _ ≤ A*joined.volume V*L^4
  calc
    _ ≤ joined.volume V*L^4 + S.fanIn*(1000*((Z+2)*L*joined.volume V)*((Y+1)*L)^3) :=
      Nat.add_le_add unit (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ req) (Nat.pow_le_pow_left cap _)))
    _ = _ := by dsimp only [A]; ring

end Packing.Inherited.FrozenTape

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

-- OAI.Computability.BorderVNP.PackedInheritedWorkPrep
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary.Compilation

open Cover Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.PhysicalEpochs Packing.Inherited Packing.Inherited.WorkWords Diagonal.ExternalSew Diagonal.ExternalSew.FieldExport
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000
set_option maxRecDepth 2200
set_option backward.isDefEq.respectTransparency false

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : SiteSchedule e} {shape : ℕ → Shape}
    {start T t w : ℕ} {budget V E cap : ℕ → ℕ}
    {deep : S.floor+1+S.drop*T ≤ start} {ht : t<T} {endShape : shape (t+1) = ⟨V S.rounds,E S.rounds⟩}
    {nodes : ∀ i : Fin S.rounds, S.source.Node S.last (S.high (offset S start t)) V E w S.fanIn i}
    (A : Compilation (bits := bits) deep ht budget V E cap w endShape nodes)


local notation "outer" => Pins S start shape w


local notation3 (prettyPrint := false) "leafData" => Cover.AddressCircuit.ProductSlots (Fintype.card (Cube D)) (S.level (offset S start t) 0+1) ⊕ ↥(S.source.catalog 0)

variable (hv : V 0 = ((shape t).subdivide ⌈S.budget/S.radius⌉₊).sites) {n : ℕ} (p : WorkWords.Ports n) (fit : V 0 ≤ 2^w)

theorem widthPre_size : (A.widthPre hv p fit).size ≤ A.pre.size + 1 + fan S*Prep.charge (V 0) (E 0) n w :=
  Prep.batch_size (s := shape t) (V := V 0) (E := E 0) (w := w) (k := fan S) (Old := outer t)
    (B := leafData) ⌈S.budget/S.radius⌉₊ hv p fit A.pre

variable (y : Fin (fan S) → WithWidths (Pins S start shape w t) (shape t).sites w → Bool)

variable (rows : A.epoch.F.SiteRows)
variable (c : Fin (fan S) → Admissible (Good (S := S) (start := start) (bits := bits) (shape := shape) (w := w) budget) t)
variable (old : ∀ i, Site.Programs (c i).val.pack.layout)
variable (port : WorkWords.Ports (rows.nPort 0))


end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary.Compilation

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedWorkBottomPrep
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords.BottomPrep

open Crossing CellAddressCircuit CellAddressViews BottomRepeat BottomReports
open Shortening.PublicEndpoints PackedHistoryCircuit Diagonal.ExternalSew.FieldExport VPVNP.VerifierNetwork
open scoped Classical

variable {V E n w : ℕ} {σ Geo Data : Type} [Fintype σ] [Fintype Geo]
    (geom : Frame σ Geo) (read : Inputs Data V E w w → Geo) (ports : Ports n)
    (fits : V ≤ 2^w) (occupied : Fin V → Bool) (copies fine report : ℕ)

/-- Cost of both incidence passes and word additions, in addition to the shared seed initializer. -/
theorem frame_size : (frame geom read ports fits occupied copies fine report).size ≤
    geom.size + 2*Prep.charge V E n w := by
  have hs := (exists_directory (fields read ports fits) (work read ports fits occupied copies fine report)).choose_spec.1
  have hw := (exists_extent (fields read ports fits) (bottomPad occupied w (copies*(fine+report)))).choose_spec.1
  have hp := bottomPad_size (σ := Geo ⊕ Bool) (w := w) occupied (copies*(fine+report))
  have he := Views.frame_size (fields read ports fits)
  have hc := constants_size Geo
  change (widths read ports fits occupied copies fine report).size ≤ _ at hs
  change (work read ports fits occupied copies fine report).size ≤ _ at hw
  simp only [frame,Frame.subst_size,Frame.withInput_size,Prep.charge]
  omega

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (site : N.Site ↪ Fin V) (edge : N.Edge ↪ Fin E) (dummy : Fin E → N.Site) (port : P ↪ Fin n)
    (boxes : N.Site → List CellSparse.Factor)
local notation3 (prettyPrint := false) "birth" v => bornWith N edge port v copies fine (bottomStride (fine+incoming N v) report) (boxes v)

end Packing.Inherited.WorkWords.BottomPrep

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedWorkPrepCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords.Prep

open Crossing CellAddressCircuit CellAddressViews PackedHistogram

open scoped Classical

/-- The two width fields add a linear number of word operations in the sparse site, cable
and port rectangle. The sorter and row additions cost at most a cubic in the word budget. -/
theorem charge_cubic {V E n w R W : ℕ} (rows : 1+CellAddressCircuit.count V E n V ≤ R)
    (width : w ≤ W) (depth : Nat.clog 2 R ≤ W) :
    charge V E n w ≤ 4000*R*(W+1)^3 := by
  let unit := R*(W+1)^3
  have ar : 1+((E+V)+(V+V))+(((E+E)+n)+V) ≤ R := by
    simpa only [CellAddressCircuit.count,Nat.add_assoc] using rows
  have hr : 0<R := by omega
  have hu : 0<unit := Nat.mul_pos hr (by positivity)
  have logBound (x : ℕ) (hx : x ≤ R) := (Nat.clog_mono_right 2 hx).trans depth
  have label : labelBound V E n w w ≤ 1000*unit := by
    have lrows : V+(E+E+n) ≤ R := by omega
    unfold labelBound
    exact (Nat.mul_le_mul (OAI.Computability.BorderVNP.Packing.RoutingOutputs.padded lrows hr) (OAI.Computability.BorderVNP.Packing.RoutingOutputs.lookup_poly width width (logBound _ lrows))).trans
      (by dsimp [unit]; ring_nf; rfl)
  have cap : CellAddressCircuit.count V E n V ≤ R := by omega
  have sort := Nat.mul_le_mul (OAI.Computability.BorderVNP.Packing.RoutingOutputs.padded cap hr) (OAI.Computability.BorderVNP.Packing.RoutingOutputs.sort_poly width width (logBound _ cap))
  rw [show 2*R*(500*(W+1)^3) = 1000*unit by dsimp [unit]; ring] at sort
  have gate : gateBound V E n V w w w ≤ 2001*unit := by dsimp only [gateBound]; omega
  have per : w*(60*w+16) ≤ 100*(W+1)^3 := by
    calc _ ≤ W*(60*W+16) := by gcongr
         _ ≤ _ := by nlinarith only [Nat.zero_le (W^3),Nat.zero_le (W^2),Nat.zero_le W]
  have tail := Nat.mul_le_mul (show E+E+n+(V+3*V) ≤ R by omega) per
  rw [show R*(100*(W+1)^3) = 100*unit by dsimp [unit]; ring] at tail
  have square : (w+1)^2 ≤ (W+1)^3 :=
    (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by positivity) (by decide : 2≤3))
  have addition := Nat.mul_le_mul (by omega : V ≤ R) (Nat.mul_le_mul_left 300 square)
  rw [show R*(300*(W+1)^3) = 300*unit by dsimp [unit]; ring] at addition
  simp only [charge,View,End,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  rw [Nat.mul_assoc (E+E+n+(V+3*V)) w,show V*3*(100*(w+1)^2) = V*(300*(w+1)^2) by ring,
    Nat.mul_assoc 4000 R,←show unit = R*(W+1)^3 from rfl]
  omega

end Packing.Inherited.WorkWords.Prep

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenLayerCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.LayerRows

open Crossing Shortening Shortening.StaticRows Shortening.SeedIntervals CellAddressCircuit CellAddressViews
open PackedHistogram VPVNP.VerifierNetwork

variable {s old np C d k w R W : ℕ} {σ : Type*} [Fintype σ] (F : Fields s old np C d k w σ)

private theorem prefix_size (col : Fin s → Fin w → σ) :
    (Layer.prefixFrame F col).size ≤ lookupCost s (old+old+np) d w := by
  have h := queries_size (layout (Fin s) (End old np)) (fun i => fixed (σ := σ) (F.sites i))
    (fun i j => .input (col i j)) (fun r j => .input (F.ptr r j))
    1 le_rfl (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  simpa only [Layer.prefixFrame,PackedLookup.lookup,lookupCost,End,Fintype.card_sum,Fintype.card_fin,Nat.mul_one] using h

variable {D m seeds C' d' k' : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
variable (newF : Fields (siteCapacity e s seeds) (edgeCapacity e old seeds) np C' d' k' w σ)
variable (cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w)) (work extent : Fin s → Fin w → σ)
local notation3 (prettyPrint := false) "V" => siteCapacity e s seeds
local notation3 (prettyPrint := false) "E" => edgeCapacity e old seeds
local notation3 (prettyPrint := false) "Q" => Fintype.card (Layer.Row old D np)

/-- Each of the sorting and lookup rectangles is bounded by the actual sewn sparse dimensions.
This includes every clipped interval row and every port even when its word width is zero. -/
theorem volume (ports : np ≤ s) :
    1+CellAddressCircuit.count s old np s+CellAddressCircuit.count V E np V+Q ≤ 12*(V+E+1) := by
  have hs : s ≤ V := Nat.le_add_right _ _
  have he : old ≤ E := by
    rw [edgeCapacity_eq]
    exact (Nat.le_mul_of_pos_left _ (by positivity : 0 < 3*(2*D+1))).trans (Nat.le_add_right _ _)
  have band : 2*(2*D+1)*old ≤ E := by
    rw [edgeCapacity_eq]
    nlinarith only [Nat.zero_le ((2*D+1)*old),Nat.zero_le (Fintype.card (TemplateEdge e)*seeds)]
  have q : Q ≤ E+s := by
    simp only [Layer.Row,Band,Fintype.card_sum,Fintype.card_prod,Fintype.card_option,Fintype.card_bool,Fintype.card_fin]
    nlinarith only [band,ports]
  unfold CellAddressCircuit.count
  omega

/-- Complete gate bound for the physical retained commands, including translation to the
successor's actual keys, linear in the sparse sewn site and edge dimensions. -/
theorem budget_cubic (ports : np ≤ s)
    (widths : d ≤ W ∧ d' ≤ W ∧ w ≤ W ∧ Nat.clog 2 (12*(V+E+1)) ≤ W) :
    budget e F newF cut work extent + lookupCost s Q d d' ≤ cut.size + 20000*(12*(V+E+1))*(W+1)^3 := by
  let R := 12*(V+E+1)
  let unit := R*(W+1)^3
  have hr : 0 < R := by unfold R; positivity
  have hu : 0 < unit := Nat.mul_pos hr (by positivity)
  obtain ⟨hd,hd',hw,hl⟩ := widths
  have vol := volume (old := old) (seeds := seeds) e ports
  change 1+CellAddressCircuit.count s old np s+CellAddressCircuit.count V E np V+Q ≤ R at vol
  have vo := view_cubic F (by omega : 1+CellAddressCircuit.count s old np s ≤ R) ⟨hd,hw,hl⟩
  have vn := view_cubic newF (by omega : 1+CellAddressCircuit.count V E np V ≤ R) ⟨hd',hw,hl⟩
  have big : 1+((old+s)+(s+s))+(((old+old)+np)+s)+CellAddressCircuit.count V E np V+Q ≤ R := by
    simpa only [CellAddressCircuit.count,Nat.add_assoc] using vol
  have bound (a z : ℕ) (cap : s+a+1 ≤ R) (fit : z ≤ W) : lookupCost s a d z ≤ 1000*unit := by
    apply (lookupCost_cubic _ _ _ _ W ((Nat.clog_mono_right 2 (by omega : s+a ≤ R)).trans hl) hd fit).trans
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ cap)).trans_eq (by dsimp [unit]; ring)
  have work' := (prefix_size F work).trans (bound _ _ (by omega) hw)
  have extent' := (prefix_size F extent).trans (bound _ _ (by omega) hw)
  have keys := bound Q d' (by omega) hd'
  have cost (a c : ℕ) (cap : a ≤ c*(W+1)^3) : Q*a ≤ c*unit :=
    (Nat.mul_le_mul (by omega : Q ≤ R) cap).trans_eq (by dsimp [unit]; ring)
  have coord : (1+d+6*w)*(30*d+16) ≤ 500*(W+1)^3 := by
    calc _ ≤ (1+W+6*W)*(30*W+16) := by gcongr
         _ ≤ _ := by nlinarith only [Nat.zero_le (W^3),Nat.zero_le (W^2),Nat.zero_le W]
  have words : 4500*(w+1)^2 ≤ 4500*(W+1)^3 := by
    apply Nat.mul_le_mul_left
    exact (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by positivity) (by decide : 2≤3))
  have hc := cost _ _ coord
  have hw' := cost _ _ words
  unfold budget
  rw [Layer.table_size,Nat.mul_assoc Q (1+d+6*w)]
  change _ ≤ cut.size+20000*R*(W+1)^3
  simp only [Nat.mul_assoc 3200 R] at vo vn
  rw [Nat.mul_assoc 20000 R,←show unit = R*(W+1)^3 from rfl]
  omega

end Packing.Inherited.FrozenTape.LayerRows

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenFreshCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Node

open Crossing Shortening Shortening.StaticRows Shortening.SeedIntervals CellAddressCircuit
open InheritedProfile BankJoint VPVNP.VerifierNetwork PackedDeckScore
open OAI.Computability.BorderVNP.Packing.Inherited.FrozenTape.LayerRows (view_cubic)

open scoped Classical

variable {D m s old np n C C' d d' k k' w W : ℕ} [NeZero D] {K : Type*} [Field K]
  (e : PaidIdentity K D m) (first : Fin D × Bool) (hm : 0 < m)
  {A : Type} [Fintype A] (seed : A ↪ Fin n)
  {σ R B : Type*} [Fintype σ] [Fintype R] [Fintype B] (carried : Frame σ (Pins R B d'))
  (F : Fields s old np C d k w σ) (newF : Fields (siteCapacity e s n) (edgeCapacity e old n) np C' d' k' w σ)
  (cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w)) (counts : Frame σ (A × Option (Fin e.count) × Fin w))
  (work extent : Fin s → Fin w → σ) (occupied : Fin old → σ) (ports : Fin np → Bool)
  (successor : Fin (edgeCapacity e old n) → σ)

local notation3 (prettyPrint := false) "V" => siteCapacity e s n
local notation3 (prettyPrint := false) "E" => edgeCapacity e old n
local notation3 (prettyPrint := false) "hooks" => InheritedHook.Row old D
local notation3 (prettyPrint := false) "targets" => A × (Fin D × Bool)
local notation3 (prettyPrint := false) "ops" => adjustNodes e + BankCircuit.headerNodes D e.count m + PaidBox.nodeBound e + nodes e first

include seed in
/-- Both seed emitters, with every immutable owner bit, physical incidence scan and
terminal query. Their cost is linear in the true sewn row count times a cubic word cost. -/
theorem fresh_cubic (hp : np ≤ s)
    (widths : d' ≤ W ∧ w ≤ W ∧ Nat.clog 2 (12*(V+E+1)) ≤ W) :
    (Fintype.card (Birth.Row e first A)*(1+d') + (counts.size+(Views.frame newF).size+6+
      Fintype.card A*(ops*(100*(w+1)^2)))) +
      (counts.size+queryCost (batchBits targets hooks) d' w+
        cut.size+(Views.frame newF).size+1+Fintype.card hooks*(InheritedHook.nodes e*(100*(w+1)^2))) ≤
    2*counts.size+cut.size+freshCoefficient e first*(V+E+1)*(W+1)^3 := by
  let vol := V+E+1
  let unit := vol*(W+1)^3
  have uv : 0 < vol := Nat.succ_pos _
  have uu : 0 < unit := Nat.mul_pos uv (by positivity)
  have geom := LayerRows.volume (s := s) (old := old) (np := np) (seeds := n) e hp
  have view := view_cubic (R := 12*vol) (W := W) newF (by omega) ⟨widths.1,widths.2.1,widths.2.2⟩
  have nA : Fintype.card A ≤ n := by simpa using Fintype.card_le_of_injective seed seed.injective
  have nt : 1 ≤ Fintype.card (TemplateSite e) := Fintype.card_pos
  have ts : D*2 ≤ Fintype.card (TemplateSite e) := by simp only [TemplateSite,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]; omega
  have seeds : Fintype.card A ≤ vol := nA.trans ((Nat.le_mul_of_pos_right n nt).trans (by dsimp [vol,siteCapacity]; omega))
  have target : Fintype.card targets ≤ V := by
    simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    exact (Nat.mul_le_mul nA ts).trans (Nat.le_add_left _ _)
  have hook : Fintype.card hooks ≤ E := by
    simp only [InheritedHook.Row,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,edgeCapacity_eq]
    nlinarith only [Nat.zero_le (D*old),Nat.zero_le old,Nat.zero_le (Fintype.card (TemplateEdge e)*n)]
  have qsum : Fintype.card targets + Fintype.card hooks ≤ vol := by dsimp [vol]; omega
  let b := batchBits targets hooks
  have hb : b ≤ W := (Nat.clog_mono_right 2 (qsum.trans (by omega : vol ≤ 12*vol))).trans widths.2.2
  have pow : 2^b ≤ 2*vol := OAI.Computability.BorderVNP.Packing.RoutingOutputs.padded qsum uv
  have range : b+d'+w+1 ≤ 3*(W+1) := by omega
  have query : queryCost b d' w ≤ 8100*unit := by
    apply (queryCost_le b d' w).trans
    exact (Nat.mul_le_mul pow (Nat.mul_le_mul_left 150 (Nat.pow_le_pow_left range 3))).trans_eq (by dsimp [unit]; ring)
  have cube : (w+1)^2 ≤ (W+1)^3 :=
    (Nat.pow_le_pow_left (Nat.succ_le_succ widths.2.1) 2).trans (Nat.pow_le_pow_right (by positivity) (by decide : 2≤3))
  have codeword : 1+d' ≤ (W+1)^3 :=
    (show 1+d' ≤ W+1 by omega).trans (by exact Nat.le_self_pow (by decide) _)
  have cap (N c : ℕ) (hN : N ≤ vol) : N*(c*(100*(w+1)^2)) ≤ (100*c)*unit := by
    exact (Nat.mul_le_mul hN (Nat.mul_le_mul_left c (Nat.mul_le_mul_left 100 cube))).trans_eq (by dsimp [unit]; ring)
  have owner : Fintype.card (Birth.Row e first A)*(1+d') ≤ mainRows e first*unit := by
    rw [main_card]
    exact (Nat.mul_le_mul (Nat.mul_le_mul_right _ seeds) codeword).trans_eq (by dsimp [unit]; ring)
  have hookCost := cap _ (InheritedHook.nodes e) (hook.trans (by dsimp [vol]; omega))
  have mainCost := cap _ ops seeds
  have hview : (Views.frame newF).size ≤ 38400*unit := view.trans_eq (by dsimp [unit]; ring)
  have scaled : freshCoefficient e first*vol*(W+1)^3 =
      400000*unit+mainRows e first*unit+(100*ops)*unit+(100*InheritedHook.nodes e)*unit := by
    unfold freshCoefficient
    dsimp only [unit]
    ring
  change _ ≤ 2*counts.size+cut.size+freshCoefficient e first*vol*(W+1)^3
  rw [scaled]
  change queryCost (batchBits targets hooks) d' w ≤ 8100*unit at query
  omega

end Packing.Inherited.FrozenTape.Node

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

-- OAI.Computability.BorderVNP.PackedInheritedWorkNodeRectangle
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover Epoch Packing Shortening PublicCapacity TeamScales
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- At a grouped public input with at most one port slot per site, the successor histogram
and stable width scan occupy a constant multiple of the joined rectangle. -/
theorem widthScanRows_volume {start t j ports V : ℕ}
    (seeds : seedCount S start t j ≤ V*bins S)
    (hp : ports ≤ ((before S start t j).parallel S.fanIn).sites) :
    widthScanRows S start t j ports ≤ widthScanFactor S*((before S start t j).parallel S.fanIn).volume V := by
  let sub := (before S start t j).parallel S.fanIn
  let next := before S start t (j+1)
  have sew : next.volume V ≤ sewFactor e (bins S)*sub.volume V := by
    rw [show next = sub.sew e (seedCount S start t j) from before_next S start t j]
    exact sub.sew_volume e _ _ _ seeds
  have hv : V ≤ sub.volume V := by unfold Shape.volume; omega
  have hs := seeds.trans (Nat.mul_le_mul_right (bins S) hv)
  change ports ≤ sub.sites at hp
  have hp' : ports ≤ sub.volume V := hp.trans (by unfold Shape.volume; omega)
  have one : 1 ≤ sub.volume V := by unfold Shape.volume; omega
  change 1+CellAddressCircuit.count next.sites next.edges ports next.sites+seedCount S start t j ≤ widthScanFactor S * sub.volume V
  rw [CellAddressCircuit.count,widthScanFactor,Nat.add_mul,Nat.add_mul,Nat.mul_assoc,mul_comm (bins S) _]
  change next.sites+next.edges+V+1 ≤ _ at sew
  omega

/-- The full scan, including its seed input, is sortable with 64 processor address logs.
This follows from the actual padded site, cable and guess ranges at this stage. -/
theorem widthScanRows_log {r n start t ports den cut : ℕ} {i : Fin S.rounds}
    (range : Ranges S r n start t i den cut) (hl : 1 ≤ logWidth r n)
    (hp : ports ≤ ((before S start t i).parallel S.fanIn).sites) :
    Nat.clog 2 (widthScanRows S start t i ports) ≤ 64*logWidth r n := by
  let L := logWidth r n
  let w := 60*L
  obtain ⟨_,_,_,site,_,seed,site',edge',_⟩ := range.words
  have port : ports ≤ 2^w := hp.trans site
  have h : widthScanRows S start t i ports ≤ 16*2^w := by
    dsimp only [widthScanRows,CellAddressCircuit.count]
    have h1 : 1 ≤ 2^w := Nat.one_le_pow _ _ (by decide)
    change _ ≤ 2^w at site' edge' seed
    omega
  have hpow : 16*2^w = 2^(4+w) := by rw [pow_add]; rfl
  have word := Nat.clog_le_of_le_pow (h.trans_eq hpow)
  exact word.trans (by dsimp only [w,L]; omega)

/-- Word operations linear in this scan and cubic in its address length fit the
paper's row-cost convention with a coefficient fixed across all lengths and processors. -/
theorem widthScanRows_cubic {r n start t j ports V : ℕ} (A : ℕ) (hl : 1 ≤ logWidth r n)
    (hs : seedCount S start t j ≤ V*bins S) (hp : ports ≤ ((before S start t j).parallel S.fanIn).sites) :
    A*(widthScanRows S start t j ports)*(64*logWidth r n+1)^3 ≤
      rowWork (A*widthScanFactor S*65^3) V (logWidth r n) 3 ((before S start t j).parallel S.fanIn) := by
  let L := logWidth r n
  have hw : 64*L+1 ≤ 65*L := by dsimp only [L]; omega
  calc
    _ ≤ A*(widthScanFactor S*((before S start t j).parallel S.fanIn).volume V)*(65*L)^3 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left A (widthScanRows_volume S hs hp)) (Nat.pow_le_pow_left hw _)
    _ = _ := by dsimp only [rowWork,L]; ring

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedWorkNodeCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening.StaticRows CellAddressCircuit VPVNP.VerifierNetwork

open scoped Classical

variable {D m k V V' E n np w : ℕ} [NeZero D] {K : Type} [Field K] (e : PaidIdentity K D m)
variable {A B σ : Type} [Fintype A] [Fintype σ] (seed : A ↪ Fin n)
variable (a : NodeFields (A := A) (k := k) (V := V) (E := E) (n := n) (np := np) (w := w) e B σ)
local notation "N" => siteCapacity e (k*V) n

/-- A sparse incidence scan plus one fixed arithmetic template per physical seed. -/
theorem node_cubic {R W : ℕ} (rows : 1+count N E np N ≤ R) (seeds : Fintype.card A ≤ R)
    (width : w ≤ W) (depth : Nat.clog 2 R ≤ W) :
    (node e seed a).size ≤ (4100+100*(2*e.count+1+birthNodes e))*R*(W+1)^3 := by
  let term := 2*e.count+1+birthNodes e
  let unit := R*(W+1)^3
  have hr : 0<R := by omega
  have pos : 0<unit := Nat.mul_pos hr (by positivity)
  have sq : (w+1)^2 ≤ (W+1)^3 :=
    (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by positivity) (by decide : 2≤3))
  have birth : Fintype.card A*term*(100*(w+1)^2) ≤ 100*term*unit :=
    (Nat.mul_le_mul (Nat.mul_le_mul_right term seeds) (Nat.mul_le_mul_left 100 sq)).trans_eq
      (by dsimp only [unit]; ring)
  have shape := Views.frame_size (OAI.Computability.BorderVNP.Packing.Inherited.WorkWords.physical e a)
  have hs := node_size e seed a
  have cost := Prep.charge_cubic rows width depth
  unfold Prep.charge at cost
  change _ ≤ 4000*R*(W+1)^3 at cost
  change (node e seed a).size ≤ 7+Fintype.card A*term*(100*(w+1)^2)+_+_ at hs
  change (node e seed a).size ≤ (4100+100*term)*R*(W+1)^3
  rw [show (4100+100*term)*R*(W+1)^3 = 4100*unit+100*term*unit by dsimp only [unit]; ring]
  rw [show 4000*R*(W+1)^3 = 4000*unit by dsimp only [unit]; ring] at cost
  omega

variable {Old : Type} [Fintype Old] [Fintype B] (p : Ports np) (rect : V' = siteCapacity e (k*V) n) (fit : V' ≤ 2^w)
variable (geom : Frame ((Fin k × Old) ⊕ (A × Fin e.count × Fin w)) (SavedPins B V' E w ⊕ Unit))

/-- Cost of the common geometry and width frame on the scheduled successor rectangle. -/
theorem jointAt_cubic {R W : ℕ} (rows : 1+count V' E (k*np) V' ≤ R) (seeds : Fintype.card A ≤ R)
    (width : w ≤ W) (depth : Nat.clog 2 R ≤ W) :
    (jointAt (k := k) (V := V) (E := E) (w := w) (Old := Old) (B := B) e seed p rect fit geom).size ≤ geom.size + (4100+100*(2*e.count+1+birthNodes e))*R*(W+1)^3 := by
  subst V'
  rw [jointAt,jointNode_size]
  exact Nat.add_le_add_left (node_cubic e seed _ rows seeds width depth) _

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenPrepFreshCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.PrepBatch

open Crossing Shortening Shortening.PublicCapacity Shortening.PublicEndpoints PackedHistoryCircuit WorkWords
open CellAddressCircuit Subdivision VPVNP.VerifierNetwork ParseBatchSort
open OAI.Computability.BorderVNP.Packing.Inherited.FrozenTape.LayerRows (view_cubic prefix_size)

variable {k w np extra : ℕ} {s : Shape} (T : Format)
    {Old A B : Type} [Fintype Old] [Fintype B]
    (prior : Inputs A s.sites s.edges w w → Old) (ports : WorkWords.Ports np)
    (fit : (s.subdivide extra).sites ≤ 2^w)

private theorem dimensions (s m np extra : ℕ) :
    let R := 8*(extra+1)*(s+m+np+1)
    1+CellAddressCircuit.count s m np s ≤ R ∧
      1+CellAddressCircuit.count (s+extra*m) ((extra+1)*m) np (s+extra*m) ≤ R ∧
      s+(m+m+np)+1 ≤ R ∧ Fintype.card (Gates.Row m np extra) ≤ R := by
  simp only [Gates.Row,Gates.Old,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,CellAddressCircuit.count]
  constructor
  · nlinarith only [Nat.zero_le (extra*s),Nat.zero_le (extra*m),Nat.zero_le (extra*np),Nat.zero_le extra]
  constructor
  · nlinarith only [Nat.zero_le (extra*s),Nat.zero_le (extra*m),Nat.zero_le (extra*np),Nat.zero_le extra]
  constructor <;> nlinarith only [Nat.zero_le (extra*s),Nat.zero_le (extra*m),Nat.zero_le (extra*np),Nat.zero_le extra]

set_option maxHeartbeats 1500000 in
/-- The two site-address scans, both prefix lookups and every newly frozen
record cost a cubic word factor per allocated site, cable or port. The old
owner-key queries retain their separate charge. -/
theorem leafCharge_cubic (i : Fin k) (W : ℕ) (hw : w ≤ W)
    (hlog : Nat.clog 2 (8*(extra+1)*(s.sites+s.edges+np+1)) ≤ W) :
    leafCharge (B := B) T prior ports fit i ≤
      lookupCost s.sites (Fintype.card T.Rows) w w + 15000*(8*(extra+1)*(s.sites+s.edges+np+1))*(W+1)^3 := by
  let R := 8*(extra+1)*(s.sites+s.edges+np+1)
  let unit := R*(W+1)^3
  let old := oldFields (B := B) T prior ports fit i
  let new := newFields (B := B) (Old := Old) T ports fit i
  let col := siteWord (s := s) (w := w) (B := B) (Old := Old) (extra := extra) T i
  let present := hopPresent (B := B) (Old := Old) (s := s) (extra := extra) (w := w) T i
  obtain ⟨rows₀,rows₁,prefixRows,rows⟩ := dimensions s.sites s.edges np extra
  have oldSize : (Views.frame old).size ≤ 3200*unit := (view_cubic old rows₀ ⟨hw,hw,hlog⟩).trans_eq (by ring)
  have newSize : (Views.frame new).size ≤ 3200*unit := (view_cubic new rows₁ ⟨hw,hw,hlog⟩).trans_eq (by ring)
  have prefixes (b : Bool) : (Layer.prefixFrame old (col b)).size ≤ 1000*unit := by
    have log := (Nat.clog_mono_right 2 ((Nat.le_succ _).trans prefixRows)).trans hlog
    exact (prefix_size old (col b)).trans ((lookupCost_cubic s.sites (s.edges+s.edges+np) w w W log hw hw).trans
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 1000 prefixRows)).trans_eq (by ring)))
  let Q := Fintype.card (Gates.Row s.edges np extra)
  have command : Q*(1+w+6*w)*(30*(w+w)+18) ≤ 500*unit := by
    rw [Nat.mul_assoc]
    have factor : (1+w+6*w)*(30*(w+w)+18) ≤ 500*(W+1)^3 := by
      calc _ ≤ (1+W+6*W)*(30*(W+W)+18) := by gcongr
           _ ≤ _ := by nlinarith only [Nat.zero_le (W^3),Nat.zero_le (W^2),Nat.zero_le W]
    exact (Nat.mul_le_mul rows factor).trans_eq (by ring)
  have emission : Q*(4500*(w+1)^2) ≤ 4500*unit := by
    have factor : (w+1)^2 ≤ (W+1)^3 :=
      (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by positivity) (by decide : 2 ≤ 3))
    exact (Nat.mul_le_mul rows (Nat.mul_le_mul_left 4500 factor)).trans_eq (by ring)
  have scan := Gates.inputs_size old new (col false) (col true) present
  change (Gates.inputs old new (col false) (col true) present).size ≤
    (Views.frame old).size + ((Views.frame new).size +
      ((Layer.prefixFrame old (col false)).size + (Layer.prefixFrame old (col true)).size)) +
    Q*(1+w+6*w)*(30*(w+w)+18) at scan
  have p₀ := prefixes false
  have p₁ := prefixes true
  have pos : 0 < unit := by dsimp [unit,R]; positivity
  unfold leafCharge
  apply Nat.add_le_add_left
  change (Gates.inputs old new (col false) (col true) present).size + 1 + Q*(4500*(w+1)^2) ≤ 15000*R*(W+1)^3
  rw [Nat.mul_assoc 15000 R]
  change _ ≤ 15000*unit
  have sum := Nat.add_le_add (Nat.add_le_add oldSize (Nat.add_le_add newSize (Nat.add_le_add p₀ p₁))) command
  refine (Nat.add_le_add (Nat.add_le_add_right (scan.trans sum) 1) emission).trans ?_
  omega

end Packing.Inherited.FrozenTape.PrepBatch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenNamedCarry
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open VPVNP.VerifierNetwork
open scoped Classical

variable {σ R B : Type*} [Fintype σ] [Fintype R] [Fintype B] {k s d w : ℕ}
    (oldRoom : s ≤ 2^d) (newRoom : k*s ≤ 2^w) (childPin : Fin k × Pins R B d → σ)

/-- Each child pays only its owner-key lookup. Reindexing the pins introduces
no additional gates, even when the common input also carries geometry. -/
theorem carryFrame_size :
    (carryFrame oldRoom newRoom childPin).size ≤ 1+k*lookupCost s (Fintype.card R) d w := by
  simpa only [carryFrame,parallelFramePins,Frame.select_size,Frame.subst_size,
    Frame.initial_size,Nat.zero_add] using
    (exists_carry (Row := R) (Payload := B) (Fin.castLEEmb oldRoom) (Fin.castLEEmb newRoom)).choose_spec.1

end Packing.Inherited.FrozenTape

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun

open Cover Crossing Shortening Shortening.Adaptive Shortening.PublicParallel Shortening.StaticRows
open Epoch Epoch.Round Shortening.CombiningStep Packing Packing.Inherited Inherited.FrozenTape
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2200000

variable {D m b k last high w d : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {h H ν : ℝ} {path : SourcePath b e h H ν} {V E cap : ℕ → ℕ}
    {Extra : ℕ → Type*} {keep : ∀ j,path.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
    {nodes : ∀ i : Fin b,path.Node last high V E w k i} (r : path.NamedRun last high V E w cap keep hk nodes)
    (i : Fin b) (c : Fin k → NamedState.Admissible (path.NamedGood last high V E w cap keep) i.val)
    (q : (r.program.stage i c).Index e)
    {σ R B : Type*} [Fintype σ] [Fintype R] [Fintype B] (S : Schema R B)
    (oldRoom : V i.val ≤ 2^d)
    (physicalFit : siteCapacity e (k*V i.val) (Fintype.card (Shortening.PublicDenseReceipt.Seed
      (path.pattern i).bins (path.asPath.depth last high (i.val+1)))) ≤ 2^w)
    (childPin : Fin k × Pins R B d → σ) (x : σ → Bool)
    (old : ∀ j,Site.Programs (c j).val.placed.pack.layout)





end PackedHistoryCircuit.Normalized.SourcePath.NamedRun

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenNativePort
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover BorderVNP.Epoch TeamContraction Packing Shortening Shortening.PublicCapacity
open Diagonal Diagonal.ExternalSew TeamScales Filter
open scoped Classical BorderVNP.Epoch.Cube

variable {D : ℕ}

variable {m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- The initial cable directory and its logarithmic words fit at the actual
selected cover, uniformly in the number of teams. -/
theorem eventually_native_bottom_range {a x : ℕ} (scales : EpochScales S a x) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r →
      let start := CoverScale.initialDepth (Cube D) r n
      let L := logWidth r n
      1≤L ∧ (boundaryShape S start 0).edges ≤ 2^(60*L) := by
  filter_upwards [eventually_boundaries S scales,eventually_ge_atTop 1] with n rows hn
  intro r hr start L
  have log : 1≤L := by
    rw [show L=Nat.clog 2 (2*n*r) from public_logWidth n r]
    exact (Nat.clog_mono_right 2 (by nlinarith only [Nat.mul_le_mul hn hr] : 2≤2*n*r)).trans' (by decide)
  have pow : 2*n*r ≤ 2^L := by
    rw [show L=Nat.clog 2 (2*n*r) from public_logWidth n r]
    exact Nat.le_pow_clog (by decide) _
  have fit : r*n ≤ 2^(60*L) := (show r*n ≤ 2*n*r by nlinarith).trans
    (pow.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  exact ⟨log,(show (boundaryShape S start 0).edges ≤ (boundaryShape S start 0).volume (CoverScale.sites (Cube D) start)
    by dsimp only [Shape.volume]; omega).trans (((rows r hr).1 0 (Nat.zero_le _)).trans fit)⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenOldFields
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.OldFields

open Crossing Shortening DirectoryCircuit ParseBatchSort CellAddressCircuit VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

open scoped Classical

variable {D m rows sites np b w : ℕ} {σ : Type*} [Fintype σ]
    (pop : PublicPopulation.Pins (Fin rows) σ b w) (col : Columns σ rows D w)

/-- Each old cable-width bit uses one conjunction and two wire references. -/
theorem frame_size : (frame pop col).size ≤ (rows*w+2)*3 := by
  have h := Frame.step_size_le (Frame.initial (id : σ → σ)) (expr pop col) 3 (fun z => by
    rcases z with ⟨_,_⟩ | b
    · exact le_rfl
    · exact (by decide : 1 ≤ 3))
  simpa only [frame,Frame.withInput_size,Frame.initial_size,zero_add,Fintype.card_sum,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_bool] using h

variable (fit : sites ≤ 2^w) (host width : Fin np → ℕ)

variable [NeZero D] {K P A : Type} [Field K] [Fintype P] [Fintype A] {bits : P → ℕ} {n : ℕ}
    (e : PaidIdentity K D m) (p : Pack D P bits K) (bin : p.layout.Edge → Option A)
    (positive : p.layout.Edge → Bool) (code : A ↪ Fin (2^b)) (seed : A ≃ Fin n)
    (site : p.layout.Site ↪ Fin sites) (slot : p.layout.Edge ↪ Fin rows) (port : P ↪ Fin np)
    (dummy : Fin (StaticRows.edgeCapacity e rows n) → StaticRows.SiteShape e (densePack p slot) A)

end Packing.Inherited.FrozenTape.OldFields

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenSharedNode
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Shared

open Crossing Shortening Shortening.PublicDenseReceipt Shortening.SeedIntervals Shortening.StaticRows
open DirectoryCircuit CellAddressCircuit PackedHistoryCircuit VPVNP.VerifierNetwork
open scoped Classical

variable {D rows w : ℕ} {Input MeasuredInput A Widths : Type}
    [Fintype Input] [Fintype MeasuredInput] [Fintype Widths] (O : Operands MeasuredInput A D rows w)
    (fromGeo : MeasuredInput → Input) (next : Frame Input (Widths ⊕ Unit))

theorem source_size : (source O fromGeo next).size ≤ O.frame.size+next.size+(rows*w+2)*3 := by
  simp only [source,front,Frame.subst_size,Frame.initial_size,zero_add,Frame.withInput_size,parallelFrame_size]
  exact Nat.add_le_add_left (OldFields.frame_size _ _) _

variable {Tape : Type} [Fintype Tape] (emit : Frame (Context Input O.Pin Widths rows w) Tape)

theorem install_size : (install O fromGeo next emit).size ≤
    O.frame.size+next.size+(rows*w+2)*3+emit.size := by
  simp only [install,Frame.subst_size,Frame.select_size,Frame.withInput_size]
  exact Nat.add_le_add_right (source_size O fromGeo next) _

end Packing.Inherited.FrozenTape.Shared

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenSelectedPre
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

open Crossing Cover Cover.AddressCircuit Epoch Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Shortening.PublicEndpoints Packing Inherited WorkWords FrozenTape EnrichedOuter
open VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e} {start T w : ℕ}
    {deep : S.floor+1+S.drop*T ≤ start} {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ}
    (C : Compiled bits deep budget cap w) (base : FrozenTape.Format) (t : ℕ) (ht : t<T)
local notation3 (prettyPrint := false) "shape₀" => boundaryShape S start t
local notation3 (prettyPrint := false) "Fmt" => ProgramSchemas.epoch S start w base t
local notation3 (prettyPrint := false) "new" => before S start t 0
local notation3 (prettyPrint := false) "leafB" => ProductSlots (Fintype.card (Cube D)) (S.level (offset S start t) 0+1) ⊕ ↥(S.source.catalog 0)
local notation3 (prettyPrint := false) "old" => Boundary.Pins S start (boundaryShape S start) w t

local notation3 (prettyPrint := false) "widths" => (C.atLevel t ht).widthPre
variable (ports : WorkWords.Ports (portSlots S start t 0)) (fit : (before S start t 0).sites ≤ 2^w)

/-- Explicit cost of the batch, charged to the original geometric subdivision once.
Each leaf contributes its width directory and its actual old-tape lookup and fresh record rows. -/
theorem tapePre_size : (tapePre C base t ht ports fit).size ≤ (C.atLevel t ht).pre.size +
    4 + fan S * Prep.charge (new).sites (new).edges (portSlots S start t 0) w +
    ∑ i : Fin (fan S), PrepBatch.leafCharge (B := leafB) (s := shape₀) (extra := interiors S) Fmt
      (priorEndpoints (S := S) (start := start) (w := w) t) ports fit i := by
  have batch := PrepBatch.batch_size (s := shape₀) (extra := interiors S) (B := leafB) Fmt
    (priorEndpoints (S := S) (start := start) (w := w) t) ports fit ((widths) rfl ports fit)
  have pre := (C.atLevel t ht).widthPre_size (hv := rfl) ports fit
  let charge := fan S * Prep.charge (new).sites (new).edges (portSlots S start t 0) w
  let leaves := ∑ i : Fin (fan S), PrepBatch.leafCharge (B := leafB) (s := shape₀) (extra := interiors S) Fmt
    (priorEndpoints (S := S) (start := start) (w := w) t) ports fit i
  have prep : ((widths) rfl ports fit).size ≤ (C.atLevel t ht).pre.size+1+charge := pre
  have combined : (tapePre C base t ht ports fit).size ≤ ((widths) rfl ports fit).size+3+leaves := batch
  change _ ≤ (C.atLevel t ht).pre.size+4+charge+leaves
  exact combined.trans ((Nat.add_le_add_right (Nat.add_le_add_right prep 3) leaves).trans (by omega))

variable (x : Fin (fan S) × ProgramSchemas.outerPins S start w base t → Bool)

end PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedWorkSelectedScanCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity Packing Packing.Inherited
open Packing.Inherited.WorkWords EnrichedOuter TeamScales
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m np : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
variable {start : ℕ}

/-- Each copy of each grouped original port has a slot in the site's actual old
rectangle. The same inequality holds on all intermediate source levels. -/
theorem widthPorts_le (base : np ≤ CoverScale.sites (Cube D) start) (t j : ℕ) :
    Parallel.nestedCapacity S.fanIn (portCapacity S np t) j ≤ (before S start t j).sites := by
  rw [path_count]
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ base)).trans ((FrozenTape.ports_fit S start).2 t j)

/-- A bounded site, cable and grouped port rectangle pays for the work and extent scans. -/
theorem widthCharge_cubic {s n w L : ℕ} (edge : ℕ) (ports : n ≤ s) (sites : s ≤ 2^w)
    (edges : edge ≤ 2^w) (word : w = 60*L) (hL : 1 ≤ L) :
    Prep.charge s edge n w ≤ 32000*(s+edge+1)*66^3*L^3 := by
  let R := 8*(s+edge+1)
  have rs : 1+CellAddressCircuit.count s edge n s ≤ R := by dsimp [CellAddressCircuit.count,R]; omega
  have log : Nat.clog 2 R ≤ w+5 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add]
    have pos : 0<2^w := by positivity
    dsimp only [R]
    norm_num
    omega
  have size := Prep.charge_cubic rs (show w ≤ w+5 by omega) log
  have bits : w+5+1 ≤ 66*L := by omega
  apply size.trans ((Nat.mul_le_mul_left (4000*R) (Nat.pow_le_pow_left bits 3)).trans_eq ?_)
  dsimp only [R]
  ring

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedWorkSeedCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords.BottomPrep

open Shortening.PublicEndpoints Shortening.PublicCapacity PackedHistoryCircuit
open PackedHistoryCircuit.Normalized.SelectedSchedule VPVNP.VerifierNetwork

variable {V E n w : ℕ} {σ Geo Data : Type} [Fintype σ] [Fintype Geo]
    (geom : Frame σ Geo) (read : Inputs Data V E w w → Geo) (ports : Ports n)
    (fits : V ≤ 2^w) (occupied : Fin V → Bool) (copies fine report : ℕ)

/-- Count every gate of the repeated bottom box initializer, including its physical
geometry and both incidence scans, with the one leaf flag charged to the same rectangle. -/
theorem frame_rowWork (tiles L : ℕ) (small : geom.size ≤ 2) (groups : n ≤ V) (cables : E ≤ 2^w)
    (word : w = 60*L) (hL : 1 ≤ L) :
    (frame geom read ports fits occupied copies fine report).size+1 ≤
      rowWork (3+64000*66^3) tiles L 3 ⟨V,E⟩ := by
  have counted := frame_size geom read ports fits occupied copies fine report
  have scan := widthCharge_cubic E groups fits cables word hL
  let s : Shape := ⟨V,E⟩
  have used : V+E+1 ≤ s.volume tiles := by dsimp only [s,Shape.volume]; omega
  have size := Nat.mul_le_mul_right (L^3) (Nat.mul_le_mul_right (66^3) (Nat.mul_le_mul_left 32000 used))
  have base : 1 ≤ s.volume tiles*L^3 := Nat.mul_pos ((by omega : 1 ≤ V+E+1).trans used) (Nat.pow_pos hL)
  calc
    _ ≤ 3+2*(32000*s.volume tiles*66^3*L^3) := by
      have cost := scan.trans size
      omega
    _ ≤ 3*(s.volume tiles*L^3)+2*(32000*s.volume tiles*66^3*L^3) :=
      Nat.add_le_add_right (by omega) _
    _ = _ := by unfold rowWork; dsimp only [s]; ring

end Packing.Inherited.WorkWords.BottomPrep

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenNodeCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Node

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows CellAddressCircuit VPVNP.VerifierNetwork

variable {D m s old np n C C' d d' k k' w W : ℕ} [NeZero D] {K : Type*} [Field K]
variable (e : PaidIdentity K D m) (first : Fin D × Bool) (hm : 0 < m)
variable {A : Type} [Fintype A] (seed : A ↪ Fin n)
variable {σ R B : Type*} [Fintype σ] [Fintype R] [Fintype B] (carried : Frame σ (Pins R B d'))
variable (oldF : Fields s old np C d k w σ)
variable (newF : Fields (siteCapacity e s n) (edgeCapacity e old n) np C' d' k' w σ)
variable (cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w))
variable (counts : Frame σ (A × Option (Fin e.count) × Fin w))
variable (work extent : Fin s → Fin w → σ) (occupied : Fin old → σ) (ports : Fin np → Bool)
variable (successor : Fin (edgeCapacity e old n) → σ)

local notation3 (prettyPrint := false) "V" => siteCapacity e s n
local notation3 (prettyPrint := false) "E" => edgeCapacity e old n

/-- The actual node writer charges the carried block once, two instances of each shared clip
and count circuit, and a cubic word factor for every sparse sewn site and cable slot. -/
theorem frame_cubic (portSlots : np ≤ s)
    (widths : d ≤ W ∧ d' ≤ W ∧ w ≤ W ∧ Nat.clog 2 (12*(V+E+1)) ≤ W) :
    (frame e first hm seed carried oldF newF cut counts work extent occupied ports successor).size ≤
      carried.size+2*cut.size+2*counts.size+nodeCoefficient e first*(V+E+1)*(W+1)^3 := by
  have inherited := LayerRows.budget_cubic oldF e newF cut work extent portSlots widths
  have born := fresh_cubic e first seed newF cut counts portSlots widths.2
  exact (frame_size e first hm seed carried oldF newF cut counts work extent occupied ports successor).trans
    ((Nat.add_le_add_left (Nat.add_le_add inherited born) _).trans_eq (by unfold nodeCoefficient; ring))

end Packing.Inherited.FrozenTape.Node

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenNodeSchedule
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open Crossing Cover Epoch Shortening Shortening.PublicCapacity Shortening.StaticRows
open Shortening.PublicDenseReceipt PackedHistoryCircuit PackedHistoryCircuit.Normalized.SelectedSchedule
open Diagonal TeamScales Filter CellAddressCircuit VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : Normalized.SiteSchedule e)

/-- All immutable record writers satisfy the same rectangle estimate. The
constant and degree precede every input length, processor count and chosen
stage. Earlier row slots include both subdivision and all inner rounds. -/
theorem eventually_frozen_node_work {a x : ℕ} (hm : 0 < m) (s : EpochScales S a x) (C₀ : ℕ) :
    ∃ C p : ℕ, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r →
      let start := CoverScale.initialDepth (Cube D) r n
      ∀ base : ℕ, base ≤ C₀*physicalRows (bottom (D := D) start) →
      ∀ t < epochs s.τ n, ∀ i : Fin S.rounds, NodeWork S hm start t i base (logWidth r n) C p := by
  let G := passCoefficient e hm
  let p := passDegree e hm
  obtain ⟨H,carry⟩ := eventually_carry_cost S s C₀
  let z := writerWidth S
  let bank := Node.nodeCoefficient e (0,false)
  let factor := sewFactor e (bins S)
  let C := H+2*((bins S+2)*G*z^p)+bank*factor*(z+1)^3
  let exp := max 4 p
  refine ⟨C,exp,?_⟩
  filter_upwards [carry,eventually_ranges S s (fun _ => 0) (fun _ => 0),eventually_ge_atTop 1] with n bound ranges hn
  intro r hr start base hb t ht i
  let shape := before S start t i
  let old := shape.parallel S.fanIn
  let V := CoverScale.sites (Cube D) start
  let nSeeds := seedCount S start t i
  let lev := stageLevel S start t (i.val+1)
  let np := portSlots S start t (i.val+1)
  let L := logWidth r n
  let w := 60*L
  intro I A σ _ _ _ O key selectPin guess pass R B _ _ cardR oldRoom joinRoom childPin seed cells cells' cw cw' oldF newF work extent occupied ports successor
  have rdy := (ranges r hr).2 t ht i
  obtain ⟨hZ,word,sort,terms,after⟩ := writer_ranges S rdy hn hr
  have seedCard : Fintype.card A = nSeeds := (Fintype.card_congr seed).trans (Fintype.card_fin _)
  have source : pass.cut.size+pass.counts.size ≤ (old.edges+nSeeds+1)*G*(z*L)^p := by
    rw [←seedCard]
    exact selectedPass_size e O selectPin guess hm hZ (by rw [key,seedCard]; exact sort) terms
  have carryCost := (carryFrame_size oldRoom joinRoom childPin).trans (bound r hr base hb t ht i _ cardR)
  have portsFit : np ≤ old.sites := by
    change S.fanIn^(i.val+1)*_ ≤ S.fanIn*shape.sites
    rw [pow_succ',Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ ((ports_fit S start).2 t i)
  let next := old.sew e nSeeds
  have after' : Nat.clog 2 (12*(next.sites+next.edges+1)) ≤ z*L := by
    rw [before_next] at after
    exact after
  have raw := Node.frame_cubic e (0,false) hm seed.toEmbedding (carryFrame oldRoom joinRoom childPin)
    oldF newF pass.cut pass.counts work extent occupied ports successor portsFit ⟨word,word,word,after'⟩
  have hL : 1≤L := by
    rw [show L=Nat.clog 2 (2*n*r) from public_logWidth n r]
    exact (by decide : 1≤Nat.clog 2 2).trans (Nat.clog_mono_right 2 (by nlinarith [Nat.mul_le_mul hn hr]))
  have seedSize := (ranges r hr).1 t i
  change nSeeds ≤ V*bins S at seedSize
  have rows : old.edges+nSeeds+1 ≤ (bins S+2)*old.volume V := by
    unfold Shape.volume
    nlinarith only [seedSize,Nat.zero_le ((bins S)*(old.sites+old.edges+1))]
  have sewn : next.sites+next.edges+1 ≤ factor*old.volume V :=
    (show next.sites+next.edges+1 ≤ next.volume V by unfold Shape.volume; omega).trans (Shape.sew_volume e old _ _ _ seedSize)
  have wl : z*L+1 ≤ (z+1)*L := by nlinarith only [hL]
  have scale (j : ℕ) (hj : j ≤ exp) := Nat.pow_le_pow_right hL hj
  have cuts := source.trans (Nat.mul_le_mul_right ((z*L)^p) (Nat.mul_le_mul_right G rows))
  have twice : 2*pass.cut.size+2*pass.counts.size ≤ 2*((bins S+2)*old.volume V*G*(z*L)^p) := by omega
  apply raw.trans
  change _ ≤ C*old.volume V*L^exp
  calc
    _ ≤ H*old.volume V*L^4 + 2*((bins S+2)*old.volume V*G*(z*L)^p) + bank*(factor*old.volume V)*((z+1)*L)^3 := by
      rw [Nat.add_assoc (carryFrame oldRoom joinRoom childPin).size]
      exact Nat.add_le_add (Nat.add_le_add carryCost twice) (Nat.mul_le_mul (Nat.mul_le_mul_left bank sewn) (Nat.pow_le_pow_left wl _))
    _ = H*old.volume V*L^4 + 2*((bins S+2)*G*z^p)*old.volume V*L^p + bank*factor*(z+1)^3*old.volume V*L^3 := by rw [mul_pow]; ring
    _ ≤ H*old.volume V*L^exp + 2*((bins S+2)*G*z^p)*old.volume V*L^exp + bank*factor*(z+1)^3*old.volume V*L^exp := by
      exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (scale 4 (le_max_left ..))) (Nat.mul_le_mul_left _ (scale p (le_max_right ..)))) (Nat.mul_le_mul_left _ (scale 3 (by dsimp only [exp]; omega)))
    _ = _ := by dsimp only [C]; ring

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

/-- Subdivision row cardinality is exactly the number charged by the public owner-lookup tree. -/
theorem sub_slots (t : ℕ) : subIncrement S start w .slots t = subdividedSlots S start t := rfl

/-- The true finite seed type has the very same row cardinality as the indexed directory
used in the proved outer resource recurrence. -/
theorem round_slots {T t : ℕ} (deep : S.floor+1+S.drop*T ≤ start) (ht : t<T) (i : Fin S.rounds) :
    roundIncrement S start w .slots t i.val = freshSlots S start t i.val := by
  rw [roundIncrement,dite_eq_left i.isLt]
  let A := Seeds S.source S.last (S.high (EnrichedOuter.offset S start t)) i
  let old := ((before S start t i.val).parallel S.fanIn).edges
  let n := portSlots S start t (i.val+1)
  change Fintype.card (RoundRows e (0,false) A old n) =
    Fintype.card (RoundRows e (0,false) (Fin (seedCount S start t i.val)) old n)
  have a : Fintype.card A = seedCount S start t i.val := stage_seeds S start deep ht i
  simp only [RoundRows,Fintype.card_sum,main_card,a,Fintype.card_fin]

private theorem combine_congr (k base : ℕ) (f g : ℕ → ℕ) (j : ℕ) (he : ∀ i<j, f i = g i) :
    combineSlots k f base j = combineSlots k g base j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [combineSlots,combineSlots,ih (fun i h => he i (Nat.lt_succ_of_lt h)),he j (Nat.lt_succ_self j)]

/-- The actual finite row type at a completed epoch has the exact slot count used by
the parallel carry gate bound. -/
theorem epoch_slots (base : Format) {T : ℕ} (deep : S.floor+1+S.drop*T ≤ start) {t : ℕ} (ht : t ≤ T) :
    Fintype.card (epoch S start w base t).Rows =
      epochSlots S.fanIn S.rounds (subdividedSlots S start) (freshSlots S start) (Fintype.card base.Rows) t := by
  change Measure.slots.count (epoch S start w base t) = _
  induction t with
  | zero => rfl
  | succ t ih =>
    have lt : t < T := ht
    rw [epoch_next,stage_from_epoch_count S start w .slots base t S.rounds le_rfl,ih lt.le,sub_slots,epochSlots]
    apply combine_congr
    intro i hi
    exact round_slots S start w deep lt ⟨i,hi⟩

/-- At every attained subround the actual finite row type is precisely the prior
immutable roster charged in the selected schedule's resource estimate. -/
theorem stage_slots (base : Format) {T t : ℕ} (deep : S.floor+1+S.drop*T ≤ start)
    (ht : t < T) (j : ℕ) (hj : j ≤ S.rounds) :
    Fintype.card (stage S start w base t j).Rows = priorSlots S start (Fintype.card base.Rows) t j := by
  change Measure.slots.count (stage S start w base t j) = _
  rw [stage_from_epoch_count S start w .slots base t j hj,sub_slots]
  change combineSlots S.fanIn _ (Fintype.card (epoch S start w base t).Rows+_) j = _
  rw [epoch_slots S start w base deep ht.le]
  apply combine_congr
  intro i hi
  exact round_slots S start w deep ht ⟨i,hi.trans_le hj⟩

end Packing.Inherited.FrozenTape.ProgramSchemas

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenTreeWork
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open Crossing Cover Epoch Shortening Shortening.PublicCapacity Shortening.StaticRows
open Shortening.PublicDenseReceipt PackedHistoryCircuit PackedHistoryCircuit.Normalized.SelectedSchedule
open Diagonal TeamScales Filter CellAddressCircuit VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : Normalized.SiteSchedule e)

omit [NeZero D] in
/-- The old presence mask, two literals, and the immutable writer fit one public
rectangle bound. Geometry and its width extension are charged separately by
the sizes of the two source frames appearing in this very circuit. -/
theorem Shared.install_rowWork {M V L C p : ℕ} (shape : Shape) (rows : M ≤ shape.edges) (hL : 1≤L)
    {Input MeasuredInput A Widths Tape : Type} [Fintype Input] [Fintype MeasuredInput] [Fintype Widths] [Fintype Tape]
    (O : Operands MeasuredInput A D M (60*L)) (fromGeo : MeasuredInput → Input) (next : Frame Input (Widths ⊕ Unit))
    (emit : Frame (Shared.Context Input O.Pin Widths M (60*L)) Tape) (bound : emit.size ≤ rowWork C V L p shape) :
    (Shared.install O fromGeo next emit).size ≤ O.frame.size+next.size+rowWork (C+186) V L (max 1 p) shape := by
  let v := shape.volume V
  have v₁ : 1 ≤ v := by unfold v Shape.volume; omega
  have e' : M ≤ v := rows.trans (by unfold v Shape.volume; omega)
  have unit : 1 ≤ v*L := Nat.mul_pos v₁ hL
  have mask : (M*(60*L)+2)*3 ≤ 186*v*L := by nlinarith only [unit,Nat.mul_le_mul_right L e']
  have h₁ : L ≤ L^(max 1 p) := by simpa only [pow_one] using Nat.pow_le_pow_right hL (le_max_left 1 p)
  have hp := Nat.pow_le_pow_right hL (le_max_right 1 p)
  have both : (M*(60*L)+2)*3 + emit.size ≤ rowWork (C+186) V L (max 1 p) shape :=
    (Nat.add_le_add mask bound).trans ((Nat.add_le_add (Nat.mul_le_mul_left (186*v) h₁)
      (Nat.mul_le_mul_left (C*v) hp)).trans_eq (by unfold rowWork; dsimp only [v]; ring))
  have total := Shared.install_size O fromGeo next emit
  omega

/-- Price the selected writer on any prior format that fits the scheduled
row slots, with the actual seed and port types carried through their
cardinality equalities. -/
theorem NodeWork.on_rows {hm : 0 < m} {start baseRows t L C p : ℕ} {i : Fin S.rounds}
    (prior : Format) (rows : Fintype.card prior.Rows ≤ priorSlots S start baseRows t i)
    (bound : NodeWork S hm start t i baseRows L C p) :
    let old := (before S start t i).parallel S.fanIn
    let w := 60*L
    let lev := stageLevel S start t (i.val+1)
    ∀ {I A σ : Type} [Fintype I] [Fintype A] [Fintype σ] (O : Operands I A D old.edges w),
      O.keyBits = operandBits D (S.source.pattern i).bins.Bin lev →
      ∀ (selectPin : O.Pin → σ) (guess : A → Fin e.count → Fin w → σ),
      let pass := selectedPass e O selectPin guess hm
      ∀ {s np : ℕ}, s = seedCount S start t i → np = portSlots S start t (i.val+1) →
        ∀ (seed : A ≃ Fin s) (oldRoom : (before S start t i).sites ≤ 2^w) (newRoom : old.sites ≤ 2^w)
        (childPin : Fin S.fanIn × Pins prior.Rows prior.Payload w → σ)
        {cells cells' cw cw' : ℕ} (oldF : Fields old.sites old.edges np cells w cw w σ)
        (newF : Fields (siteCapacity e old.sites s) (edgeCapacity e old.edges s) np cells' w cw' w σ)
        (work extent : Fin old.sites → Fin w → σ) (occupied : Fin old.edges → σ) (ports : Fin np → Bool)
        (successor : Fin (edgeCapacity e old.edges s) → σ),
          (Node.frame e (0,false) hm seed.toEmbedding (carryFrame oldRoom newRoom childPin)
            oldF newF pass.cut pass.counts work extent occupied ports successor).size ≤
            rowWork C (CoverScale.sites (Cube D) start) L p old := by
  intro old w lev I A σ _ _ _ O key selectPin guess pass s np seedSize numPorts
  subst s; subst np
  intro seed oldRoom newRoom childPin cells cells' cw cw' oldF newF work extent occupied ports successor
  exact bound I A σ O key selectPin guess prior.Rows prior.Payload
    rows
    oldRoom newRoom childPin seed oldF newF work extent occupied ports successor

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenPrepCarryBudget
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.ProgramSchemas

open Crossing Cover BorderVNP.Epoch Shortening Shortening.PublicCapacity Diagonal Filter TeamScales
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : Normalized.SiteSchedule e)

/-- Reserving additional physical sites only increases the cost of this concrete padded sort. -/
theorem lookupCost_mono_slots {a b : ℕ} (h : a≤b) (queries d w : ℕ) :
    lookupCost a queries d w ≤ lookupCost b queries d w := by
  let x := Nat.clog 2 (a+queries)
  let y := Nat.clog 2 (b+queries)
  have hxy : x≤y := Nat.clog_mono_right 2 (Nat.add_le_add_right h queries)
  unfold lookupCost
  change 2^x * _ ≤ 2^y * _
  gcongr <;> norm_num

/-- For the actual old format at any outer level, all owner queries in the
input subdivision fit a fixed quartic logarithm per reserved source row.
The entire outer fan is included, even when the intermediate format has
accumulated many retired record slots. -/
theorem eventually_subdivision_carry {a x : ℕ} (scale : EpochScales S a x) (C₀ : ℕ) :
    ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r →
      let start := CoverScale.initialDepth (Cube D) r n
      let V := CoverScale.sites (Cube D) start
      let w := 60*logWidth r n
      ∀ base : Format, Fintype.card base.Rows ≤ C₀*physicalRows (bottom (D:=D) start) →
      S.floor+1+S.drop*(epochs scale.τ n) ≤ start →
      ∀ t < epochs scale.τ n,
        let shape := boundaryShape S start t
        let fmt := epoch S start w base t
        EnrichedOuter.fan S * lookupCost shape.sites (Fintype.card fmt.Rows) w w ≤ rowWork C V (logWidth r n) 4 shape := by
  obtain ⟨C,hC⟩ := eventually_carry_cost S scale C₀
  let F := S.fanIn * (2*interiors S+1)
  refine ⟨EnrichedOuter.fan S*C*F,?_⟩
  filter_upwards [hC] with n bound
  intro r hr start V w base small deep t ht shape fmt
  let first : Fin S.rounds := ⟨0,S.rounds_pos⟩
  let sub := shape.subdivide (interiors S)
  let request := Fintype.card fmt.Rows
  have req : request ≤ priorSlots S start (Fintype.card base.Rows) t first.val := by
    change Fintype.card (epoch S start w base t).Rows ≤
      epochSlots S.fanIn S.rounds (subdividedSlots S start) (freshSlots S start) (Fintype.card base.Rows) t+subdividedSlots S start t
    rw [epoch_slots S start w base deep ht.le]
    exact Nat.le_add_right _ _
  have join := bound r hr (Fintype.card base.Rows) small t ht first request req
  change 1+S.fanIn*lookupCost sub.sites request w w ≤ rowWork C V (logWidth r n) 4 (sub.parallel S.fanIn) at join
  have monotone := lookupCost_mono_slots (Nat.le_add_right shape.sites (interiors S * shape.edges)) request w w
  have one : lookupCost shape.sites request w w ≤ rowWork C V (logWidth r n) 4 (sub.parallel S.fanIn) :=
    monotone.trans ((Nat.le_mul_of_pos_left _ S.positiveFanIn).trans ((Nat.le_add_left _ 1).trans join))
  have subvol : (sub.parallel S.fanIn).volume V ≤ F*shape.volume V :=
    ((sub.parallel_volume S.positiveFanIn V).trans (Nat.mul_le_mul_left _ (shape.subdivide_volume _ _))).trans_eq
      (Nat.mul_assoc _ _ _).symm
  calc
    _ ≤ EnrichedOuter.fan S*(C*((sub.parallel S.fanIn).volume V)*(logWidth r n)^4) :=
      Nat.mul_le_mul_left _ one
    _ ≤ EnrichedOuter.fan S*(C*(F*shape.volume V)*(logWidth r n)^4) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ subvol))
    _ = _ := by unfold rowWork; ring

end Packing.Inherited.FrozenTape.ProgramSchemas

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenSelectedReturn
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.ProgramSchemas

open VPVNP.VerifierNetwork

variable {k : ℕ} {X Y Z OldTape RootTape : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [Fintype OldTape] [Fintype RootTape] (post : Frame ((Fin k × X) ⊕ Y) Z)

/-- The complete tape is forwarded by wiring from the already computed root state. -/
theorem forwardRoot_size : (forwardRoot (OldTape:=OldTape) (RootTape:=RootTape) post).size = post.size := by
  simp [forwardRoot]

variable (x : Fin k × (X ⊕ OldTape) → Bool) (y : Y ⊕ RootTape → Bool)

end Packing.Inherited.FrozenTape.ProgramSchemas

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

open Crossing Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity Packing Inherited FrozenTape
open ProgramSchemas EnrichedOuter VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e} {start T w : ℕ}
    {deep : S.floor+1+S.drop*T ≤ start} {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ}
    (C : Compiled bits deep budget cap w) (base : FrozenTape.Format) (t : ℕ) (ht : t<T)




/-- The cost of the complete terminal return is just the existing minimizing geometry pass. -/
theorem tapePost_size : (tapePost C base t ht).size = (C.atLevel t ht).post.size :=
  (forwardRoot_size _).trans (C.atLevel t ht).widthPost_size

variable (pre : Frame (Fin (fan S) × ProgramSchemas.outerPins S start w base t)
      (Fin (fan S) × ProgramSchemas.stagePins S start w base t 0))
    (nodes : Steps S.fanIn S.rounds (ProgramSchemas.stagePins S start w base t) (Count S start t (fun _ => w)))

variable (x : Fin (fan S) × ProgramSchemas.outerPins S start w base t → Bool)
    (guess : Slot S.fanIn (Count S start t (fun _ => w)) S.rounds → Bool)

end PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenHistoryBudget
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

open Crossing Cover BorderVNP.Epoch Packing Shortening PublicCapacity Diagonal TeamScales Filter
open Inherited FrozenTape ProgramSchemas EnrichedOuter VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {n r start T : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {deep : S.floor+1+S.drop*T ≤ start}
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ}




private theorem work_mono {c c' u u' V L : ℕ} (shape : Shape)
    (hc : c≤c') (hu : u≤u') (hL : 1≤L) : rowWork c V L u shape ≤ rowWork c' V L u' shape :=
  Nat.mul_le_mul (Nat.mul_le_mul_right _ hc) (Nat.pow_le_pow_right hL hu)

private theorem add_work {k c f u v U V L : ℕ} (shape : Shape) (hu : u≤U) (hv : v≤U) (hL : 1≤L) :
    k*rowWork c V L u shape+rowWork f V L v shape ≤ rowWork (k*c+f) V L U shape := by
  have a := work_mono (V:=V) (L:=L) shape (le_refl c) hu hL
  have b := work_mono (V:=V) (L:=L) shape (le_refl f) hv hL
  exact (Nat.add_le_add (Nat.mul_le_mul_left k a) b).trans_eq (by unfold rowWork; ring)

variable (S) (A a B b J j multiplier fresh extra Q : ℕ)

set_option maxHeartbeats 1500000 in
/-- The complete augmented computation has the same guessed count pins as the
physical source. Each stage reads the public frozen chronology from its actual
predecessors. The seam forwards the root tape without another computation. -/
theorem eventually_tape_budget {p x : ℕ} (scales : EpochScales S p x) :
    ∃ ω : ℝ, 0<ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r → (r:ℝ)≤2^((n:ℝ)^ω) →
      let T := epochs scales.τ n
      let start := CoverScale.initialDepth (Cube D) r n
      let w := 60*logWidth r n
      ∀ (P : Type) [Fintype P] (bits : P → ℕ) (deep : S.floor+1+S.drop*T ≤ start)
        (budget : ℕ → ℕ) (cap : ℕ → ℕ → ℕ) (R : Compiled bits deep budget cap w),
        Machine.LocalSizes (r:=r) (n:=n) A a B b J j R.machine → ∀ (base : Format) {σ : Type} [Fintype σ]
        (f : Frame σ (outerPins S start w base 0))
        (pre : ∀ t, t<T → Frame (Fin (fan S) × outerPins S start w base t) (Fin (fan S) × stagePins S start w base t 0))
        (nodes : ∀ t, t<T → Steps S.fanIn S.rounds (stagePins S start w base t) (Count S start t (fun _ => w))),
        TapeCosts (r:=r) (n:=n) multiplier fresh extra R base f pre nodes →
        ((Q*(compile (fun t ht => R.tapeStep base t ht (pre t ht) (nodes t ht)) T le_rfl (repeatLeaf (fan S) f T)).size+
          Fintype.card (Slot (fan S) (Machine.Guess S start (fun _ _ => w)) T) : ℕ) : ℝ) < r*(n:ℝ)^(92/100:ℝ) := by
  obtain ⟨H,h,bounds⟩ := boundary_costs (Cube D) 60 (Fintype.card (Cube D)) (interiors S) A a B b (fan S)
  let c := H+J+(multiplier*H+fresh)+(multiplier*J+fresh)
  let exp := max extra (max h j)
  obtain ⟨ω,hω,fold⟩ := eventually_schedule_history S scales c exp Q
  refine ⟨ω,hω,?_⟩
  filter_upwards [fold,eventually_boundaries S scales,eventually_ge_atTop 1] with n sum available hn
  intro r hr room T start w P fp bits deep budget cap R original base σ _ f pre nodes measured
  let L := logWidth r n
  let V := CoverScale.sites (Cube D) start
  have hL : 1≤L := by
    change 1≤logWidth r n
    rw [public_logWidth]
    exact (Nat.clog_mono_right 2 (by nlinarith only [Nat.mul_le_mul hn hr] : 2≤2*n*r)).trans' (by decide)
  have hx : extra≤exp := le_max_left ..
  have hh : h≤exp := (le_max_left h j).trans (le_max_right ..)
  have hj : j≤exp := (le_max_right h j).trans (le_max_right ..)
  apply sum r hr room σ (outerPins S start w base) (stagePins S start w base) (fun t => Count S start t (fun _ => w))
    f nodes pre (fun t ht => R.tapePost base t ht)
  constructor
  · exact measured.leaf.trans (work_mono _ (by dsimp [c]; omega) hx hL)
  · intro t ht
    let shape := boundaryShape S start t
    have high : S.high (offset S start t) ≤ start+1 := by rw [(levels S deep ht).2.2]; dsimp [EnrichedOuter.depth]; omega
    have preRaw := (bounds (r:=r) (n:=n) (z:=start+1) shape hr hn ((available r hr).1 t ht.le) high le_rfl).1
    have preSize := (original.subdivision t ht).trans preRaw
    have total := (measured.subdivision t ht).trans (Nat.add_le_add_right (Nat.mul_le_mul_left multiplier preSize) _)
    exact total.trans ((add_work shape hh hx hL).trans (work_mono shape (by dsimp [c]; omega) le_rfl hL))
  · intro t ht
    let shape := boundaryShape S start (t+1)
    have low : offset S start t ≤ start+1 := by dsimp [offset,EnrichedOuter.depth]; omega
    have postRaw := (bounds (r:=r) (n:=n) (z:=start+1) shape hr hn ((available r hr).1 (t+1) ht) low le_rfl).2
    rw [R.tapePost_size]
    exact (original.terminal t ht).trans (postRaw.trans (work_mono shape (by dsimp [c]; omega) hh hL))
  · intro t ht i hi
    let shape := (before S start t i).parallel S.fanIn
    have old : ((R.machine t ht).step i hi).size ≤ rowWork J V L j shape :=
      (Nat.le_add_right _ _).trans (original.round t ht i hi)
    have sum' := (measured.round t ht i hi).trans (Nat.add_le_add_right (Nat.mul_le_mul_left multiplier old) _)
    exact ⟨sum'.trans ((add_work shape hj hx hL).trans (work_mono shape (by dsimp [c]; omega) le_rfl hL)),
      (original.counts t ht i hi).trans (work_mono shape (by dsimp [c]; omega) hj hL)⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedWorkGeometryCosts
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Adaptive Packing PublicCapacity
open Diagonal TeamScales Filter EnrichedOuter VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
variable {P : Type} [Fintype P] {bits : P → ℕ} {r n start T : ℕ}
    {deep : S.floor+1+S.drop*T ≤ start} {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ}
variable (R : Compiled bits deep budget cap (60*logWidth r n))

/-- Increase the common cost coefficient or degree, preserving a per-row upper bound. -/
theorem rowWork_mono {A B p q V L : ℕ} (s : Shape) (hl : 1 ≤ L) (coef : A ≤ B) (exp : p ≤ q) :
    rowWork A V L p s ≤ rowWork B V L q s :=
  Nat.mul_le_mul (Nat.mul_le_mul_right _ coef) (Nat.pow_le_pow_right hl exp)

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedWorkMeasuredSeed
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.PublicCapacity
open Packing Packing.Inherited.WorkWords SelectedSchedule Diagonal TeamScales Filter
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
    {n r d T copies headerFactor Q : ℕ} (plan : SeedPlan S n r d T copies headerFactor Q)
    {σ : Type} [Fintype σ]

/-- Every two-gate geometric initializer of the actual grouped seed pays for its two full
width passes and leaf guard within the bottom rectangle. -/
theorem seedWidthFrame_rowWork
    (base : Frame σ (Pins S (d+1) (boundary S (d+1)) (60*logWidth r n) 0)) (small : base.size ≤ 2)
    (edgeFit : (boundary S (d+1) 0).edges ≤ 2^(60*logWidth r n)) (hL : 1 ≤ logWidth r n) :
    (seedWidthFrame S plan base).size+1 ≤ rowWork (3+64000*66^3) (CoverScale.sites (Cube D) (d+1))
      (logWidth r n) 3 (bottom (D:=D) (d+1)) := by
  unfold seedWidthFrame
  apply BottomPrep.frame_rowWork _ _ _ _ _ _ _ _ _ _ small _ edgeFit rfl hL
  rw [gridShape_zero]
  exact le_rfl

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenSeedInitial
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.DeckGrid Packing.Inherited Packing.Inherited.FrozenTape Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace
open TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar SelectedSchedule TeamScales
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2600000
set_option maxRecDepth 7500

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
    {n r d T copies headerFactor Q : ℕ} (plan : SeedPlan S n r d T copies headerFactor Q)
    {teams time pins link inner : ℕ} {Edge : Type} (G : Wiring teams r time pins link inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d
local notation "w" => 60*logWidth r n
local notation "B" => SelectedSchedule.boundary S (d+1)


local notation3 (prettyPrint := false) "channels" => (groupedGridRows G axes d order position copies).edge
local notation3 (prettyPrint := false) "groups" => (Equiv.refl (Fin tiles)).toEmbedding
local notation3 (prettyPrint := false) "rs₀" => FrozenTape.Seed.rows n r order position channels groups copies
local notation3 (prettyPrint := false) "key₀" => order.symm.toEmbedding.trans (Fin.castLEEmb plan.fits)

variable {σ : Type} [Fintype σ] (base : Frame σ (Pins S (d+1) (SelectedSchedule.boundary S (d+1)) (60*logWidth r n) 0))



/-- Publishing the original sparse box references and ties adds at most two
constant gates to the real measured grouped-grid frame. -/
theorem seedTapeFrame_size :
    (seedTapeFrame S plan G order position base).size ≤ (seedWidthFrame S plan base).size+2 := by
  exact (parallelFrame_size (seedWidthFrame S plan base) (Bottom.frame rs₀ 0 w key₀)).le.trans
    (Nat.add_le_add_left (Bottom.frame_size (σ:=σ) rs₀ 0 w key₀) _)

/-- The gate coefficient and exponent at the base precede the verifier witness
and even its public input assignment. -/
theorem seedTapeFrame_rowWork (small : base.size ≤ 2) (edgeFit : (B 0).edges ≤ 2^w) (hL : 1 ≤ logWidth r n) :
    (seedTapeFrame S plan G order position base).size+1 ≤ rowWork (5+64000*66^3)
      (CoverScale.sites (Cube D) (d+1)) (logWidth r n) 3 (bottom (D:=D) (d+1)) := by
  have widths := seedWidthFrame_rowWork S plan base small edgeFit hL
  have two := seedTapeFrame_size S plan G order position base
  let vol := (bottom (D:=D) (d+1)).volume (CoverScale.sites (Cube D) (d+1))
  have vpos : 0 < vol := by unfold vol Shape.volume; omega
  have unit : 1 ≤ vol*(logWidth r n)^3 := Nat.mul_pos vpos (Nat.pow_pos hL)
  unfold rowWork at widths ⊢
  change _ ≤ (5+64000*66^3)*vol*(logWidth r n)^3
  have calcEq : (5+64000*66^3)*vol*(logWidth r n)^3 =
      (3+64000*66^3)*vol*(logWidth r n)^3 + 2*(vol*(logWidth r n)^3) := by ring
  rw [calcEq]
  change _ ≤ (3+64000*66^3)*vol*(logWidth r n)^3 at widths
  omega

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenSeedFormatSize
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Crossing Cover BorderVNP.Epoch Packing Packing.DeckGrid Packing.Inherited
open Packing.Inherited.FrozenTape Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace
open TeamContraction ParseBatch ParseBatchVerifier Prewire TeamScales
open scoped Classical BorderVNP.Epoch.Cube

variable {D n r d teams time pins link inner : ℕ} {Edge : Type}
    (G : Wiring teams r time pins link inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (copies : ℕ)

local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d

local notation "P₀" => physicalRows (SelectedSchedule.bottom (D := D) (d+1))
local notation3 (prettyPrint := false) "fmt" => seedFormat G order position copies
local notation3 (prettyPrint := false) "channels" => (groupedGridRows G axes d order position copies).edge
local notation3 (prettyPrint := false) "groups" => (Equiv.refl (Fin tiles)).toEmbedding
local notation3 (prettyPrint := false) "rs₀" => Seed.rows n r order position channels groups copies

private theorem bottom_count :
    tiles*(2+2*Fintype.card (Direction axes)) = 2*P₀ := by
  simp only [physicalRows, SelectedSchedule.bottom, Shortening.PublicCapacity.gridShape,
    GridHosts.tileCount, CoverScale.sites, Fintype.card_fun, Fintype.card_fin]
  ring

/-- Two physical rectangles hold every reserved public row of the actual birth format. -/
theorem seedFormat_rows : Fintype.card (fmt).Rows ≤ 2*P₀ := by
  have h : Fintype.card (fmt).Rows = Fintype.card (Bottom.Row rs₀ 0) := Fintype.card_congr (Equiv.refl _)
  rw [h]
  simpa only [Nat.add_zero, bottom_count] using
    Seed.row_slots n r order position channels groups copies 0

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenNamedSteps
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Shortening.StaticRows
open Packing Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords InheritedBank NamedKernel Physical
open VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u
variable {D m b k np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
variable {e : PaidIdentity K D m} {h H ν : ℝ} {src : SourcePath b e h H ν} {last high : ℕ}
variable {V E : ℕ → ℕ} {w : ℕ} {cap : ℕ → ℕ} {Extra : ℕ → Type u}
variable {keep : ∀ j, src.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
variable {nodes : ∀ i : Fin b, src.Node last high V E w k i}
variable (r : src.NamedRun last high V E w cap keep hk nodes) (base : Format)
variable (header : WorkWords.Ports np) (leaf : P ↪ Fin np)
variable (rect : ∀ i : Fin b, V (i.val+1) = siteCapacity e (k*V i.val) (Fintype.card
    (ProgramSchemas.Seeds src last high i)))
variable (edgeRect : ∀ i : Fin b, E (i.val+1) = edgeCapacity e (k*E i.val) (Fintype.card
    (ProgramSchemas.Seeds src last high i)))
variable (fits : ∀ i : Fin b, V (i.val+1) ≤ 2^w) (hm : 0 < m)
local notation3 (prettyPrint := false) "fmt" j => ProgramSchemas.inner src last high k E np w base j
local notation3 (prettyPrint := false) "geo" j => src.StatePins last high V E w j
local notation3 (prettyPrint := false) "pins" j => Format.Output (fmt j) (geo j) (V j) w w


local notation3 (prettyPrint := false) "native" i => node r i (fmt (Fin.val i)) header leaf rect edgeRect fits hm

/-- Neither change of names adds a gate to the actual full node. -/
theorem steps_size (i : Fin b) :
    (steps r base header leaf rect edgeRect fits hm i.val i.isLt).size = (native i).size :=
  scheduled_size ..

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenNativeFrames
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Inherited WorkWords FrozenTape ProgramSchemas EnrichedOuter SourcePath.NamedRun
open VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : SiteSchedule e} {start T w : ℕ} {deep : S.floor+1+S.drop*T ≤ start}
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} (R : Compiled bits deep budget cap w)
    (base : Format) (header : WorkWords.Ports (CoverScale.sites (Cube D) start))
    (leaf : P ↪ Fin (CoverScale.sites (Cube D) start)) (wr : WidthRanges S start T w) (hm : 0 < m)
    (t : ℕ) (ht : t<T)
local notation3 (prettyPrint := false) "beginFmt" => installed S start w t (epoch S start w base t)
local notation3 (prettyPrint := false) "high" => S.high (offset S start t)
local notation3 (prettyPrint := false) "formatAt(" p "," j ")" => inner S.source S.last high S.fanIn (fun i => (before S start t i).edges) p w beginFmt j
local notation3 (prettyPrint := false) "stateAt(" p "," j ")" => (formatAt(p,j)).Output
  (S.source.StatePins S.last high (fun i => (before S start t i).sites) (fun i => (before S start t i).edges) w j)
    (before S start t j).sites w w
local notation3 (prettyPrint := false) "src" => (R.atLevel t ht).program
local notation3 (prettyPrint := false) "native" => NativeTape.steps src beginFmt (header.outer S start t) (privatePorts S leaf t)
  (width_rectangle S deep ht) (tapeEdgeRectangle S deep ht) (wr.successor t ht) hm

/-- The exact named kernel used at a physical stage of the actual augmented machine. -/
theorem stageSteps_size (i : Fin S.rounds) :
    (R.stageSteps base header leaf wr hm t ht i.val i.isLt).size =
      (NativeTape.node src i (stage S start w base t i.val) (header.outer S start t) (privatePorts S leaf t)
        (width_rectangle S deep ht) (tapeEdgeRectangle S deep ht) (wr.successor t ht) hm).size := by
  apply (resizeSteps_size (input_port_count (S:=S) (start:=start) t)
    (fun p j => stateAt(p,j)) (Count S start t (fun _ => w)) native i).trans
  apply (NativeTape.steps_size src beginFmt (header.outer S start t) (privatePorts S leaf t)
    (width_rectangle S deep ht) (tapeEdgeRectangle S deep ht) (wr.successor t ht) hm i).trans
  apply congrArg (fun f : Format => (NativeTape.node src i f (header.outer S start t) (privatePorts S leaf t)
      (width_rectangle S deep ht) (tapeEdgeRectangle S deep ht) (wr.successor t ht) hm).size)
  exact congrArg (fun p => formatAt(p,i.val)) (input_port_count (S:=S) (start:=start) t)

end PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenNamedEmitReadback
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

open VPVNP.VerifierNetwork

variable {I Old New : Type} {fi : Fintype I} {fo : Fintype Old} [fn : Fintype New]
    (f : @Frame I Old fi fo) (wire : New → Old)

/-- Selecting the chronological format's output wires preserves the gate count. -/
@[simp] theorem keepPins_size : @Frame.size I New fi fn (keepPins f wire) = @Frame.size I Old fi fo f :=
  @Frame.select_size I Old New fi fo fn f wire

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedWorkNamedCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Shortening.StaticRows Shortening.PublicParallel
open Shortening.PublicEndpoints Packing Packing.Inherited Packing.Inherited.WorkWords InheritedBank NamedKernel Physical
open VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

universe u
variable {D m b k np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
variable {e : PaidIdentity K D m} {h H ν : ℝ} {src : SourcePath b e h H ν} {last high : ℕ}
variable {V E : ℕ → ℕ} {w : ℕ} {cap : ℕ → ℕ} {Extra : ℕ → Type u}
variable {keep : ∀ j, src.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
variable {nodes : ∀ i : Fin b, src.Node last high V E w k i}
variable (r : src.NamedRun last high V E w cap keep hk nodes)

local notation3 (prettyPrint := false) "Seeds" i => Shortening.PublicDenseReceipt.Seed (src.pattern i).bins (src.asPath.depth last high (Fin.val i+1))
local notation3 (prettyPrint := false) "Words" j => WithWidths (src.StatePins last high V E w j) (V j) w

local notation3 (prettyPrint := false) "At" j => NamedState.Admissible (src.NamedGood last high V E w cap keep) j
variable (header : WorkWords.Ports np) (leaf : P ↪ Fin np)
variable (rect : ∀ i : Fin b, V (i.val+1) = siteCapacity e (k*V i.val) (Fintype.card
    (Shortening.PublicDenseReceipt.Seed (src.pattern i).bins (src.asPath.depth last high (i.val+1)))))
variable (fits : ∀ i : Fin b, V (i.val+1) ≤ 2^w)

/-- The actual scheduled geometry is shared. All additional gates are charged
to its live-capacity rectangle, the grouped ports and the seed population. -/
theorem widthSteps_cubic (i : Fin b) {R W : ℕ}
    (rows : 1+CellAddressCircuit.count (V (i.val+1)) (E (i.val+1)) (k*Parallel.nestedCapacity k np i.val) (V (i.val+1)) ≤ R)
    (seeds : Fintype.card (Seeds i) ≤ R) (width : w ≤ W) (depth : Nat.clog 2 R ≤ W) :
    (r.widthSteps header rect fits i.val i.isLt).size ≤ (nodes i).size +
      (4100+100*(2*e.count+1+birthNodes e))*R*(W+1)^3 := by
  have size : (r.widthSteps header rect fits i.val i.isLt).size = (r.widthNode header rect fits i).size :=
    scheduled_size ..
  rw [size]
  exact jointAt_cubic e (r.widthSeed i).toEmbedding (header.nested k V i.val) (rect i) (fits i)
    (nodes i) rows seeds width depth

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedWorkSelectedNodeCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity Packing Packing.Inherited
open Packing.Inherited.WorkWords EnrichedOuter TeamScales
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1200000

variable {D m np : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

variable {S} {P : Type} [Fintype P] {bits : P → ℕ} {n r start T : ℕ} {deep : S.floor+1+S.drop*T ≤ start}
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} (C : Compiled bits deep budget cap (60*logWidth r n))

/-- The additional width gates of the actual selected inner step cost one cubic word
polynomial per row of its input rectangle, including every exterior port and birth guess. -/
theorem Compiled.widthSteps_rowWork (p : WorkWords.Ports np) (base : np ≤ CoverScale.sites (Cube D) start)
    {t : ℕ} (ht : t<T) (wr : WidthRanges S start T (60*logWidth r n)) (i : Fin S.rounds) {den cut : ℕ}
    (range : Ranges S r n start t i den cut) (hL : 1 ≤ logWidth r n)
    (hseeds : seedCount S start t i ≤ CoverScale.sites (Cube D) start*bins S) :
    let A := C.atLevel t ht
    let step := A.program.widthSteps (p.outer S start t) (width_rectangle S deep ht) (wr.successor t ht)
    (step i.val i.isLt).size ≤ (C.nodes t ht i).size + rowWork (widthNodeFactor S) (CoverScale.sites (Cube D) start)
      (logWidth r n) 3 ((before S start t i).parallel S.fanIn) := by
  intro A step
  let N := S.fanIn*Parallel.nestedCapacity S.fanIn (portCapacity S np t) i.val
  let L := logWidth r n
  let R := widthScanRows S start t i N
  let V := CoverScale.sites (Cube D) start
  let next := before S start t (i.val+1)
  let sub := (before S start t i).parallel S.fanIn
  have ports : N ≤ sub.sites := Nat.mul_le_mul_left S.fanIn (widthPorts_le S base t i.val)
  have rows : 1+CellAddressCircuit.count next.sites next.edges N next.sites ≤ R := Nat.le_add_right _ _
  have seeds : S.source.stageSeeds S.last (S.high (offset S start t)) i ≤ R := by
    rw [stageSeeds_offset S deep ht i]
    exact Nat.le_add_left _ _
  have raw := A.program.widthSteps_cubic (p.outer S start t) (width_rectangle S deep ht) (wr.successor t ht) i
    rows seeds (show 60*L ≤ 64*L by omega) (widthScanRows_log S range hL ports)
  exact raw.trans (Nat.add_le_add_left (widthScanRows_cubic S _ hL hseeds ports) _)

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenSelectedNodeCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.StaticRows Shortening.PublicCapacity
open Packing Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords
open EnrichedOuter TeamScales VPVNP.VerifierNetwork SourcePath.NamedRun
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2000000
attribute [local irreducible] Node.frame VPVNP.VerifierNetwork.Frame.size selectedPass carryFrame
set_option maxRecDepth 5000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
variable {start T : ℕ} (deep : S.floor+1+S.drop*T ≤ start) {t : ℕ} (ht : t<T)

variable {S deep ht} {P : Type} [Fintype P] {bits : P → ℕ} {n r : ℕ}
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} (R : Compiled bits deep budget cap (60*logWidth r n))
    (base : Format) (hm : 0 < m)
variable (wr : WidthRanges S start T (60*logWidth r n)) (header : WorkWords.Ports (CoverScale.sites (Cube D) start))
    (leaf : P ↪ Fin (CoverScale.sites (Cube D) start))

/-- The complete chronological kernel adds two copies of the true chosen geometry at
most, together with the width, histogram and immutable-record work per actual row.
The circuit in the conclusion is the one that returns every emitted word and flag. -/
theorem Compiled.tapeNative_rows (ht : t<T) (i : Fin S.rounds) (prior : Format) {C p den cut : ℕ}
    (rowCount : Fintype.card prior.Rows ≤ priorSlots S start (Fintype.card base.Rows) t i)
    (writers : NodeWork S hm start t i (Fintype.card base.Rows) (logWidth r n) C p)
    (range : Ranges S r n start t i den cut) (hL : 1≤logWidth r n)
    (hseeds : seedCount S start t i ≤ (CoverScale.sites (Cube D) start)*bins S) :
    (NativeTape.node (R.atLevel t ht).program i prior (header.outer S start t) (privatePorts S leaf t)
      (width_rectangle S deep ht) (tapeEdgeRectangle S deep ht) (wr.successor t ht) hm).size + (2*S.fanIn+4) ≤
      2*((R.machine t ht).step i.val i.isLt).size +
        rowWork (C+186+widthNodeFactor S+(2*S.fanIn+4)) (CoverScale.sites (Cube D) start) (logWidth r n) (max 3 p)
          ((before S start t i).parallel S.fanIn) := by
  let tiles := CoverScale.sites (Cube D) start
  let ports := header.outer S start t
  let portID := privatePorts S leaf t
  let level := R.atLevel t ht
  let shape := (before S start t i).parallel S.fanIn
  let O := level.program.operands i
  let f := prior
  let siteRect := width_rectangle S deep ht
  let cableRect := tapeEdgeRectangle S deep ht
  let fit := wr.successor t ht
  let L := logWidth r n
  have hkey : O.keyBits = PublicDenseReceipt.operandBits D (S.source.pattern i).bins.Bin
      (stageLevel S start t (i.val+1)) := (level.program.keyBits i).trans
    (congrArg (PublicDenseReceipt.operandBits D (S.source.pattern i).bins.Bin) (level_offset S deep ht (i.val+1)))
  have hports : Parallel.nestedCapacity S.fanIn (portCapacity S tiles t) (i.val+1) = portSlots S start t (i.val+1) :=
    WorkWords.path_count S t (i.val+1)
  have seed := ProgramSchemas.stage_seeds S start deep ht i
  have emit : (NativeTape.emit level.program i f ports portID siteRect cableRect fit hm).size ≤ rowWork C tiles L p shape := by
    let V := fun j => (before S start t j).sites
    let E := fun j => (before S start t j).edges
    let high := S.high (offset S start t)
    let w := 60*L
    let Geo := S.source.StatePins S.last high V E w
    let A := ProgramSchemas.Seeds S.source S.last high i
    let Input := (Fin S.fanIn × f.Output (Geo i.val) (V i.val) w w) ⊕ PublicDenseReceipt.Words A e.count w
    let Widths := WithWidths (Geo (i.val+1)) (V (i.val+1)) w
    let σ := Shared.Context Input O.Pin Widths shape.edges w
    let sel : O.Pin → σ := Shared.selected
    let digits (a : A) (u : Fin e.count) (j : Fin w) : σ := Shared.input (.inr (a,u,j))
    let earlier (z : Fin S.fanIn × Pins f.Rows f.Payload w) : σ := Shared.input (.inl (z.1,.inr z.2))
    have room := NativeTape.rawFit e (siteRect i) (fit i)
    have charge := writers.on_rows S f rowCount (σ:=σ) O hkey sel digits seed hports
      (level.program.directorySeed i) ((Nat.le_mul_of_pos_left _ S.positiveFanIn).trans room) room earlier
      (NativeTape.oldFields level.program i f ports siteRect fit)
      (Views.literalFields (NativeTape.newFields level.program i f ports siteRect cableRect fit) Shared.literal)
      (NativeTape.oldWord level.program i f false) (NativeTape.oldWord level.program i f true)
      (sel ∘ O.col.occupied) (NativeTape.portUsed (k:=S.fanIn) i portID)
      (NativeTape.newOccupied level.program i f cableRect)
    unfold NativeTape.emit
    apply (NativeTape.keepPins_size _ _).le.trans
    exact charge
  have full := Shared.install_rowWork shape (le_refl _) hL O
    (NativeTape.geoPin (path := S.source) (last := S.last) (high := S.high (offset S start t))
      (V := fun j => (before S start t j).sites) (E := fun j => (before S start t j).edges) (k := S.fanIn) (w := (60*logWidth r n)) i f)
    (NativeTape.widthStep level.program i f ports siteRect fit) _ emit
  have widths := R.widthSteps_rowWork header le_rfl ht wr i range hL hseeds
  simp only [SourcePath.NamedRun.widthSteps,NamedKernel.scheduled_size] at widths
  have nativeWidth : (NativeTape.widthStep level.program i f ports siteRect fit).size ≤
      (R.nodes t ht i).size+rowWork (widthNodeFactor S) tiles L 3 shape := by
    simpa only [NativeTape.widthStep,Frame.subst_size,Frame.initial_size,Nat.zero_add] using widths
  have comp := level.program.operand_size i
  let W := shape.volume tiles*L^(max 3 p)
  have positive : 1≤W := Nat.mul_pos (show 1 ≤ shape.volume tiles by unfold Shape.volume; omega) (Nat.one_le_pow _ _ hL)
  have extra : (2*S.fanIn+4) ≤ (2*S.fanIn+4)*W := Nat.le_mul_of_pos_right _ positive
  have a : rowWork (C+186) tiles L (max 1 p) shape ≤ (C+186)*W :=
    (Nat.mul_le_mul_left ((C+186)*shape.volume tiles) (Nat.pow_le_pow_right hL (max_le_max_right p (by decide : 1 ≤ 3)))).trans_eq (Nat.mul_assoc ..)
  have b : rowWork (widthNodeFactor S) tiles L 3 shape ≤ widthNodeFactor S*W :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL (le_max_left 3 p))).trans_eq (Nat.mul_assoc ..)
  rw [R.node_size t ht i]
  change (Shared.install O _ _ _).size + (2*S.fanIn+4) ≤ _
  apply (Nat.add_le_add_right full _).trans
  calc
    _ ≤ (R.nodes t ht i).size + ((R.nodes t ht i).size+(widthNodeFactor S)*W) + (C+186)*W + (2*S.fanIn+4)*W :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add comp (nativeWidth.trans (Nat.add_le_add_left b _))) a) extra
    _ = _ := by unfold rowWork; dsimp only [W]; ring

/-- In the attained stage format the earlier roster has exactly the number of
slots charged by the native writer. -/
theorem Compiled.tapeNative_rowWork (ht : t<T) (i : Fin S.rounds) {C p den cut : ℕ}
    (writers : NodeWork S hm start t i (Fintype.card base.Rows) (logWidth r n) C p)
    (range : Ranges S r n start t i den cut) (hL : 1≤logWidth r n)
    (hseeds : seedCount S start t i ≤ (CoverScale.sites (Cube D) start)*bins S) :
    (NativeTape.node (R.atLevel t ht).program i (ProgramSchemas.stage S start (60*logWidth r n) base t i.val)
      (header.outer S start t) (privatePorts S leaf t) (width_rectangle S deep ht) (tapeEdgeRectangle S deep ht) (wr.successor t ht) hm).size + (2*S.fanIn+4) ≤
      2*((R.machine t ht).step i.val i.isLt).size +
        rowWork (C+186+widthNodeFactor S+(2*S.fanIn+4)) (CoverScale.sites (Cube D) start) (logWidth r n) (max 3 p)
          ((before S start t i).parallel S.fanIn) :=
  R.tapeNative_rows base hm wr header leaf ht i (ProgramSchemas.stage S start (60*logWidth r n) base t i.val)
    (ProgramSchemas.stage_slots S start (60*logWidth r n) base deep ht i i.isLt.le).le writers range hL hseeds

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenPrepBudget
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

open Crossing Cover Cover.AddressCircuit BorderVNP.Epoch Shortening Shortening.PublicCapacity Packing
open Inherited FrozenTape ProgramSchemas WorkWords EnrichedOuter Diagonal TeamScales Filter
open scoped Classical BorderVNP.Epoch.Cube

private theorem log_for_subdivision {n r np V L : ℕ} (s : Shape) (extra : ℕ)
    (ports : np ≤ s.sites) (volume : s.volume V≤r*n) (hL : 1≤L) (hlog : L=logWidth r n) :
    Nat.clog 2 (8*(extra+1)*(s.sites+s.edges+np+1)) ≤ (60+Nat.clog 2 (8*(extra+1))+1)*L := by
  let c := 8*(extra+1)
  have size : s.sites+s.edges+np+1 ≤ 2*n*r := by dsimp only [Shape.volume] at volume; nlinarith only [ports,volume]
  have hU : 2*n*r ≤ 2^L := by rw [hlog,public_logWidth]; exact Nat.le_pow_clog (by decide) _
  have cfit : c ≤ 2^(Nat.clog 2 c) := Nat.le_pow_clog (by decide) _
  have logfit := Nat.le_mul_of_pos_right (Nat.clog 2 c) hL
  apply Nat.clog_le_of_le_pow
  apply (Nat.mul_le_mul cfit (size.trans hU)).trans
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by change _ ≤ (60+Nat.clog 2 c+1)*L; rw [Nat.add_mul,Nat.add_mul]; omega)

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

set_option maxHeartbeats 1400000 in
/-- All true child tapes, endpoint scans and newly installed records fit a fixed
quartic logarithm per old rectangle. The original geometric subdivision is
charged once for the entire batch. -/
theorem eventually_tape_pre {a x : ℕ} (scales : EpochScales S a x) (C₀ : ℕ) :
    ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r →
      let start := CoverScale.initialDepth (Cube D) r n
      let T := epochs scales.τ n
      let V := CoverScale.sites (Cube D) start
      let w := 60*logWidth r n
      ∀ (base : Format), Fintype.card base.Rows ≤ C₀*physicalRows (bottom (D:=D) start) →
      ∀ (deep : S.floor+1+S.drop*T ≤ start) {P : Type} [Fintype P] {bits : P → ℕ}
        {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} (R : Compiled bits deep budget cap w)
        (t : ℕ) (ht : t<T) (ports : WorkWords.Ports (portSlots S start t 0))
        (fit : (before S start t 0).sites ≤ 2^w),
        (R.tapePre base t ht ports fit).size ≤ (R.machine t ht).pre.size+
          rowWork C V (logWidth r n) 4 (boundaryShape S start t) := by
  let ext := interiors S
  let Y := 60+Nat.clog 2 (8*(ext+1))+1
  let J := 15000*(8*(ext+1))*2*(Y+1)^3
  let G := 32000*(2*ext+1)*66^3
  obtain ⟨B,carry⟩ := eventually_subdivision_carry S scales C₀
  refine ⟨4+fan S*G+B+fan S*J,?_⟩
  filter_upwards [carry,eventually_boundaries S scales,eventually_ranges S scales (fun _ => 0) (fun _ => 0),
    eventually_ge_atTop 1] with n old rooms ranges hn
  intro r hr start T V w base small deep P fp bits budget cap R t ht ports fit
  let L := logWidth r n
  let s := boundaryShape S start t
  let next := before S start t 0
  let np := portSlots S start t 0
  let fmt := epoch S start w base t
  let leafB := ProductSlots (Fintype.card (Cube D)) (S.level (offset S start t) 0+1) ⊕ ↥(S.source.catalog 0)
  let fee := fun i : Fin (fan S) => PrepBatch.leafCharge (B:=leafB) (s:=s) (extra:=ext) fmt
    (priorEndpoints (S:=S) (start:=start) (w:=w) t) ports fit i
  let paid := s.volume V*L^4
  have hL : 1≤L := by
    change 1 ≤ logWidth r n
    rw [public_logWidth]
    exact (Nat.clog_mono_right 2 (by nlinarith only [Nat.mul_le_mul hn hr] : 2≤2*n*r)).trans' (by decide)
  have hnp : np ≤ s.sites := by
    simpa only [np,portSlots,pow_zero,one_mul] using (ports_fit S start).1 t
  have hnp' := (ports_fit S start).2 t 0
  have first := (ranges r hr).2 t ht (⟨0,S.rounds_pos⟩ : Fin S.rounds)
  have he : next.edges ≤ 2^w := (Nat.le_mul_of_pos_left _ S.positiveFanIn).trans first.words.2.2.2.2.1
  have width := widthCharge_cubic next.edges hnp' fit he rfl hL
  have hrows : next.sites+next.edges+1 ≤ (2*ext+1)*s.volume V := by
    apply le_trans (b:=next.volume V)
    · dsimp only [Shape.volume]; omega
    · exact s.subdivide_volume ext V
  have pow : L^3 ≤ L^4 := Nat.pow_le_pow_right hL (by decide : 3≤4)
  have wg : Prep.charge next.sites next.edges np w ≤ G*paid := by
    apply width.trans
    calc
      _ ≤ 32000*((2*ext+1)*s.volume V)*66^3*L^4 :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hrows)) pow
      _ = _ := by dsimp only [G,paid]; ring
  let W := Y*L
  have wW : w≤W := by change 60*L ≤ Y*L; exact Nat.mul_le_mul_right _ (by dsimp [Y]; omega)
  have logW := log_for_subdivision (L:=L) s ext hnp ((rooms r hr).1 t ht.le) hL rfl
  have scan (i : Fin (fan S)) := PrepBatch.leafCharge_cubic (s:=s) (extra:=ext) (B:=leafB) fmt
    (priorEndpoints (S:=S) (start:=start) (w:=w) t) ports fit i W wW logW
  have localRows : s.sites+s.edges+np+1 ≤ 2*s.volume V := by dsimp only [Shape.volume]; omega
  have plus : W+1 ≤ (Y+1)*L := by change Y*L+1 ≤ (Y+1)*L; rw [Nat.add_mul Y 1 L,one_mul]; exact Nat.add_le_add_left hL _
  have fresh : 15000*(8*(ext+1)*(s.sites+s.edges+np+1))*(W+1)^3 ≤ J*paid := by
    calc
      _ ≤ 15000*(8*(ext+1)*(2*s.volume V))*((Y+1)*L)^3 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ localRows)) (Nat.pow_le_pow_left plus _)
      _ ≤ J*paid := by
        rw [mul_pow]
        apply le_trans (b:=J*s.volume V*L^3)
        · exact (by dsimp only [J]; ring : _ = _).le
        · simpa only [paid,Nat.mul_assoc] using Nat.mul_le_mul_left (J*s.volume V) pow
  let lookup := lookupCost s.sites (Fintype.card fmt.Rows) w w
  have each (i : Fin (fan S)) : fee i ≤ lookup+J*paid := (scan i).trans (Nat.add_le_add_left fresh _)
  have summed : (∑ i, fee i) ≤ fan S*(lookup+J*paid) := by
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] using
      Finset.sum_le_sum (s:=Finset.univ) (fun i _ => each i)
  have hlookup : fan S*lookup ≤ B*paid := by
    simpa only [paid,rowWork,Nat.mul_assoc] using old r hr base small deep t ht
  have p0 : 1≤paid := Nat.mul_pos (by dsimp [Shape.volume]; omega) (Nat.pow_pos hL)
  have measured := R.tapePre_size base t ht ports fit
  change (R.tapePre base t ht ports fit).size ≤ (R.machine t ht).pre.size+4+
    fan S*Prep.charge next.sites next.edges np w + ∑ i, fee i at measured
  apply measured.trans
  have cost := Nat.add_le_add (Nat.mul_le_mul_left (fan S) wg) summed
  rw [Nat.mul_add] at cost
  have four := Nat.le_mul_of_pos_right 4 p0
  change _ ≤ (R.machine t ht).pre.size+(4+fan S*G+B+fan S*J)*s.volume V*L^4
  rw [Nat.mul_assoc _ (s.volume V) (L^4)]
  change _ ≤ (R.machine t ht).pre.size+(4+fan S*G+B+fan S*J)*paid
  nlinarith only [cost,hlookup,four]

end PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenNativeBudget
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Inherited WorkWords FrozenTape ProgramSchemas Diagonal TeamScales Filter EnrichedOuter
open VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- The augmented machine's gates include every compiled frozen-row writer
and its measured state fields. The remaining inputs to this estimate are
the initial physical row count, the original selected geometric gate receipts
and the size of the actual bottom circuit. -/
theorem eventually_native_budget (hm : 0 < m) {u x : ℕ} (scales : EpochScales S u x)
    (A a B b J j C₀ Cf fExp Q : ℕ) :
    ∃ ω : ℝ, 0<ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r → (r:ℝ)≤2^((n:ℝ)^ω) →
      let T := epochs scales.τ n
      let start := CoverScale.initialDepth (Cube D) r n
      let w := 60*logWidth r n
      let V := CoverScale.sites (Cube D) start
      ∀ (deep : S.floor+1+S.drop*T ≤ start) {P : Type} [Fintype P] {bits : P → ℕ}
        {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} (R : Compiled bits deep budget cap w),
        Machine.LocalSizes (r:=r) (n:=n) A a B b J j R.machine →
      ∀ (base : Format), Fintype.card base.Rows ≤ C₀*physicalRows (bottom (D:=D) start) →
      ∀ (header : WorkWords.Ports V) (leaf : P ↪ Fin V) (wr : WidthRanges S start T w)
        {σ : Type} [Fintype σ] (f : Frame σ (outerPins S start w base 0)),
        f.size+1 ≤ rowWork Cf V (logWidth r n) fExp (bottom (D:=D) start) →
        ((Q*(compile (R.tapeSteps base header leaf wr hm) T le_rfl (repeatLeaf (fan S) f T)).size+
          Fintype.card (Slot (fan S) (Machine.Guess S start (fun _ _ => w)) T) : ℕ) : ℝ) < r*(n:ℝ)^(92/100:ℝ) := by
  obtain ⟨Cn,p,writer⟩ := eventually_frozen_node_work S hm scales C₀
  obtain ⟨Cp,prepare⟩ := eventually_tape_pre S scales C₀
  let C := Cf+Cp+(Cn+186+widthNodeFactor S+(2*S.fanIn+4))
  let h := max fExp (max 4 (max 3 p))
  obtain ⟨ω,hω,complete⟩ := eventually_tape_budget S A a B b J j 2 C h Q scales
  refine ⟨ω,hω,?_⟩
  filter_upwards [writer,prepare,complete,eventually_ranges S scales (fun _ => 0) (fun _ => 0),
    eventually_ge_atTop 1] with n localNode localPre work ranges hn
  intro r hr bound T start w V deep P fp bits budget cap R sizes base rows header leaf wr σ fs f bottomSize
  have hL : 1≤logWidth r n := by
    rw [public_logWidth]
    exact (Nat.clog_mono_right 2 (by nlinarith only [Nat.mul_le_mul hn hr] : 2≤2*n*r)).trans' (by decide)
  apply work r hr bound P bits deep budget cap R sizes base f
    (fun t ht => R.tapePre base t ht (prepHeader t header) (wr.initial t ht))
    (fun t ht => R.stageSteps base header leaf wr hm t ht)
  constructor
  · exact bottomSize.trans (rowWork_mono _ hL (by dsimp only [C]; omega) (le_max_left ..))
  · intro t ht
    have pre := localPre r hr base rows deep R t ht (prepHeader t header) (wr.initial t ht)
    exact pre.trans (Nat.add_le_add (Nat.le_mul_of_pos_left _ (by decide : 0<2))
      (rowWork_mono _ hL (by dsimp only [C]; omega) ((le_max_left ..).trans (le_max_right ..))))
  · intro t ht i hi
    let k : Fin S.rounds := ⟨i,hi⟩
    have stages := localNode r hr (Fintype.card base.Rows) rows t ht k
    have native := R.tapeNative_rowWork base hm wr header leaf ht k stages ((ranges r hr).2 t ht k) hL ((ranges r hr).1 t k)
    change (R.stageSteps base header leaf wr hm t ht k.val k.isLt).size + _ ≤ _
    rw [R.stageSteps_size]
    exact native.trans (Nat.add_le_add_left (rowWork_mono _ hL (by dsimp only [C]; omega)
      ((le_max_right ..).trans (le_max_right ..))) _)

end PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenNativeSeed
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.Inherited.WorkWords Packing.Inherited.FrozenTape
open Diagonal Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace TeamContraction ParseBatch ParseBatchVerifier Prewire
open TeamScales Filter EnrichedOuter VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1900000
set_option maxRecDepth 6000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)


/-- One calibrated seed processor performs the full sparse immutable-record
computation, the two work scans, geometry, and all guesses within the strict
public exponent. Its cutoffs precede the arity, wiring and private witnesses. -/
theorem reductionHelper7ad54e5570c3 (hm : 0 < m) {a x : ℕ} (scales : EpochScales S a x)
    (physical : ∀ d ≥ S.floor, S.FitsLevels d ∧ S.HasLeaves d ∧ S.RunsEnriched.{1,0} d)
    (headerFactor Q : ℕ) :
    ∃ A a₀ B b J j : ℕ, ∃ ω : ℝ, 0<ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r → (r:ℝ)≤2^((n:ℝ)^ω) →
      let d := CoverScale.initialDepth (Cube D) r n-1
      let T := epochs scales.τ n
      let copies := TeamScales.width n scales.α
      ∃ plan : SeedPlan S n r d T copies headerFactor Q, ∃ wr : WidthRanges S (d+1) T (60*logWidth r n),
        Machine.LocalSizes (r:=r) (n:=n) A a₀ B b J j plan.compiled.machine ∧ plan.TapeWithin S wr hm := by
  obtain ⟨A,a₀,B,b,J,j,u,hu,plans⟩ := eventually_measured_seed S hm scales physical headerFactor Q
  obtain ⟨v,hv,work⟩ := Compiled.eventually_native_budget S hm scales A a₀ B b J j 2 (5+64000*66^3) 3 Q
  refine ⟨A,a₀,B,b,J,j,min u v,lt_min hu hv,?_⟩
  filter_upwards [plans,work,eventually_native_bottom_range S scales,eventually_ranges S scales (fun _ => 0) (fun _ => 0),
    eventually_ge_atTop 1] with n chosen all rows range hn
  intro r hr room d T copies
  let start := CoverScale.initialDepth (Cube D) r n
  let L := logWidth r n
  have depth : d+1=start := by
    have pos : 1 ≤ start := Nat.succ_pos _
    change start-1+1=start
    omega
  have stretch (z : ℝ) (le : min u v ≤ z) : (r:ℝ)≤2^((n:ℝ)^z) := room.trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) le))
  obtain ⟨plan,sizes⟩ := chosen r hr (stretch u (min_le_left ..))
  have wr : WidthRanges S (d+1) T (60*L) := by rw [depth]; exact WidthRanges.of_ranges S (range r hr).2
  refine ⟨plan,wr,sizes,?_⟩
  intro teams time pins link inner Edge G order position σ fs f small fmt source
  have init := rows r hr
  dsimp only at init
  rw [←show d+1 = CoverScale.initialDepth (Cube D) r n from depth] at init
  have bound := all r hr (stretch v (min_le_right ..))
  dsimp only at bound
  rw [←show d+1 = CoverScale.initialDepth (Cube D) r n from depth] at bound
  exact bound plan.deep plan.compiled sizes fmt (Boundary.seedFormat_rows G order position copies) _ _ wr source
    (Boundary.seedTapeFrame_rowWork S plan G order position f small init.2 init.1)

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

section
open OAI
open OAI.Computability
open OAI.Computability.BorderVNP
open OAI.Computability.BorderVNP.PackedHistoryCircuit
open OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized
open OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.SelectedSchedule
open Crossing Cover BorderVNP.Epoch Packing Shortening Diagonal TeamScales Filter EnrichedOuter
open scoped Classical BorderVNP.Epoch.Cube
variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.SiteSchedule e)
theorem solution (hm : 0 < m) {a x : ℕ} (scales : EpochScales S a x)
    (physical : ∀ d ≥ S.floor, S.FitsLevels d ∧ S.HasLeaves d ∧ S.RunsEnriched.{1,0} d)
    (headerFactor Q : ℕ) :
    ∃ A a₀ B b J j : ℕ, ∃ ω : ℝ, 0<ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r → (r:ℝ)≤2^((n:ℝ)^ω) →
      let d := CoverScale.initialDepth (Cube D) r n-1
      let T := epochs scales.τ n
      let copies := TeamScales.width n scales.α
      ∃ plan : SeedPlan S n r d T copies headerFactor Q, ∃ wr : WidthRanges S (d+1) T (60*logWidth r n),
        Machine.LocalSizes (r:=r) (n:=n) A a₀ B b J j plan.compiled.machine ∧ plan.TapeWithin S wr hm := by
  first
  | exact @OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.SelectedSchedule.reductionHelper7ad54e5570c3
  | apply OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.SelectedSchedule.reductionHelper7ad54e5570c3 <;> assumption
end
