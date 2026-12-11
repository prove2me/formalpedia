-- Prove2me | solution 1 for PNPMission.precisionRoundAfterStep_entry_num_den
-- status  : ACCEPTED   (prove)
-- author  : @intro_user0204
-- created : 2026-12-11T12:15:25.374381+00:00
-- url     : https://prove2.me/submissions/e71c4772-c3a9-497a-8ece-9674dd1beadd

import Definitions.hex_21.hex_5c.Def_PNPMission_SDP_RationalEllipsoidStep
import Definitions.hex_32.hex_3b.Def_PNPMission_SDP_RationalGrid
import Definitions.hex_4b.hex_f8.Def_PNPMission_SDP_EllipsoidPrecision
import Definitions.hex_a3.hex_98.Def_PNPMission_SDP_SdpOutputRounding
open Matrix PNPMission.RationalSqrt PNPMission.RationalGrid PNPMission.BHPZLink
open PNPMission.Ellipsoid PNPMission.RationalMatrixMass

namespace PNPMission.GrowthScratch

theorem dot_self_pos {k : ℕ} (g : Fin k → ℚ) (hg : g ≠ 0) : 0 < ∑ x, g x * g x := by
  have hnn : 0 ≤ ∑ x, g x * g x :=
    Finset.sum_nonneg (fun i _ => mul_self_nonneg (g i))
  rcases lt_or_eq_of_le hnn with h | h
  · exact h
  · exfalso
    apply hg
    funext i
    have h2 : g i * g i = 0 := by
      have hle := Finset.single_le_sum (f := fun j => g j * g j)
        (fun j _ => mul_self_nonneg (g j)) (Finset.mem_univ i)
      rw [← h] at hle
      exact le_antisymm hle (mul_self_nonneg _)
    exact mul_self_eq_zero.mp h2

theorem normUpper_entry_abs_le {k : ℕ} (hk : 2 ≤ k) (g : Fin k → ℚ) (hg : g ≠ 0)
    (i : Fin k) : |g i| ≤ PNPMission.Ellipsoid.normUpper g := by
  have hgg : (0:ℚ) < ∑ x, g x * g x := dot_self_pos g hg
  have hmu0 : (0:ℚ) < PNPMission.Ellipsoid.rationalMu k := by
    have h := (PNPMission.Ellipsoid.rationalMu_spec k hk).1
    exact_mod_cast h
  have hmu : (0:ℚ) < PNPMission.Ellipsoid.rationalMu k / 16 := by positivity
  obtain ⟨hlo, -⟩ := relativeUpperSqrt_spec (∑ x, g x * g x)
    (PNPMission.Ellipsoid.rationalMu k / 16) hgg hmu
  change Real.sqrt (((∑ x, g x * g x : ℚ):ℝ)) <
    (PNPMission.Ellipsoid.normUpper g : ℝ) at hlo
  have hggR : (0:ℝ) ≤ ((∑ x, g x * g x : ℚ):ℝ) := by exact_mod_cast hgg.le
  have hsq : g i ^ 2 ≤ ∑ x, g x * g x := by
    have hle := Finset.single_le_sum (f := fun j => g j * g j)
      (fun j _ => mul_self_nonneg (g j)) (Finset.mem_univ i)
    simpa [pow_two] using hle
  have hsqR : (g i : ℝ)^2 ≤ ((∑ x, g x * g x : ℚ):ℝ) := by
    have : ((g i : ℚ)^2 : ℝ) ≤ ((∑ x, g x * g x : ℚ):ℝ) := by exact_mod_cast hsq
    simpa using this
  have hgi : ((|g i| : ℚ):ℝ) ≤ Real.sqrt (((∑ x, g x * g x : ℚ):ℝ)) := by
    have h1 : (((|g i| : ℚ):ℝ))^2 ≤ (Real.sqrt (((∑ x, g x * g x : ℚ):ℝ)))^2 := by
      rw [Real.sq_sqrt hggR, ← Rat.cast_pow, sq_abs]
      exact_mod_cast hsq
    have h2 := sq_le_sq.mp h1
    rwa [abs_of_nonneg (by positivity), abs_of_nonneg (Real.sqrt_nonneg _)] at h2
  have hmain : ((|g i| : ℚ):ℝ) ≤ (PNPMission.Ellipsoid.normUpper g : ℝ) :=
    le_of_lt (lt_of_le_of_lt hgi hlo)
  exact_mod_cast hmain

theorem rationalStepShift_abs_le {k : ℕ} (hk : 2 ≤ k) (g : Fin k → ℚ) (hg : g ≠ 0)
    (i : Fin k) : |PNPMission.Ellipsoid.rationalStepShift g i| ≤ 1/((k:ℚ)+1) := by
  have hU := normUpper_entry_abs_le hk g hg i
  have hUpos : (0:ℚ) < PNPMission.Ellipsoid.normUpper g := by
    have h := (PNPMission.Ellipsoid.normUpper_spec hk g hg).1
    exact_mod_cast h
  set U := PNPMission.Ellipsoid.normUpper g with hUdef
  have hval : PNPMission.Ellipsoid.rationalStepShift g i =
      -(1/(((k:ℚ)+1)*U)) * g i := by
    simp only [PNPMission.Ellipsoid.rationalStepShift, Pi.smul_apply, smul_eq_mul]
    ring
  have hK : (0:ℚ) < ((k:ℚ)+1)*U := by positivity
  rw [hval, abs_mul, abs_neg, abs_of_pos (one_div_pos.mpr hK)]
  calc 1/(((k:ℚ)+1)*U) * |g i| ≤ 1/(((k:ℚ)+1)*U) * U := by
        apply mul_le_mul_of_nonneg_left hU (by positivity)
    _ = 1/((k:ℚ)+1) := by
        field_simp

/-- Binary digit-length is monotone, via the `b^k` characterisation. -/
theorem digits_length_mono {b : ℕ} (hb : 1 < b) {x y : ℕ} (h : x ≤ y) :
    (Nat.digits b x).length ≤ (Nat.digits b y).length := by
  apply (Nat.digits_length_le_iff hb x).mpr
  exact lt_of_le_of_lt h ((Nat.digits_length_le_iff hb y).mp le_rfl)

/-- `Int.floor` of a bounded rational has bounded absolute value. -/
theorem natAbs_floor_le {x : ℚ} {C : ℕ} (hx : |x| ≤ (C:ℚ)) :
    (Int.floor x).natAbs ≤ C := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hx
  have h1 : Int.floor x ≤ (C:ℤ) := by
    rw [Int.floor_le_iff]
    push_cast
    linarith
  have h2 : -(C:ℤ) ≤ Int.floor x := by
    rw [Int.le_floor]
    push_cast
    exact hlo
  have h3 : Int.floor x ≤ (C:ℤ) ∧ -(C:ℤ) ≤ Int.floor x := ⟨h1,h2⟩
  have : (Int.floor x).natAbs ≤ C := by omega
  exact this

/-- Numerator bound for grid rounding from any rational absolute bound. -/
theorem round_num_bound_of_abs_le {D : ℕ} (_hD : 0<D) (q : ℚ) {B : ℚ} (_hB : 0 ≤ B)
    (hq : |q| ≤ B) : (PNPMission.RationalGrid.round D q).num.natAbs ≤ Nat.ceil (B*D) + 1 := by
  have hDq : (0:ℚ) ≤ (D:ℚ) := Nat.cast_nonneg D
  have habs : |q*(D:ℚ)| ≤ (Nat.ceil (B*D) : ℚ) := by
    rw [abs_mul, abs_of_nonneg hDq]
    calc |q| * D ≤ B * D := by
          exact mul_le_mul_of_nonneg_right hq hDq
      _ ≤ (Nat.ceil (B*D) : ℚ) := Nat.le_ceil _
  have hfloor := natAbs_floor_le habs
  have h := PNPMission.RationalGrid.round_num_le_floor D q
  omega

/-- Mission-encoding length of one grid-rounded entry, from a rational magnitude bound. -/
theorem round_ratBits_le {D : ℕ} (hD : 0<D) (q : ℚ) {B : ℚ} (hB : 0 ≤ B) (hq : |q| ≤ B) :
    (PNPMission.BHPZLink.ratBits (PNPMission.RationalGrid.round D q)).length ≤
      2*(Nat.digits 2 (Nat.ceil (B*D) + 1)).length + 2*(Nat.digits 2 D).length + 3 := by
  have hn := round_num_bound_of_abs_le hD q hB hq
  have hd := PNPMission.RationalGrid.round_den_bound D hD q
  have hb1 := digits_length_mono (by norm_num : 1 < 2) hn
  have hb2 := digits_length_mono (by norm_num : 1 < 2) hd
  rw [PNPMission.BHPZLink.SdpRepair.ratBits_length]
  omega

/-- **Candidate 1 (single rounded step).** Every entry of the rounded successor
produced by `precisionRoundAfterStep` has denominator `≤ roundGrowthQ.den * D` and
numerator bounded by the mass of the *unrounded* rational successor times the grid.
No representation size of the input state is used, only its mass. -/
theorem precisionRoundAfterStep_entry_num_den
    {k : ℕ} (c a : Fin k → ℚ) (L : Matrix (Fin k) (Fin k) ℚ)
    (D : ℕ) (b : Fin k → ℚ) (N : Matrix (Fin k) (Fin k) ℚ)
    (h : PNPMission.Ellipsoid.precisionRoundAfterStep c a L = some (D, (b, N)))
    (i j : Fin k) :
    (N i j).den ≤ (roundGrowthQ k).den * D ∧
    (N i j).num.natAbs ≤ (roundGrowthQ k).num.natAbs *
      (Nat.ceil (mMass (rationalNextMatrix a L) * D) + 1) := by
  have hsome := PNPMission.Ellipsoid.precisionRoundState_some
    (rationalNextCenter c a L) b (rationalNextMatrix a L) N D h
  obtain ⟨hD, hauto⟩ := hsome
  obtain ⟨J, K, -, -, hround⟩ := PNPMission.Ellipsoid.autoRoundState_some D
    (rationalNextCenter c a L) b (rationalNextMatrix a L) N hauto
  obtain ⟨-, -, hN⟩ := PNPMission.Ellipsoid.roundState_some D
    (rationalNextCenter c a L) b (rationalNextMatrix a L) J K N hround
  have hval : N i j = roundGrowthQ k * PNPMission.RationalGrid.round D
      (rationalNextMatrix a L i j) := by
    rw [hN]; rfl
  have hden := PNPMission.RationalGrid.round_den_bound D hD (rationalNextMatrix a L i j)
  have hmass : 0 ≤ mMass (rationalNextMatrix a L) := mMass_nonneg _
  have hnum := round_num_bound_of_abs_le hD (rationalNextMatrix a L i j) hmass
    (entry_le_mMass (rationalNextMatrix a L) i j)
  rw [hval]
  constructor
  · calc (roundGrowthQ k * PNPMission.RationalGrid.round D (rationalNextMatrix a L i j)).den
        ≤ (roundGrowthQ k).den *
            (PNPMission.RationalGrid.round D (rationalNextMatrix a L i j)).den :=
          PNPMission.BHPZLink.SdpRepair.rat_mul_den_bound _ _
      _ ≤ (roundGrowthQ k).den * D := by
          exact Nat.mul_le_mul_left _ hden
  · calc (roundGrowthQ k * PNPMission.RationalGrid.round D (rationalNextMatrix a L i j)).num.natAbs
        ≤ (roundGrowthQ k).num.natAbs *
            (PNPMission.RationalGrid.round D (rationalNextMatrix a L i j)).num.natAbs :=
          PNPMission.BHPZLink.SdpRepair.rat_mul_num_bound _ _
      _ ≤ (roundGrowthQ k).num.natAbs *
            (Nat.ceil (mMass (rationalNextMatrix a L) * D) + 1) := by
          exact Nat.mul_le_mul_left _ hnum

/-- Bit-size corollary of Candidate 1. -/
theorem precisionRoundAfterStep_entry_bits
    {k : ℕ} (c a : Fin k → ℚ) (L : Matrix (Fin k) (Fin k) ℚ)
    (D : ℕ) (b : Fin k → ℚ) (N : Matrix (Fin k) (Fin k) ℚ)
    (h : PNPMission.Ellipsoid.precisionRoundAfterStep c a L = some (D, (b, N)))
    (i j : Fin k) :
    (PNPMission.BHPZLink.ratBits (N i j)).length ≤
      2*(Nat.digits 2 ((roundGrowthQ k).num.natAbs *
          (Nat.ceil (mMass (rationalNextMatrix a L) * D) + 1))).length +
      2*(Nat.digits 2 ((roundGrowthQ k).den * D)).length + 3 := by
  obtain ⟨hden, hnum⟩ := precisionRoundAfterStep_entry_num_den c a L D b N h i j
  rw [PNPMission.BHPZLink.SdpRepair.ratBits_length]
  have h1 := digits_length_mono (by norm_num : 1 < 2) hnum
  have h2 := digits_length_mono (by norm_num : 1 < 2) hden
  omega

end PNPMission.GrowthScratch

theorem solution {k : ℕ} (c a : Fin k → ℚ) (L : Matrix (Fin k) (Fin k) ℚ)
    (D : ℕ) (b : Fin k → ℚ) (N : Matrix (Fin k) (Fin k) ℚ)
    (h : PNPMission.Ellipsoid.precisionRoundAfterStep c a L = some (D, (b, N)))
    (i j : Fin k) :
    (N i j).den ≤ (PNPMission.Ellipsoid.roundGrowthQ k).den * D ∧
    (N i j).num.natAbs ≤ (PNPMission.Ellipsoid.roundGrowthQ k).num.natAbs *
      (Nat.ceil (PNPMission.RationalMatrixMass.mMass
        (PNPMission.Ellipsoid.rationalNextMatrix a L) * D) + 1) := by
  exact PNPMission.GrowthScratch.precisionRoundAfterStep_entry_num_den c a L D b N h i j
