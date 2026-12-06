-- Prove2me | solution 1 for ssc_d1_rational_residue
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:25.064463+00:00
-- url     : https://prove2.me/submissions/f4214c05-1818-4973-ab6d-92c78fdd4e7e

import Definitions.hex_92.hex_ea.Def_SscResidues
private theorem norm_embed (x : Ssc.D1.dyadicIntegers) :
    ‖Ssc.D1.intoPadic x‖ = (padicNorm 2 (x:ℚ):ℝ) := by
  change ‖((x:ℚ):ℚ_[2])‖ = _
  rw [← Padic.padicNormE.is_norm,padicNormE.eq_padic_norm']

theorem solution (p : ℕ) (x y : Ssc.D1.dyadicIntegers) :
    Ssc.D1.rationalResidue p x = Ssc.D1.residueHom p x ∧
      (Ssc.D1.residueHom p x=Ssc.D1.residueHom p y ↔
        padicNorm 2 ((x:ℚ)-y) ≤ 1/(2:ℚ)^p) := by
  have unit : IsUnit ((x.val.den : ℕ) : ZMod (2^p)) := by
    have h := (PadicInt.isUnit_den (p:=2) x.val (Ssc.D1.intoPadic x).property).map
      (PadicInt.toZModPow p)
    simpa only [map_natCast] using h
  have fraction : x*(x.val.den : Ssc.D1.dyadicIntegers)=(x.val.num : Ssc.D1.dyadicIntegers) := by
    apply Subtype.ext
    change x.val*(x.val.den:ℚ)=(x.val.num:ℚ)
    exact Rat.mul_den_eq_num _
  have eq := congrArg (Ssc.D1.residueHom p) fraction
  simp only [map_mul,map_natCast,map_intCast] at eq
  constructor
  · unfold Ssc.D1.rationalResidue
    rw [← eq,mul_assoc,ZMod.mul_inv_of_unit _ unit,mul_one]
  · change (PadicInt.toZModPow p (Ssc.D1.intoPadic x) =
        PadicInt.toZModPow p (Ssc.D1.intoPadic y)) ↔ _
    rw [← sub_eq_zero,← map_sub,← RingHom.mem_ker,PadicInt.ker_toZModPow,
      ← PadicInt.norm_le_pow_iff_mem_span_pow,← map_sub,norm_embed,zpow_neg,zpow_natCast]
    change ((padicNorm 2 ((x:ℚ)-y):ℝ) ≤ (2^p:ℝ)⁻¹) ↔ _
    have denom : ((1/(2:ℚ)^p : ℚ) : ℝ) = (2^p:ℝ)⁻¹ := by push_cast; simp [one_div]
    rw [← denom, Rat.cast_le]
