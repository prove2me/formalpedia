-- Prove2me | solution 1 for Hlawka310.movingContactCell18Minors
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T15:15:20.556428+00:00
-- url     : https://prove2.me/submissions/28a44b5d-609e-4cc5-9e81-bfb496b9a359

import Definitions.hex_2f.hex_03.Def_Hlawka310ClippedReplayCore

set_option Elab.async false

section

open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

private theorem logScale_pos : 0<logScale := by decide

private theorem logScale_real_pos : 0<(logScale:ℝ) := by exact_mod_cast logScale_pos

private theorem le_ceilDiv_mul (a b : ℕ) (hb : 0<b) : a≤ceilDiv a b*b := by
  have h₁ := Nat.mod_lt (a+b-1) hb
  have h₂ := Nat.mod_add_div' (a+b-1) b
  unfold ceilDiv
  omega

private theorem floorDiv_real (a b : ℕ) (hb : 0<b) :
    ((a/b:ℕ):ℝ)≤(a:ℝ)/b := by
  rw [le_div_iff₀ (show (0:ℝ)<b by exact_mod_cast hb)]
  exact_mod_cast Nat.div_mul_le_self a b

private theorem ceilDiv_real (a b : ℕ) (hb : 0<b) :
    (a:ℝ)/b≤(ceilDiv a b:ℝ) := by
  rw [div_le_iff₀ (show (0:ℝ)<b by exact_mod_cast hb)]
  exact_mod_cast le_ceilDiv_mul a b hb

private theorem scaledFloor (a b : ℕ) (hb : 0<b) :
    logScaled (a*logScale/b)≤(a:ℝ)/b := by
  calc
    _ ≤ (((a*logScale:ℕ):ℝ)/b)/logScale :=
      div_le_div_of_nonneg_right (floorDiv_real (a*logScale) b hb) logScale_real_pos.le
    _ = _ := by push_cast; field_simp [logScale_real_pos.ne']

private theorem scaledCeil (a b : ℕ) (hb : 0<b) :
    (a:ℝ)/b≤logScaled (ceilDiv (a*logScale) b) := by
  calc
    _ = (((a*logScale:ℕ):ℝ)/b)/logScale := by
      push_cast
      field_simp [logScale_real_pos.ne']
    _ ≤ _ := div_le_div_of_nonneg_right (ceilDiv_real (a*logScale) b hb) logScale_real_pos.le

private theorem scaledFloorMul (a b : ℕ) :
    logScaled (a*b/logScale)≤logScaled a*logScaled b := by
  calc
    _ ≤ (((a*b:ℕ):ℝ)/logScale)/logScale :=
      div_le_div_of_nonneg_right (floorDiv_real (a*b) logScale logScale_pos) logScale_real_pos.le
    _ = _ := by push_cast; ring

private theorem scaledCeilMul (a b : ℕ) :
    logScaled a*logScaled b≤logScaled (ceilDiv (a*b) logScale) := by
  calc
    _ = (((a*b:ℕ):ℝ)/logScale)/logScale := by push_cast; ring
    _ ≤ _ := div_le_div_of_nonneg_right (ceilDiv_real (a*b) logScale logScale_pos) logScale_real_pos.le

private theorem lowerLogPower_sound {a b : ℕ} {r : ℝ} (hr : 0≤r)
    (ha : logScaled a≤r) (hb : logScaled b≤r^2) (j : ℕ) :
    logScaled (lowerLogPower a b j)≤r^(2*j+1) := by
  induction j with
  | zero => simpa [lowerLogPower] using ha
  | succ j ih =>
    rw [lowerLogPower,show 2*(j+1)+1=(2*j+1)+2 by omega,pow_add]
    exact (scaledFloorMul _ _).trans (mul_le_mul ih hb (by positivity) (by positivity))

private theorem upperLogPower_sound {a b : ℕ} {r : ℝ} (hr : 0≤r)
    (ha : r≤logScaled a) (hb : r^2≤logScaled b) (j : ℕ) :
    r^(2*j+1)≤logScaled (upperLogPower a b j) := by
  induction j with
  | zero => simpa [upperLogPower] using ha
  | succ j ih =>
    rw [upperLogPower,show 2*(j+1)+1=(2*j+1)+2 by omega,pow_add]
    exact (mul_le_mul ih hb (by positivity) (by positivity)).trans (scaledCeilMul _ _)

private theorem logTerm_floor (a b : ℕ) (hb : 0<b) :
    logScaled (2*a/b)≤2*logScaled a/b := by
  calc
    _ ≤ (((2*a:ℕ):ℝ)/b)/logScale :=
      div_le_div_of_nonneg_right (floorDiv_real (2*a) b hb) logScale_real_pos.le
    _ = _ := by push_cast; ring

private theorem logTerm_ceil (m a b : ℕ) (hb : 0<b) :
    (m:ℝ)*logScaled a/b≤logScaled (ceilDiv (m*a) b) := by
  calc
    _ = (((m*a:ℕ):ℝ)/b)/logScale := by push_cast; ring
    _ ≤ _ := div_le_div_of_nonneg_right (ceilDiv_real (m*a) b hb) logScale_real_pos.le

private theorem normalizedLogBoundsWithTerms_sound (n a b : ℕ) (hb : 0<b) (hba : b≤a) (hab : a≤2*b) :
    logScaled (normalizedLogBoundsWithTerms n a b).1≤Real.log ((a:ℝ)/b) ∧
      Real.log ((a:ℝ)/b)≤logScaled (normalizedLogBoundsWithTerms n a b).2 := by
  let r := ((a-b:ℕ):ℝ)/((a+b:ℕ):ℝ)
  let lo := (a-b)*logScale/(a+b)
  let hi := ceilDiv ((a-b)*logScale) (a+b)
  let ls := lo*lo/logScale
  let us := ceilDiv (hi*hi) logScale
  have hab_pos : 0<a+b := by omega
  have hr : 0≤r := by dsimp [r]; positivity
  have hA : (a:ℝ)≤2*(b:ℝ) := by exact_mod_cast hab
  have hB : (0:ℝ)<b := by exact_mod_cast hb
  have hA₀ : 0<(a:ℝ) := by exact_mod_cast (hb.trans_le hba)
  have hr₃ : r≤1/3 := by
    dsimp [r]
    rw [Nat.cast_sub hba,Nat.cast_add,div_le_iff₀ (add_pos hA₀ hB)]
    linarith only [hA]
  have hr₁ : r<1 := hr₃.trans_lt (by norm_num)
  have hratio : (1+r)/(1-r)=(a:ℝ)/b := by
    dsimp [r]
    rw [Nat.cast_sub hba,Nat.cast_add]
    field_simp [hB.ne']
    <;> ring
  have hlo : logScaled lo≤r := scaledFloor _ _ hab_pos
  have hhi : r≤logScaled hi := scaledCeil _ _ hab_pos
  have hls : logScaled ls≤r^2 := by
    rw [pow_two]
    exact (scaledFloorMul lo lo).trans (mul_le_mul hlo hlo (by positivity) hr)
  have hus : r^2≤logScaled us := by
    rw [pow_two]
    exact (mul_le_mul hhi hhi hr (by positivity)).trans (scaledCeilMul hi hi)
  have hLo (j : ℕ) : logScaled (2*lowerLogPower lo ls j/(2*j+1))≤
      2*(r^(2*j+1))/((2*j+1:ℕ):ℝ) := by
    exact (logTerm_floor _ _ (by omega)).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (lowerLogPower_sound hr hlo hls j)
        (by norm_num)) (by positivity))
  have hHi (j : ℕ) : 2*(r^(2*j+1))/((2*j+1:ℕ):ℝ)≤
      logScaled (ceilDiv (2*upperLogPower hi us j) (2*j+1)) := by
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (upperLogPower_sound hr hhi hus j) (by norm_num)) (by positivity)).trans ?_
    exact logTerm_ceil 2 _ _ (by omega)
  have hmainder : 2*(r^(2*n+1)/(1-r^2))≤logScaled (ceilDiv (9*upperLogPower hi us n) 4) := by
    have hrsq : r^2≤(1/3:ℝ)^2 := by gcongr
    have hn : 0<1-r^2 := by linarith only [hrsq]
    have hp : 0≤r^(2*n+1) := pow_nonneg hr _
    have hf : (2:ℝ)/(1-r^2)≤9/4 := by
      rw [div_le_iff₀ hn]
      linarith only [hrsq]
    have hrat : 2*(r^(2*n+1)/(1-r^2)) ≤ 9*r^(2*n+1)/4 := by
      calc
        _ = (2/(1-r^2))*r^(2*n+1) := by ring
        _ ≤ (9/4)*r^(2*n+1) := mul_le_mul_of_nonneg_right hf hp
        _ = _ := by ring
    refine hrat.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (upperLogPower_sound hr hhi hus n) (by norm_num)) (by norm_num)).trans ?_)
    exact logTerm_ceil 9 _ 4 (by decide)
  have C₁ := Real.sum_range_le_log_div hr hr₁ n
  have C₂ := Real.log_div_le_sum_range_add hr hr₁ n
  rw [hratio] at C₁ C₂
  have H₁ := Finset.sum_le_sum (s:=Finset.range n) fun j _ => hLo j
  have H₂ := Finset.sum_le_sum (s:=Finset.range n) fun j _ => hHi j
  simp only [logScaled,← Finset.sum_div,← Nat.cast_sum] at H₁ H₂
  push_cast at H₁ H₂
  have C (j : ℕ) : 2*r^(2*j+1)/(2*(j:ℝ)+1)=2*(r^(2*j+1)/(2*(j:ℝ)+1)) := by ring
  simp_rw [C,← Finset.mul_sum] at H₁ H₂
  constructor
  · change logScaled (∑ j ∈ Finset.range n,2*lowerLogPower lo ls j/(2*j+1))≤_
    simp only [logScaled,Nat.cast_sum]
    linarith only [H₁,C₁]
  · change _≤logScaled ((∑ j ∈ Finset.range n,ceilDiv (2*upperLogPower hi us j) (2*j+1))+
        ceilDiv (9*upperLogPower hi us n) 4)
    simp only [logScaled,Nat.cast_add,add_div,Nat.cast_sum] at hmainder ⊢
    linarith only [H₂,C₂,hmainder]

private theorem normalizedLogBounds_sound (a b : ℕ) (hb : 0<b) (hba : b≤a) (hab : a≤2*b) :
    logScaled (normalizedLogBounds a b).1≤Real.log ((a:ℝ)/b) ∧
      Real.log ((a:ℝ)/b)≤logScaled (normalizedLogBounds a b).2 :=
  normalizedLogBoundsWithTerms_sound 22 a b hb hba hab

end HlawkaSchatten.Threshold

end

section

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

private theorem exact_log_two_bounds : normalizedLogBounds 2 1=logTwoIntegerBounds := by
  decide +kernel

private theorem LogWitness.real_eq {a : LogWitness} {x : ℚ} (ha : a.Valid x) :
    (x:ℝ)=(a.num:ℝ)/a.den*(2:ℝ)^a.shift := by
  rw [ha.2.2.2]
  simp [LogWitness.rational]

private theorem LogWitness.real_pos {a : LogWitness} {x : ℚ} (ha : a.Valid x) : 0<(x:ℝ) := by
  rw [LogWitness.real_eq ha]
  have hn : 0<a.num := ha.1.trans_le ha.2.1
  have hn' : 0<(a.num:ℝ) := by exact_mod_cast hn
  have hd' : 0<(a.den:ℝ) := by exact_mod_cast ha.1
  exact mul_pos (div_pos hn' hd') (zpow_pos (by norm_num) _)

private theorem LogWitness.sound {a : LogWitness} {x : ℚ} (ha : a.Valid x) :
    (a.bounds.1:ℝ)/logScale≤Real.log (x:ℝ) ∧
      Real.log (x:ℝ)≤(a.bounds.2:ℝ)/logScale := by
  have hb := normalizedLogBounds_sound a.num a.den ha.1 ha.2.1 ha.2.2.1
  have ht := normalizedLogBounds_sound 2 1 (by decide) (by decide) (by decide)
  rw [exact_log_two_bounds] at ht
  norm_num at ht
  have hn : (0:ℝ)<a.num := by exact_mod_cast (ha.1.trans_le ha.2.1)
  have hd : (0:ℝ)<a.den := by exact_mod_cast ha.1
  rw [LogWitness.real_eq ha,Real.log_mul (div_pos hn hd).ne' (zpow_pos (by norm_num : (0:ℝ)<2) _).ne',
    Real.log_zpow]
  by_cases h : 0≤a.shift
  · rw [LogWitness.bounds,if_pos h]
    push_cast
    simp only [add_div,mul_div_assoc]
    have hE : (0:ℝ)≤a.shift := by exact_mod_cast h
    exact ⟨add_le_add hb.1 (mul_le_mul_of_nonneg_left ht.1 hE),
      add_le_add hb.2 (mul_le_mul_of_nonneg_left ht.2 hE)⟩
  · rw [LogWitness.bounds,if_neg h]
    push_cast
    simp only [add_div,mul_div_assoc]
    have hE : (a.shift:ℝ)≤0 := by exact_mod_cast (le_of_not_ge h)
    exact ⟨add_le_add hb.1 (mul_le_mul_of_nonpos_left ht.2 hE),
      add_le_add hb.2 (mul_le_mul_of_nonpos_left ht.1 hE)⟩

private theorem scale_pos : (0:ℝ)<logScale := by norm_num [logScale]

private theorem rational_rpow_upper {x y p : ℚ} (a b : LogWitness)
    (ha : a.Valid x) (hb : b.Valid y) (hp : 0≤p)
    (test : (p:ℚ)*(a.bounds.2:ℚ)≤(b.bounds.1:ℚ)) :
    (x:ℝ)^(p:ℝ)≤(y:ℝ) := by
  have hp' : (0:ℝ)≤p := by exact_mod_cast hp
  have htest : (p:ℝ)*(a.bounds.2:ℝ)≤(b.bounds.1:ℝ) := by exact_mod_cast test
  have hs := div_le_div_of_nonneg_right htest scale_pos.le
  rw [mul_div_assoc] at hs
  apply (Real.log_le_log_iff (Real.rpow_pos_of_pos (LogWitness.real_pos ha) _) (LogWitness.real_pos hb)).mp
  rw [Real.log_rpow (LogWitness.real_pos ha)]
  exact ((mul_le_mul_of_nonneg_left (LogWitness.sound ha).2 hp').trans hs).trans (LogWitness.sound hb).1

private theorem rational_rpow_lower {x y p : ℚ} (a b : LogWitness)
    (ha : a.Valid x) (hb : b.Valid y) (hp : 0≤p)
    (test : (b.bounds.2:ℚ)≤(p:ℚ)*(a.bounds.1:ℚ)) :
    (y:ℝ)≤(x:ℝ)^(p:ℝ) := by
  have hp' : (0:ℝ)≤p := by exact_mod_cast hp
  have htest : (b.bounds.2:ℝ)≤(p:ℝ)*(a.bounds.1:ℝ) := by exact_mod_cast test
  have hs := div_le_div_of_nonneg_right htest scale_pos.le
  rw [mul_div_assoc] at hs
  apply (Real.log_le_log_iff (LogWitness.real_pos hb) (Real.rpow_pos_of_pos (LogWitness.real_pos ha) _)).mp
  rw [Real.log_rpow (LogWitness.real_pos ha)]
  exact ((LogWitness.sound hb).2.trans hs).trans (mul_le_mul_of_nonneg_left (LogWitness.sound ha).1 hp')

end HlawkaSchatten.Threshold

end

section

open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

private theorem RatInterval.contains_scale {x : ℝ} {I : RatInterval} (h : I.Contains x) (b : ℚ) :
    (I.scale b).Contains ((b:ℝ)*x) := by
  unfold RatInterval.Contains RatInterval.scale
  by_cases H : 0≤b
  · rw [if_pos H]
    have H' : (0:ℝ)≤b := by exact_mod_cast H
    simp only [Rat.cast_mul]
    exact ⟨mul_le_mul_of_nonneg_left h.1 H',mul_le_mul_of_nonneg_left h.2 H'⟩
  · rw [if_neg H]
    have H' : (b:ℝ)≤0 := by exact_mod_cast (le_of_not_ge H)
    simp only [Rat.cast_mul]
    exact ⟨mul_le_mul_of_nonpos_left h.2 H',mul_le_mul_of_nonpos_left h.1 H'⟩

end HlawkaSchatten.Threshold

end

section

open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

private theorem PowerIntervalCertificate.sound {c : PowerIntervalCertificate} {x lo hi : ℚ}
    (hc : c.Valid x lo hi) (hlo : 0<lo) {q : ℝ} (hl : (lo:ℝ)≤q) (hh : q≤(hi:ℝ)) :
    c.values.Contains ((x:ℝ)^q) := by
  have hLo : (0:ℝ)<lo := by exact_mod_cast hlo
  have hq := hLo.trans_le hl
  have hHi : (0:ℝ)<hi := hq.trans_le hh
  by_cases hzero : x=0
  · rw [PowerIntervalCertificate.Valid,if_pos hzero] at hc
    rw [hzero,Rat.cast_zero,Real.zero_rpow hq.ne']
    exact ⟨by exact_mod_cast hc.1,by exact_mod_cast hc.2⟩
  rw [PowerIntervalCertificate.Valid,if_neg hzero] at hc
  obtain ⟨ha,hb,hhigh,hlow⟩ := hc
  have hpos := LogWitness.real_pos ha
  have hplo : 0≤lowerPowerExponent x lo hi := by
    unfold lowerPowerExponent
    split
    · exact_mod_cast hHi.le
    · exact hlo.le
  have hphi : 0≤upperPowerExponent x lo hi := by
    unfold upperPowerExponent
    split
    · exact hlo.le
    · exact_mod_cast hHi.le
  have hleft : (x:ℝ)^((lowerPowerExponent x lo hi):ℝ)≤(x:ℝ)^q := by
    unfold lowerPowerExponent
    split
    · have h : (x:ℝ)≤1 := by exact_mod_cast ‹x≤1›
      exact Real.rpow_le_rpow_of_exponent_ge' hpos.le h hq.le hh
    · have h : (1:ℝ)≤x := by exact_mod_cast (le_of_not_ge ‹¬x≤1›)
      exact Real.rpow_le_rpow_of_exponent_le h hl
  have hright : (x:ℝ)^q≤(x:ℝ)^((upperPowerExponent x lo hi):ℝ) := by
    unfold upperPowerExponent
    split
    · have h : (x:ℝ)≤1 := by exact_mod_cast ‹x≤1›
      exact Real.rpow_le_rpow_of_exponent_ge' hpos.le h hLo.le hl
    · have h : (1:ℝ)≤x := by exact_mod_cast (le_of_not_ge ‹¬x≤1›)
      exact Real.rpow_le_rpow_of_exponent_le h hh
  refine ⟨?_,hright.trans (rational_rpow_upper _ _ ha hb hphi hhigh)⟩
  rcases hlow with h | ⟨h,test⟩
  · exact (show (c.values.lo:ℝ)≤0 by exact_mod_cast h).trans (Real.rpow_nonneg hpos.le _)
  · exact (rational_rpow_lower _ _ ha h hplo test).trans hleft

end HlawkaSchatten.Threshold

end

section

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

private theorem RatInterval.point_contains (a : ℚ) : (RatInterval.point a).Contains (a:ℝ) :=
  ⟨le_rfl,le_rfl⟩

private theorem RatInterval.contains_add {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) : (a.add b).Contains (x+y) := by
  simp only [RatInterval.add,RatInterval.Contains,Rat.cast_add]
  exact ⟨add_le_add ha.1 hb.1,add_le_add ha.2 hb.2⟩

private theorem RatInterval.contains_sub {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) : (a.sub b).Contains (x-y) := by
  simp only [RatInterval.sub,RatInterval.Contains,Rat.cast_sub]
  exact ⟨sub_le_sub ha.1 hb.2,sub_le_sub ha.2 hb.1⟩

private theorem RatInterval.contains_mulNonneg {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) (h₁ : 0≤a.lo) (h₂ : 0≤b.lo) :
    (a.mulNonneg b).Contains (x*y) := by
  have h₁' : (0:ℝ)≤a.lo := by exact_mod_cast h₁
  have h₂' : (0:ℝ)≤b.lo := by exact_mod_cast h₂
  simp only [RatInterval.mulNonneg,RatInterval.Contains,Rat.cast_mul]
  exact ⟨mul_le_mul ha.1 hb.1 h₂' (h₁'.trans ha.1),
    mul_le_mul ha.2 hb.2 (h₂'.trans hb.1) (h₁'.trans (ha.1.trans ha.2))⟩

private theorem RatInterval.contains_mul {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) : (a.mul b).Contains (x*y) := by
  have lo := RatInterval.contains_scale hb a.lo
  have hi := RatInterval.contains_scale hb a.hi
  simp only [RatInterval.mul,RatInterval.Contains,Rat.cast_min,Rat.cast_max] at ⊢
  rcases le_total 0 y with hy | hy
  · exact ⟨(min_le_left _ _).trans (lo.1.trans (mul_le_mul_of_nonneg_right ha.1 hy)),
      (mul_le_mul_of_nonneg_right ha.2 hy).trans (hi.2.trans (le_max_right _ _))⟩
  · exact ⟨(min_le_right _ _).trans (hi.1.trans (mul_le_mul_of_nonpos_right ha.2 hy)),
      (mul_le_mul_of_nonpos_right ha.1 hy).trans (lo.2.trans (le_max_left _ _))⟩

private theorem RatInterval.contains_reciprocal {a : RatInterval} {x : ℝ}
    (ha : a.Contains x) (h₁ : 0<a.lo) : a.reciprocal.Contains (1/x) := by
  have h₁' : (0:ℝ)<a.lo := by exact_mod_cast h₁
  simp only [RatInterval.reciprocal,RatInterval.Contains,Rat.cast_div,Rat.cast_one]
  exact ⟨one_div_le_one_div_of_le (h₁'.trans_le ha.1) ha.2,one_div_le_one_div_of_le h₁' ha.1⟩

private theorem RatInterval.contains_divPos {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) (hn : 0<b.lo) :
    (a.divPos b).Contains (x/y) := by
  simpa only [RatInterval.divPos,div_eq_mul_inv,one_mul] using
    RatInterval.contains_mul ha (RatInterval.contains_reciprocal hb hn)

private theorem RatInterval.contains_of_endpoints {a b : RatInterval} {x : ℝ}
    (ha : a.Contains x) (h₁ : b.lo≤a.lo) (h₂ : a.hi≤b.hi) : b.Contains x := by
  exact ⟨(by exact_mod_cast h₁ : (b.lo:ℝ)≤a.lo).trans ha.1,
    ha.2.trans (by exact_mod_cast h₂)⟩

private theorem RatInterval.contains_rpow_of_certificates {a exponent : RatInterval} {x q : ℝ}
    (ha : a.Contains x) (he : exponent.Contains q) (hX : 0≤a.lo) (hE : 0<exponent.lo)
    {left right : PowerIntervalCertificate}
    (hl : left.Valid a.lo exponent.lo exponent.hi) (hr : right.Valid a.hi exponent.lo exponent.hi) :
    (⟨left.values.lo,right.values.hi⟩ : RatInterval).Contains (x^q) := by
  have h0 : (0:ℝ)≤a.lo := by exact_mod_cast hX
  have h1 : (0:ℝ)<exponent.lo := by exact_mod_cast hE
  have hq : 0≤q := h1.le.trans he.1
  have hl' := PowerIntervalCertificate.sound hl hE he.1 he.2
  have hr' := PowerIntervalCertificate.sound hr hE he.1 he.2
  exact ⟨hl'.1.trans (Real.rpow_le_rpow h0 ha.1 hq),
    (Real.rpow_le_rpow (h0.trans ha.1) ha.2 hq).trans hr'.2⟩

end HlawkaSchatten.Threshold

end

section

open Set

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxHeartbeats 2700000

private noncomputable def minorWeightAxis (p A x : ℝ) : ℝ :=
  x^(p-2)/(x^p+A)^(2-1/p)

private noncomputable def minorWeightSignal (p A x : ℝ) : ℝ :=
  (p-2)*A-(p+1)*x^p

private noncomputable def logMinorWeightAxis (p A x : ℝ) : ℝ :=
  (p-2)*Real.log x-(2-1/p)*Real.log (x^p+A)

private theorem minorWeightAxis_pos {p A x : ℝ} (hA : 0<A) (hx : 0<x) :
    0<minorWeightAxis p A x := by
  exact div_pos (Real.rpow_pos_of_pos hx _)
    (Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hx _) hA.le) _)

private theorem minorWeightAxis_log {p A x : ℝ} (hA : 0<A) (hx : 0<x) :
    Real.log (minorWeightAxis p A x)=logMinorWeightAxis p A x := by
  have hBase := add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hx p) hA.le
  rw [minorWeightAxis,Real.log_div (Real.rpow_pos_of_pos hx _).ne'
    (Real.rpow_pos_of_pos hBase _).ne',Real.log_rpow hx,Real.log_rpow hBase]
  rfl

private theorem hasDerivAt_logMinorWeightAxis {p A x : ℝ} (hp : 2<p) (hA : 0<A) (hx : 0<x) :
    HasDerivAt (logMinorWeightAxis p A) (minorWeightSignal p A x/(x*(x^p+A))) x := by
  have hp₀ : 0<p := by linarith only [hp]
  have hBase := add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hx p) hA.le
  have hFirst := (Real.hasDerivAt_log hx.ne').const_mul (p-2)
  have hSecond := (((Real.hasDerivAt_rpow_const (p:=p) (Or.inl hx.ne')).add_const A).log
    hBase.ne').const_mul (2-1/p)
  have formula : (p-2)*x⁻¹-(2-1/p)*(p*x^(p-1)/(x^p+A)) =
      minorWeightSignal p A x/(x*(x^p+A)) := by
    rw [minorWeightSignal,Real.rpow_sub hx p 1,Real.rpow_one]
    field_simp [hx.ne',hp₀.ne',hBase.ne']
    ring
  rw [←formula]
  exact hFirst.sub hSecond

private theorem minorWeightSignal_anti {p A : ℝ} (hp : 2<p) {x y : ℝ} (hx : 0≤x) (hxy : x≤y) :
    minorWeightSignal p A y≤minorWeightSignal p A x := by
  unfold minorWeightSignal
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hx hxy (by linarith only [hp])) (by linarith only [hp])) _

private theorem minorWeightAxis_increasing_to_endpoint {p A x u : ℝ} (hp : 2<p) (hA : 0<A)
    (hx : 0≤x) (hxu : x≤u) (hSignal : 0≤minorWeightSignal p A u) :
    minorWeightAxis p A x≤minorWeightAxis p A u := by
  rcases lt_or_eq_of_le hx with hx' | h0
  · have hu := hx'.trans_le hxu
    let f := logMinorWeightAxis p A
    let f' (z : ℝ) := minorWeightSignal p A z/(z*(z^p+A))
    have hD (z : ℝ) (hz : z∈Icc x u) : HasDerivAt f (f' z) z :=
      hasDerivAt_logMinorWeightAxis hp hA (hx'.trans_le hz.1)
    have mono : MonotoneOn f (Icc x u) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := f') (convex_Icc x u)
      · intro z hz
        exact (hD z hz).continuousAt.continuousWithinAt
      · intro z hz
        exact (hD z (interior_subset hz)).hasDerivWithinAt
      · intro z hz
        have hz' : z∈Icc x u := interior_subset hz
        have hz₀ := hx'.trans_le hz'.1
        have sign := hSignal.trans (minorWeightSignal_anti hp hz₀.le hz'.2)
        exact div_nonneg sign (mul_nonneg hz₀.le (add_nonneg (Real.rpow_nonneg hz₀.le _) hA.le))
    have H := mono (left_mem_Icc.mpr hxu) (right_mem_Icc.mpr hxu) hxu
    apply (Real.log_le_log_iff (minorWeightAxis_pos hA hx') (minorWeightAxis_pos hA hu)).mp
    simpa only [f,minorWeightAxis_log hA hx',minorWeightAxis_log hA hu] using H
  · have hx₀ : x=0 := h0.symm
    have hu := hx.trans hxu
    rw [hx₀,minorWeightAxis,Real.zero_rpow (by linarith only [hp] : p-2≠0),zero_div]
    exact div_nonneg (Real.rpow_nonneg hu _) (Real.rpow_nonneg (add_nonneg (Real.rpow_nonneg hu _) hA.le) _)

private theorem minorWeightAxis_decreasing_from_endpoint {p A l x : ℝ} (hp : 2<p) (hA : 0<A)
    (hl : 0≤l) (hlx : l≤x) (hSignal : minorWeightSignal p A l≤0) :
    minorWeightAxis p A x≤minorWeightAxis p A l := by
  have hl' : 0<l := by
    by_contra! bad
    have eq := le_antisymm bad hl
    rw [eq,minorWeightSignal,Real.zero_rpow (by linarith only [hp] : p≠0),mul_zero,sub_zero] at hSignal
    exact (not_lt_of_ge hSignal) (mul_pos (by linarith only [hp]) hA)
  have hx := hl'.trans_le hlx
  let f := logMinorWeightAxis p A
  let f' (z : ℝ) := minorWeightSignal p A z/(z*(z^p+A))
  have hD (z : ℝ) (hz : z∈Icc l x) : HasDerivAt f (f' z) z :=
    hasDerivAt_logMinorWeightAxis hp hA (hl'.trans_le hz.1)
  have anti : AntitoneOn f (Icc l x) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := f') (convex_Icc l x)
    · intro z hz
      exact (hD z hz).continuousAt.continuousWithinAt
    · intro z hz
      exact (hD z (interior_subset hz)).hasDerivWithinAt
    · intro z hz
      have hz' : z∈Icc l x := interior_subset hz
      have hz₀ := hl'.trans_le hz'.1
      have sign := (minorWeightSignal_anti hp hl'.le hz'.1).trans hSignal
      exact div_nonpos_of_nonpos_of_nonneg sign (mul_nonneg hz₀.le (add_nonneg (Real.rpow_nonneg hz₀.le _) hA.le))
  have H := anti (left_mem_Icc.mpr hlx) (right_mem_Icc.mpr hlx) hlx
  apply (Real.log_le_log_iff (minorWeightAxis_pos hA hx) (minorWeightAxis_pos hA hl')).mp
  simpa only [f,minorWeightAxis_log hA hx,minorWeightAxis_log hA hl'] using H

private theorem minorWeightAxis_min_endpoints {p A l x u : ℝ} (hp : 2<p) (hA : 0<A)
    (hl : 0≤l) (hlx : l≤x) (hxu : x≤u) :
    min (minorWeightAxis p A l) (minorWeightAxis p A u)≤minorWeightAxis p A x := by
  rcases le_total 0 (minorWeightSignal p A x) with h | h
  · exact (min_le_left _ _).trans (minorWeightAxis_increasing_to_endpoint hp hA hl hlx h)
  · exact (min_le_right _ _).trans
      (minorWeightAxis_decreasing_from_endpoint hp hA (hl.trans hlx) hxu h)


end HlawkaSchatten.MiddlePrimal

end

section

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private noncomputable def minorWeight (p x y z : ℝ) : ℝ :=
  ((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p)

private theorem minorWeight_factor {p x y z : ℝ} (hx : 0≤x) (hy : 0≤y) :
    minorWeight p x y z=y^(p-2)*minorWeightAxis p (y^p+z^p) x := by
  simp only [minorWeight,minorWeightAxis,Real.mul_rpow hx hy,add_assoc]
  ring

private theorem minorWeight_swap (p x y z : ℝ) : minorWeight p x y z=minorWeight p y x z := by
  simp only [minorWeight,mul_comm x y,add_comm (x^p) (y^p)]

/-- Increasing the magnitude of the unused coordinate decreases this Hessian weight. -/
private theorem minorWeight_unused_anti {p x y z u : ℝ} (hp : 2<p) (hx : 0≤x) (hy : 0≤y)
    (hz : 0≤z) (hzu : z≤u) (hBase : 0<x^p+y^p+z^p) :
    minorWeight p x y u≤minorWeight p x y z := by
  have hp₀ : 0<p := by linarith only [hp]
  have hexp : 0≤2-1/p := by
    have h := (div_le_iff₀ hp₀).mpr (show (1:ℝ)≤2*p by linarith only [hp])
    linarith only [h]
  unfold minorWeight
  have hMass := add_le_add (le_refl (x^p+y^p)) (Real.rpow_le_rpow hz hzu hp₀.le)
  exact div_le_div_of_nonneg_left (Real.rpow_nonneg (mul_nonneg hx hy) _)
    (Real.rpow_pos_of_pos hBase _) (Real.rpow_le_rpow hBase.le hMass hexp)

private theorem minorWeight_x_corner {p l x u y z lower : ℝ} (hp : 2<p)
    (hl : 0≤l) (hlx : l≤x) (hxu : x≤u) (hy : 0≤y) (hz : 0<z)
    (hL : lower≤minorWeight p l y z) (hU : lower≤minorWeight p u y z) :
    lower≤minorWeight p x y z := by
  have hA : 0<y^p+z^p := add_pos_of_nonneg_of_pos (Real.rpow_nonneg hy _) (Real.rpow_pos_of_pos hz _)
  have H := mul_le_mul_of_nonneg_left (minorWeightAxis_min_endpoints hp hA hl hlx hxu)
    (Real.rpow_nonneg hy (p-2))
  rw [mul_min_of_nonneg _ _ (Real.rpow_nonneg hy _),←minorWeight_factor (hl.trans hlx) hy,
    ←minorWeight_factor hl hy,←minorWeight_factor ((hl.trans hlx).trans hxu) hy] at H
  exact (le_min hL hU).trans H

/-- The correlated lower bound evaluates the four corners with the largest unused magnitude. -/
private theorem minorWeight_lower_corners {p x y z lx ux ly uy uz lower : ℝ}
    (hp : 2<p) (hX₀ : 0≤lx) (hXl : lx≤x) (hXu : x≤ux)
    (hY₀ : 0≤ly) (hYl : ly≤y) (hYu : y≤uy) (hZ₀ : 0≤z) (hZu : z≤uz) (hUZ : 0<uz)
    (hBase : 0<x^p+y^p+z^p)
    (hLL : lower≤minorWeight p lx ly uz) (hLU : lower≤minorWeight p lx uy uz)
    (hUL : lower≤minorWeight p ux ly uz) (hUU : lower≤minorWeight p ux uy uz) :
    lower≤minorWeight p x y z := by
  have left : lower≤minorWeight p lx y uz := by
    rw [minorWeight_swap]
    exact minorWeight_x_corner hp hY₀ hYl hYu hX₀ hUZ
      (by rwa [minorWeight_swap]) (by rwa [minorWeight_swap])
  have right : lower≤minorWeight p ux y uz := by
    rw [minorWeight_swap]
    exact minorWeight_x_corner hp hY₀ hYl hYu (hX₀.trans (hXl.trans hXu)) hUZ
      (by rwa [minorWeight_swap]) (by rwa [minorWeight_swap])
  exact (minorWeight_x_corner hp hX₀ hXl hXu (hY₀.trans hYl) hUZ left right).trans
    (minorWeight_unused_anti hp (hX₀.trans hXl) (hY₀.trans hYl) hZ₀ hZu hBase)

private theorem minorWeight_upper_active_increasing {p x y z u : ℝ}
    (hp : 2<p) (hx : 0≤x) (hy : 0≤y) (hA : 0<y^p+z^p) (hxu : x≤u)
    (hSignal : 0≤minorWeightSignal p (y^p+z^p) u) :
    minorWeight p x y z≤minorWeight p u y z := by
  rw [minorWeight_factor hx hy,minorWeight_factor (hx.trans hxu) hy]
  exact mul_le_mul_of_nonneg_left (minorWeightAxis_increasing_to_endpoint hp hA hx hxu hSignal)
    (Real.rpow_nonneg hy _)

private theorem minorWeight_upper_active_decreasing {p x y z l : ℝ}
    (hp : 2<p) (hl : 0≤l) (hy : 0≤y) (hA : 0<y^p+z^p) (hlx : l≤x)
    (hSignal : minorWeightSignal p (y^p+z^p) l≤0) :
    minorWeight p x y z≤minorWeight p l y z := by
  rw [minorWeight_factor (hl.trans hlx) hy,minorWeight_factor hl hy]
  exact mul_le_mul_of_nonneg_left (minorWeightAxis_decreasing_from_endpoint hp hA hl hlx hSignal)
    (Real.rpow_nonneg hy _)

end HlawkaSchatten.MiddlePrimal

end

section

open scoped BigOperators
open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private structure EndpointPowers where
  lower : ℕ × ℕ
  upper : ℕ × ℕ

private def EndpointPowers.range (e : EndpointPowers) (a : RatInterval) : RatInterval :=
  ⟨(powerIntervalFromScaled a.lo e.lower).values.lo,(powerIntervalFromScaled a.hi e.upper).values.hi⟩

private def EndpointPowers.Valid (e : EndpointPowers) (a ex : RatInterval) : Prop :=
  0≤a.lo ∧ 0<ex.lo ∧ (powerIntervalFromScaled a.lo e.lower).Valid a.lo ex.lo ex.hi ∧
    (powerIntervalFromScaled a.hi e.upper).Valid a.hi ex.lo ex.hi

private instance endpointPowersValidDecidable (e : EndpointPowers) (a ex : RatInterval) : Decidable (e.Valid a ex) := by
  unfold EndpointPowers.Valid
  infer_instance

private theorem EndpointPowers.sound {e : EndpointPowers} {a ex : RatInterval} {x q : ℝ}
    (h : e.Valid a ex) (hx : a.Contains x) (hq : ex.Contains q) :
    (e.range a).Contains (x^q) :=
  RatInterval.contains_rpow_of_certificates hx hq h.1 h.2.1 h.2.2.1 h.2.2.2

private def weightExponent (p : RatInterval) : RatInterval := p.sub (RatInterval.point 2)
private def denExponent (p : RatInterval) : RatInterval := (RatInterval.point 2).sub p.reciprocal

end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private structure MinorBoxPowers where
  firstMoment : EndpointPowers
  secondMoment : EndpointPowers
  remainingMoment : EndpointPowers
  numerator : EndpointPowers
  denominator : EndpointPowers

private def MinorBoxPowers.mass (M : MinorBoxPowers) (x y z : RatInterval) : RatInterval :=
  ((M.firstMoment.range x).add (M.secondMoment.range y)).add (M.remainingMoment.range z)

private def MinorBoxPowers.range (M : MinorBoxPowers) (x y z : RatInterval) : RatInterval :=
  (M.numerator.range (x.mulNonneg y)).divPos (M.denominator.range (M.mass x y z))

private def MinorBoxPowers.Valid (M : MinorBoxPowers) (x y z p : RatInterval) : Prop :=
  2<p.lo ∧ M.firstMoment.Valid x p ∧ M.secondMoment.Valid y p ∧ M.remainingMoment.Valid z p ∧
  M.numerator.Valid (x.mulNonneg y) (weightExponent p) ∧
  M.denominator.Valid (M.mass x y z) (denExponent p) ∧ 0<(M.denominator.range (M.mass x y z)).lo

private instance instMinorBoxPowersValid (M : MinorBoxPowers) (x y z p : RatInterval) :
    Decidable (M.Valid x y z p) := by
  unfold MinorBoxPowers.Valid
  infer_instance

private theorem MinorBoxPowers.sound {M : MinorBoxPowers} {X Y Z P : RatInterval} {p x y z : ℝ}
    (checked : M.Valid X Y Z P) (hP : P.Contains p)
    (hX : X.Contains x) (hY : Y.Contains y) (hZ : Z.Contains z) :
    (M.range X Y Z).Contains (minorWeight p x y z) := by
  obtain ⟨hP0,hM1,hM2,hM3,hN,hD,hD0⟩ := checked
  have hP' : (0:ℚ)<P.lo := (by norm_num : (0:ℚ)<2).trans hP0
  have hProd := RatInterval.contains_mulNonneg hX hY hM1.1 hM2.1
  have hWeight := RatInterval.contains_sub hP (RatInterval.point_contains (2:ℚ))
  have hNum := EndpointPowers.sound hN hProd hWeight
  have hMass := RatInterval.contains_add (RatInterval.contains_add
    (EndpointPowers.sound hM1 hX hP) (EndpointPowers.sound hM2 hY hP))
    (EndpointPowers.sound hM3 hZ hP)
  have hExp := RatInterval.contains_sub (RatInterval.point_contains (2:ℚ))
    (RatInterval.contains_reciprocal hP hP')
  have hDen := EndpointPowers.sound hD hMass hExp
  simpa only [MinorBoxPowers.range,minorWeight,Rat.cast_ofNat] using
    (RatInterval.contains_divPos hNum hDen hD0)

private theorem minorWeight_upper_active_increasing' {p x y z u : ℝ}
    (hp : 2<p) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) (hxu : x≤u)
    (hSignal : 0≤minorWeightSignal p (y^p+z^p) u) :
    minorWeight p x y z≤minorWeight p u y z := by
  rcases lt_or_eq_of_le hy with hy' | eq
  · exact minorWeight_upper_active_increasing hp hx hy
      (add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hy' _) (Real.rpow_nonneg hz _)) hxu hSignal
  · subst y
    simp [minorWeight,Real.zero_rpow (show p-2≠0 by linarith only [hp])]

private theorem minorWeight_upper_active_decreasing' {p x y z l : ℝ}
    (hp : 2<p) (hl : 0≤l) (hy : 0≤y) (hz : 0≤z) (hlx : l≤x)
    (hSignal : minorWeightSignal p (y^p+z^p) l≤0) :
    minorWeight p x y z≤minorWeight p l y z := by
  rcases lt_or_eq_of_le hy with hy' | eq
  · exact minorWeight_upper_active_decreasing hp hl hy
      (add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hy' _) (Real.rpow_nonneg hz _)) hlx hSignal
  · subst y
    simp [minorWeight,Real.zero_rpow (show p-2≠0 by linarith only [hp])]


end HlawkaSchatten.MiddlePrimal

end

section

namespace HlawkaSchatten.Threshold

private theorem RatInterval.contains_log_of_witnesses {a out : RatInterval} {x : ℝ}
    (h : a.Contains x) (wLo wHi : LogWitness) (hLo : wLo.Valid a.lo) (hHi : wHi.Valid a.hi)
    (bLo : out.lo ≤ (wLo.bounds.1:ℚ)/logScale)
    (bHi : (wHi.bounds.2:ℚ)/logScale ≤ out.hi) : out.Contains (Real.log x) := by
  have hPos : 0<x := (LogWitness.real_pos hLo).trans_le h.1
  have hlo : (out.lo:ℝ) ≤ (wLo.bounds.1:ℝ)/logScale := by exact_mod_cast bLo
  have hhi : (wHi.bounds.2:ℝ)/logScale ≤ (out.hi:ℝ) := by exact_mod_cast bHi
  exact ⟨hlo.trans ((LogWitness.sound hLo).1.trans (Real.log_le_log (LogWitness.real_pos hLo) h.1)),
    (Real.log_le_log hPos h.2).trans ((LogWitness.sound hHi).2.trans hhi)⟩

end HlawkaSchatten.Threshold

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private def minor310Cell18Weight0Corner0 : MinorBoxPowers := ⟨⟨(5065180497856,5069521540977),(5065180497856,5069521540977)⟩,⟨(9531329162140,9531905391788),(9531329162140,9531905391788)⟩,⟨(10483596230804,10484220594206),(10483596230804,10484220594206)⟩,⟨(7636586571071,7643593478364),(7636586571071,7643593478364)⟩,⟨(47072444270578,47089632822309),(47089968604356,47107167687436)⟩⟩
private theorem minor310Cell18Weight0Corner0Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (1577128077/10000000000 : ℝ)≤minorWeight p (60541/75000 : ℝ) (197/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight0Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (60541/75000:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((1577128077/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight0Corner0.range
    (RatInterval.point (60541/75000:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight0Corner1 : MinorBoxPowers := ⟨⟨(5065180497856,5069521540977),(5065180497856,5069521540977)⟩,⟨(10483596230804,10484220594206),(10483596230804,10484220594206)⟩,⟨(10483596230804,10484220594206),(10483596230804,10484220594206)⟩,⟨(7910835213748,7917143570842),(7910835213748,7917143570842)⟩,⟨(50122562538202,50141606757536),(50140695912979,50159751298119)⟩⟩
private theorem minor310Cell18Weight0Corner1Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (1577128077/10000000000 : ℝ)≤minorWeight p (60541/75000 : ℝ) (203/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight0Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (60541/75000:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((1577128077/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight0Corner1.range
    (RatInterval.point (60541/75000:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight0Corner2 : MinorBoxPowers := ⟨⟨(6115292986770,6119081886357),(6115292986770,6119081886357)⟩,⟨(9531329162140,9531905391788),(9531329162140,9531905391788)⟩,⟨(10483596230804,10484220594206),(10483596230804,10484220594206)⟩,⟨(8188346603043,8193915265060),(8188346603043,8193915265060)⟩,⟨(50440360837682,50459600968017),(50456588396530,50475838543257)⟩⟩
private theorem minor310Cell18Weight0Corner2Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (1577128077/10000000000 : ℝ)≤minorWeight p (64241/75000 : ℝ) (197/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight0Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (64241/75000:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((1577128077/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight0Corner2.range
    (RatInterval.point (64241/75000:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight0Corner3 : MinorBoxPowers := ⟨⟨(6115292986770,6119081886357),(6115292986770,6119081886357)⟩,⟨(10483596230804,10484220594206),(10483596230804,10484220594206)⟩,⟨(10483596230804,10484220594206),(10483596230804,10484220594206)⟩,⟨(8482410308175,8487160357811),(8482410308175,8487160357811)⟩,⟨(53575754819265,53596952657805),(53592545436550,53613753877794)⟩⟩
private theorem minor310Cell18Weight0Corner3Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (1577128077/10000000000 : ℝ)≤minorWeight p (64241/75000 : ℝ) (203/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight0Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (64241/75000:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((1577128077/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight0Corner3.range
    (RatInterval.point (64241/75000:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell18Weight0 (p x y z : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(60541/75000:ℚ), (64241/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1577128077/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(793/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell18Weight0Corner0Sound p hp) (minor310Cell18Weight0Corner1Sound p hp) (minor310Cell18Weight0Corner2Sound p hp) (minor310Cell18Weight0Corner3Sound p hp)


private def minor310Cell18Weight1Corner0 : MinorBoxPowers := ⟨⟨(9531329162140,9531905391788),(9531329162140,9531905391788)⟩,⟨(9531329162140,9531905391788),(9531329162140,9531905391788)⟩,⟨(6115292986770,6119081886357),(6115292986770,6119081886357)⟩,⟨(9650771080413,9651938017030),(9650771080413,9651938017030)⟩,⟨(47382250837514,47399625795566),(47397918497786,47415302895568)⟩⟩
private theorem minor310Cell18Weight1Corner0Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (965717699/5000000000 : ℝ)≤minorWeight p (197/200 : ℝ) (197/200 : ℝ) (64241/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight1Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (197/200:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (64241/75000:ℚ))
  have h0 : (((965717699/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight1Corner0.range
    (RatInterval.point (197/200:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (64241/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight1Corner1 : MinorBoxPowers := ⟨⟨(9531329162140,9531905391788),(9531329162140,9531905391788)⟩,⟨(10483596230804,10484220594206),(10483596230804,10484220594206)⟩,⟨(6115292986770,6119081886357),(6115292986770,6119081886357)⟩,⟨(9997354052393,9997363051031),(9997354052393,9997363051031)⟩,⟨(50440360837682,50459600968017),(50456588396530,50475838543257)⟩⟩
private theorem minor310Cell18Weight1Corner1Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (965717699/5000000000 : ℝ)≤minorWeight p (197/200 : ℝ) (203/200 : ℝ) (64241/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight1Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (197/200:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (64241/75000:ℚ))
  have h0 : (((965717699/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight1Corner1.range
    (RatInterval.point (197/200:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (64241/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight1Corner2 : MinorBoxPowers := ⟨⟨(10483596230804,10484220594206),(10483596230804,10484220594206)⟩,⟨(9531329162140,9531905391788),(9531329162140,9531905391788)⟩,⟨(6115292986770,6119081886357),(6115292986770,6119081886357)⟩,⟨(9997354052393,9997363051031),(9997354052393,9997363051031)⟩,⟨(50440360837682,50459600968017),(50456588396530,50475838543257)⟩⟩
private theorem minor310Cell18Weight1Corner2Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (965717699/5000000000 : ℝ)≤minorWeight p (203/200 : ℝ) (197/200 : ℝ) (64241/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight1Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (203/200:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (64241/75000:ℚ))
  have h0 : (((965717699/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight1Corner2.range
    (RatInterval.point (203/200:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (64241/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight1Corner3 : MinorBoxPowers := ⟨⟨(10483596230804,10484220594206),(10483596230804,10484220594206)⟩,⟨(10483596230804,10484220594206),(10483596230804,10484220594206)⟩,⟨(6115292986770,6119081886357),(6115292986770,6119081886357)⟩,⟨(10355150208977,10356383672987),(10355150208977,10356383672987)⟩,⟨(53575754819265,53596952657805),(53592545436550,53613753877794)⟩⟩
private theorem minor310Cell18Weight1Corner3Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (965717699/5000000000 : ℝ)≤minorWeight p (203/200 : ℝ) (203/200 : ℝ) (64241/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight1Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (203/200:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (64241/75000:ℚ))
  have h0 : (((965717699/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight1Corner3.range
    (RatInterval.point (203/200:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (64241/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell18Weight1 (p x y z : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(60541/75000:ℚ), (64241/75000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (965717699/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(793/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(60541/75000:ℚ), (64241/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell18Weight1Corner0Sound p hp) (minor310Cell18Weight1Corner1Sound p hp) (minor310Cell18Weight1Corner2Sound p hp) (minor310Cell18Weight1Corner3Sound p hp)


private theorem minor310Cell18Weight2First (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(4817/37500:ℚ), (1948/9375:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(197/100 : ℝ)^p) (1948/9375 : ℝ) := by
  let v0 : ℝ := (197/100 : ℝ)
  have h0 : (⟨(197/100:ℚ), (197/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (197/100:ℚ)
  let v2 : ℝ := (1948/9375 : ℝ)
  have h2 : (⟨(1948/9375:ℚ), (1948/9375:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1948/9375:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(293/250:ℚ), (147/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1043/250:ℚ), (522/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(14769824073/10000000000000:ℚ), (4279206909/625000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4817/37500:ℚ) (14769824073,14891564981)) (right:=powerIntervalFromScaled (1948/9375:ℚ) (68038344742,68467310544)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(10738827898603/1250000000000:ℚ), (86143940576643/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (85910623188824,86143940576643)) (right:=powerIntervalFromScaled (197/100:ℚ) (85910623188824,86143940576643)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(85925393012897/10000000000000:ℚ), (86212407887187/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(20140912122223/2000000000000:ℚ), (25346447918833/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(34019172371/5000000000000:ℚ), (4279206909/625000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1948/9375:ℚ) (68038344742,68467310544)) (right:=powerIntervalFromScaled (1948/9375:ℚ) (68038344742,68467310544)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(283855974263/10000000000000:ℚ), (4467492013/156250000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(100418641122283/10000000000000:ℚ), (101101935701069/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (100418641122283/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell18Weight2Second (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((1948/9375 : ℝ)^p+(197/100 : ℝ)^p) (1948/9375 : ℝ) := by
  let v0 : ℝ := (1948/9375 : ℝ)
  have h0 : (⟨(1948/9375:ℚ), (1948/9375:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1948/9375:ℚ)
  let v2 : ℝ := (197/100 : ℝ)
  have h2 : (⟨(197/100:ℚ), (197/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (197/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(293/250:ℚ), (147/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1043/250:ℚ), (522/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(34019172371/5000000000000:ℚ), (4279206909/625000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1948/9375:ℚ) (68038344742,68467310544)) (right:=powerIntervalFromScaled (1948/9375:ℚ) (68038344742,68467310544)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(10738827898603/1250000000000:ℚ), (86143940576643/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (85910623188824,86143940576643)) (right:=powerIntervalFromScaled (197/100:ℚ) (85910623188824,86143940576643)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(42989330766783/5000000000000:ℚ), (86212407887187/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(100766991317339/10000000000000:ℚ), (25346447918833/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(283855974263/10000000000000:ℚ), (4467492013/156250000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(100481071828507/10000000000000:ℚ), (101101935701069/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (100481071828507/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell18Weight2Data : MinorBoxPowers := ⟨⟨(68038344742,68467310544),(68038344742,68467310544)⟩,⟨(68038344742,68467310544),(68038344742,68467310544)⟩,⟨(85910623188824,86143940576643),(85910623188824,86143940576643)⟩,⟨(248334337578,251475588343),(248334337578,251475588343)⟩,⟨(375651838242365,375972998094581),(377375809598429,377698850918803)⟩⟩

private theorem minor310Cell18Weight2 (p x y z : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(4817/37500:ℚ), (1948/9375:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(4817/37500:ℚ), (1948/9375:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(197/100 : ℝ)^p) : minorWeight p x y z≤(334719/500000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(793/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(4817/37500:ℚ), (1948/9375:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(4817/37500:ℚ), (1948/9375:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(197/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell18Weight2First p hp y hy)
  have boundY : minorWeight p (1948/9375 : ℝ) y (197/100 : ℝ)≤minorWeight p (1948/9375 : ℝ) (1948/9375 : ℝ) (197/100 : ℝ) := by
    rw [minorWeight_swap p (1948/9375 : ℝ) y,minorWeight_swap p (1948/9375 : ℝ) (1948/9375 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(1948/9375 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell18Weight2Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell18Weight2Data) (by decide +kernel) hp
    (RatInterval.point_contains (1948/9375:ℚ)) (RatInterval.point_contains (1948/9375:ℚ)) (RatInterval.point_contains (197/100:ℚ))
  have exactUpper : ((minor310Cell18Weight2Data.range (RatInterval.point (1948/9375:ℚ)) (RatInterval.point (1948/9375:ℚ)) (RatInterval.point (197/100:ℚ))).hi:ℝ)≤
      (((334719/500000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell18Weight3First (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(4817/37500 : ℝ)^p) (1948/9375 : ℝ) := by
  let v0 : ℝ := (4817/37500 : ℝ)
  have h0 : (⟨(4817/37500:ℚ), (4817/37500:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4817/37500:ℚ)
  let v2 : ℝ := (1948/9375 : ℝ)
  have h2 : (⟨(1948/9375:ℚ), (1948/9375:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1948/9375:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(293/250:ℚ), (147/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1043/250:ℚ), (522/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(10738827898603/1250000000000:ℚ), (94756152105933/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (85910623188824,86143940576643)) (right:=powerIntervalFromScaled (203/100:ℚ) (94488168779417,94756152105933)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(14769824073/10000000000000:ℚ), (14891564981/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4817/37500:ℚ) (14769824073,14891564981)) (right:=powerIntervalFromScaled (4817/37500:ℚ) (14769824073,14891564981)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(85925393012897/10000000000000:ℚ), (47385521835457/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(20140912122223/2000000000000:ℚ), (22290149471399/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(34019172371/5000000000000:ℚ), (4279206909/625000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1948/9375:ℚ) (68038344742,68467310544)) (right:=powerIntervalFromScaled (1948/9375:ℚ) (68038344742,68467310544)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(283855974263/10000000000000:ℚ), (4467492013/156250000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(100418641122283/10000000000000:ℚ), (27791722845683/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (100418641122283/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell18Weight3Second (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((1948/9375 : ℝ)^p+(4817/37500 : ℝ)^p) (197/100 : ℝ)≤0 := by
  let v0 : ℝ := (1948/9375 : ℝ)
  have h0 : (⟨(1948/9375:ℚ), (1948/9375:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1948/9375:ℚ)
  let v2 : ℝ := (4817/37500 : ℝ)
  have h2 : (⟨(4817/37500:ℚ), (4817/37500:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4817/37500:ℚ)
  let v4 : ℝ := (197/100 : ℝ)
  have h4 : (⟨(197/100:ℚ), (197/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (197/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(293/250:ℚ), (147/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1043/250:ℚ), (522/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(34019172371/5000000000000:ℚ), (4279206909/625000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1948/9375:ℚ) (68038344742,68467310544)) (right:=powerIntervalFromScaled (1948/9375:ℚ) (68038344742,68467310544)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(14769824073/10000000000000:ℚ), (14891564981/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4817/37500:ℚ) (14769824073,14891564981)) (right:=powerIntervalFromScaled (4817/37500:ℚ) (14769824073,14891564981)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(16561633763/2000000000000:ℚ), (3334355021/400000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(97051173851/10000000000000:ℚ), (49015018809/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(10738827898603/1250000000000:ℚ), (86143940576643/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (85910623188824,86143940576643)) (right:=powerIntervalFromScaled (197/100:ℚ) (85910623188824,86143940576643)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(358419119943773/10000000000000:ℚ), (179868547924031/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-359640044674211/10000000000000:ℚ), (-71664217981231/2000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-71664217981231/2000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell18Weight3Data : MinorBoxPowers := ⟨⟨(68038344742,68467310544),(68038344742,68467310544)⟩,⟨(85910623188824,86143940576643),(85910623188824,86143940576643)⟩,⟨(14769824073,14891564981),(14769824073,14891564981)⟩,⟨(3497926415121,3510446296517),(3497926415121,3510446296517)⟩,⟨(375260129610219,375580862228427),(376981108199073,377303718595008)⟩⟩

private theorem minor310Cell18Weight3 (p x y z : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(4817/37500:ℚ), (1948/9375:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(4817/37500:ℚ), (1948/9375:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(4817/37500 : ℝ)^p) : minorWeight p x y z≤(9354701/1000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(793/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(4817/37500:ℚ), (1948/9375:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(4817/37500 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell18Weight3First p hp y hy)
  have boundY : minorWeight p (1948/9375 : ℝ) y (4817/37500 : ℝ)≤minorWeight p (1948/9375 : ℝ) (197/100 : ℝ) (4817/37500 : ℝ) := by
    rw [minorWeight_swap p (1948/9375 : ℝ) y,minorWeight_swap p (1948/9375 : ℝ) (197/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(197/100 : ℝ)) (by norm_num : 0≤(1948/9375 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell18Weight3Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell18Weight3Data) (by decide +kernel) hp
    (RatInterval.point_contains (1948/9375:ℚ)) (RatInterval.point_contains (197/100:ℚ)) (RatInterval.point_contains (4817/37500:ℚ))
  have exactUpper : ((minor310Cell18Weight3Data.range (RatInterval.point (1948/9375:ℚ)) (RatInterval.point (197/100:ℚ)) (RatInterval.point (4817/37500:ℚ))).hi:ℝ)≤
      (((9354701/1000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell18Weight4Corner0 : MinorBoxPowers := ⟨⟨(14061888392053,14067934407742),(14061888392053,14067934407742)⟩,⟨(14061888392053,14067934407742),(14061888392053,14067934407742)⟩,⟨(18926765572844,18941998843503),(18926765572844,18941998843503)⟩,⟨(12864686706269,12875751623947),(12864686706269,12875751623947)⟩,⟨(135861855697618,135945421214660),(135994814621075,136078493287781)⟩⟩
private theorem minor310Cell18Weight4Corner0Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (857499147/10000000000 : ℝ)≤minorWeight p (83509/75000 : ℝ) (83509/75000 : ℝ) (91709/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight4Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (83509/75000:ℚ))
    (RatInterval.point_contains (83509/75000:ℚ)) (RatInterval.point_contains (91709/75000:ℚ))
  have h0 : (((857499147/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight4Corner0.range
    (RatInterval.point (83509/75000:ℚ)) (RatInterval.point (83509/75000:ℚ))
    (RatInterval.point (91709/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight4Corner1 : MinorBoxPowers := ⟨⟨(14061888392053,14067934407742),(14061888392053,14067934407742)⟩,⟨(18926765572844,18941998843503),(18926765572844,18941998843503)⟩,⟨(18926765572844,18941998843503),(18926765572844,18941998843503)⟩,⟨(14357361024446,14375094619345),(14357361024446,14375094619345)⟩,⟨(160357570320881,160462471291633),(160547622639661,160652692783159)⟩⟩
private theorem minor310Cell18Weight4Corner1Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (857499147/10000000000 : ℝ)≤minorWeight p (83509/75000 : ℝ) (91709/75000 : ℝ) (91709/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight4Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (83509/75000:ℚ))
    (RatInterval.point_contains (91709/75000:ℚ)) (RatInterval.point_contains (91709/75000:ℚ))
  have h0 : (((857499147/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight4Corner1.range
    (RatInterval.point (83509/75000:ℚ)) (RatInterval.point (91709/75000:ℚ))
    (RatInterval.point (91709/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight4Corner2 : MinorBoxPowers := ⟨⟨(18926765572844,18941998843503),(18926765572844,18941998843503)⟩,⟨(14061888392053,14067934407742),(14061888392053,14067934407742)⟩,⟨(18926765572844,18941998843503),(18926765572844,18941998843503)⟩,⟨(14357361024446,14375094619345),(14357361024446,14375094619345)⟩,⟨(160357570320881,160462471291633),(160547622639661,160652692783159)⟩⟩
private theorem minor310Cell18Weight4Corner2Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (857499147/10000000000 : ℝ)≤minorWeight p (91709/75000 : ℝ) (83509/75000 : ℝ) (91709/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight4Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (91709/75000:ℚ))
    (RatInterval.point_contains (83509/75000:ℚ)) (RatInterval.point_contains (91709/75000:ℚ))
  have h0 : (((857499147/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight4Corner2.range
    (RatInterval.point (91709/75000:ℚ)) (RatInterval.point (83509/75000:ℚ))
    (RatInterval.point (91709/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight4Corner3 : MinorBoxPowers := ⟨⟨(18926765572844,18941998843503),(18926765572844,18941998843503)⟩,⟨(18926765572844,18941998843503),(18926765572844,18941998843503)⟩,⟨(18926765572844,18941998843503),(18926765572844,18941998843503)⟩,⟨(16023228570800,16049031648825),(16023228570800,16049031648825)⟩,⟨(186478206714292,186606831601550),(186731135207804,186859994245003)⟩⟩
private theorem minor310Cell18Weight4Corner3Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (857499147/10000000000 : ℝ)≤minorWeight p (91709/75000 : ℝ) (91709/75000 : ℝ) (91709/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight4Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (91709/75000:ℚ))
    (RatInterval.point_contains (91709/75000:ℚ)) (RatInterval.point_contains (91709/75000:ℚ))
  have h0 : (((857499147/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight4Corner3.range
    (RatInterval.point (91709/75000:ℚ)) (RatInterval.point (91709/75000:ℚ))
    (RatInterval.point (91709/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell18Weight4 (p x y z : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(83509/75000:ℚ), (91709/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(83509/75000:ℚ), (91709/75000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(83509/75000:ℚ), (91709/75000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (857499147/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(793/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(83509/75000:ℚ), (91709/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell18Weight4Corner0Sound p hp) (minor310Cell18Weight4Corner1Sound p hp) (minor310Cell18Weight4Corner2Sound p hp) (minor310Cell18Weight4Corner3Sound p hp)


private def minor310Cell18Weight5Corner0 : MinorBoxPowers := ⟨⟨(4740430432266,4744889112433),(4740430432266,4744889112433)⟩,⟨(9077934148319,9079040242422),(9077934148319,9079040242422)⟩,⟨(10982966951081,10984265601248),(10982966951081,10984265601248)⟩,⟨(7318234361952,7326010156239),(7318234361952,7326010156239)⟩,⟨(46194300461894,46210963270299),(46215839617272,46232515274344)⟩⟩
private theorem minor310Cell18Weight5Corner0Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (374887549/2500000000 : ℝ)≤minorWeight p (59291/75000 : ℝ) (97/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight5Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (59291/75000:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((374887549/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight5Corner0.range
    (RatInterval.point (59291/75000:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight5Corner1 : MinorBoxPowers := ⟨⟨(4740430432266,4744889112433),(4740430432266,4744889112433)⟩,⟨(10982966951081,10984265601248),(10982966951081,10984265601248)⟩,⟨(10982966951081,10984265601248),(10982966951081,10984265601248)⟩,⟨(7853429151003,7859886436724),(7853429151003,7859886436724)⟩,⟨(52328176562901,52348590096717),(52351470921492,52371899035832)⟩⟩
private theorem minor310Cell18Weight5Corner1Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (374887549/2500000000 : ℝ)≤minorWeight p (59291/75000 : ℝ) (103/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight5Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (59291/75000:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((374887549/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight5Corner1.range
    (RatInterval.point (59291/75000:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight5Corner2 : MinorBoxPowers := ⟨⟨(6501270832607,6504797437947),(6501270832607,6504797437947)⟩,⟨(9077934148319,9079040242422),(9077934148319,9079040242422)⟩,⟨(10982966951081,10984265601248),(10982966951081,10984265601248)⟩,⟨(8226234794139,8231699966921),(8226234794139,8231699966921)⟩,⟨(51853068415108,51873185101908),(51872577229285,51892706085021)⟩⟩
private theorem minor310Cell18Weight5Corner2Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (374887549/2500000000 : ℝ)≤minorWeight p (65491/75000 : ℝ) (97/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight5Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (65491/75000:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((374887549/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight5Corner2.range
    (RatInterval.point (65491/75000:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight5Corner3 : MinorBoxPowers := ⟨⟨(6501270832607,6504797437947),(6501270832607,6504797437947)⟩,⟨(10982966951081,10984265601248),(10982966951081,10984265601248)⟩,⟨(10982966951081,10984265601248),(10982966951081,10984265601248)⟩,⟨(8827833182162,8831577562868),(8827833182162,8831577562868)⟩,⟨(58271148265979,58295358075451),(58292268683500,58316492248354)⟩⟩
private theorem minor310Cell18Weight5Corner3Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (374887549/2500000000 : ℝ)≤minorWeight p (65491/75000 : ℝ) (103/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight5Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (65491/75000:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((374887549/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight5Corner3.range
    (RatInterval.point (65491/75000:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell18Weight5 (p x y z : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(59291/75000:ℚ), (65491/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (374887549/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(793/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell18Weight5Corner0Sound p hp) (minor310Cell18Weight5Corner1Sound p hp) (minor310Cell18Weight5Corner2Sound p hp) (minor310Cell18Weight5Corner3Sound p hp)


private def minor310Cell18Weight6Corner0 : MinorBoxPowers := ⟨⟨(9077934148319,9079040242422),(9077934148319,9079040242422)⟩,⟨(9077934148319,9079040242422),(9077934148319,9079040242422)⟩,⟨(6501270832607,6504797437947),(6501270832607,6504797437947)⟩,⟨(9308658951069,9310927502449),(9308658951069,9310927502449)⟩,⟨(45742732432165,45759126415467),(45760670179163,45777074821088)⟩⟩
private theorem minor310Cell18Weight6Corner0Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (918901723/5000000000 : ℝ)≤minorWeight p (97/100 : ℝ) (97/100 : ℝ) (65491/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight6Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (97/100:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (65491/75000:ℚ))
  have h0 : (((918901723/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight6Corner0.range
    (RatInterval.point (97/100:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (65491/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight6Corner1 : MinorBoxPowers := ⟨⟨(9077934148319,9079040242422),(9077934148319,9079040242422)⟩,⟨(10982966951081,10984265601248),(10982966951081,10984265601248)⟩,⟨(6501270832607,6504797437947),(6501270832607,6504797437947)⟩,⟨(9989416838459,9989452816620),(9989416838459,9989452816620)⟩,⟨(51853068415108,51873185101908),(51872577229285,51892706085021)⟩⟩
private theorem minor310Cell18Weight6Corner1Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (918901723/5000000000 : ℝ)≤minorWeight p (97/100 : ℝ) (103/100 : ℝ) (65491/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight6Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (97/100:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (65491/75000:ℚ))
  have h0 : (((918901723/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight6Corner1.range
    (RatInterval.point (97/100:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (65491/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight6Corner2 : MinorBoxPowers := ⟨⟨(10982966951081,10984265601248),(10982966951081,10984265601248)⟩,⟨(9077934148319,9079040242422),(9077934148319,9079040242422)⟩,⟨(6501270832607,6504797437947),(6501270832607,6504797437947)⟩,⟨(9989416838459,9989452816620),(9989416838459,9989452816620)⟩,⟨(51853068415108,51873185101908),(51872577229285,51892706085021)⟩⟩
private theorem minor310Cell18Weight6Corner2Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (918901723/5000000000 : ℝ)≤minorWeight p (103/100 : ℝ) (97/100 : ℝ) (65491/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight6Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (103/100:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (65491/75000:ℚ))
  have h0 : (((918901723/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight6Corner2.range
    (RatInterval.point (103/100:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (65491/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight6Corner3 : MinorBoxPowers := ⟨⟨(10982966951081,10984265601248),(10982966951081,10984265601248)⟩,⟨(10982966951081,10984265601248),(10982966951081,10984265601248)⟩,⟨(6501270832607,6504797437947),(6501270832607,6504797437947)⟩,⟨(10717425041618,10719959695273),(10717425041618,10719959695273)⟩,⟨(58271148265979,58295358075451),(58292268683500,58316492248354)⟩⟩
private theorem minor310Cell18Weight6Corner3Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (918901723/5000000000 : ℝ)≤minorWeight p (103/100 : ℝ) (103/100 : ℝ) (65491/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight6Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (103/100:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (65491/75000:ℚ))
  have h0 : (((918901723/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight6Corner3.range
    (RatInterval.point (103/100:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (65491/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell18Weight6 (p x y z : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(59291/75000:ℚ), (65491/75000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (918901723/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(793/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(59291/75000:ℚ), (65491/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell18Weight6Corner0Sound p hp) (minor310Cell18Weight6Corner1Sound p hp) (minor310Cell18Weight6Corner2Sound p hp) (minor310Cell18Weight6Corner3Sound p hp)


private theorem minor310Cell18Weight7First (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(7259/75000:ℚ), (17959/75000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(97/50 : ℝ)^p) (17959/75000 : ℝ) := by
  let v0 : ℝ := (97/50 : ℝ)
  have h0 : (⟨(97/50:ℚ), (97/50:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97/50:ℚ)
  let v2 : ℝ := (17959/75000 : ℝ)
  have h2 : (⟨(17959/75000:ℚ), (17959/75000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17959/75000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(293/250:ℚ), (147/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1043/250:ℚ), (522/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(48088377/80000000000:ℚ), (26842852343/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7259/75000:ℚ) (6011047125,6067459286)) (right:=powerIntervalFromScaled (17959/75000:ℚ) (106759255691,107371409372)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(81828970507287/10000000000000:ℚ), (16409233308987/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (81828970507287,82046166544935)) (right:=powerIntervalFromScaled (97/50:ℚ) (81828970507287,82046166544935)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(20458745388603/2500000000000:ℚ), (82153537954307/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(9591059838177/1000000000000:ℚ), (48306280317133/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(106759255691/10000000000000:ℚ), (26842852343/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17959/75000:ℚ) (106759255691,107371409372)) (right:=powerIntervalFromScaled (17959/75000:ℚ) (106759255691,107371409372)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(222699807371/5000000000000:ℚ), (224191502769/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(11932776922029/1250000000000:ℚ), (24041790254881/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (11932776922029/1250000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell18Weight7Second (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((17959/75000 : ℝ)^p+(97/50 : ℝ)^p) (17959/75000 : ℝ) := by
  let v0 : ℝ := (17959/75000 : ℝ)
  have h0 : (⟨(17959/75000:ℚ), (17959/75000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17959/75000:ℚ)
  let v2 : ℝ := (97/50 : ℝ)
  have h2 : (⟨(97/50:ℚ), (97/50:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97/50:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(293/250:ℚ), (147/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1043/250:ℚ), (522/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(106759255691/10000000000000:ℚ), (26842852343/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17959/75000:ℚ) (106759255691,107371409372)) (right:=powerIntervalFromScaled (17959/75000:ℚ) (106759255691,107371409372)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(81828970507287/10000000000000:ℚ), (16409233308987/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (81828970507287,82046166544935)) (right:=powerIntervalFromScaled (97/50:ℚ) (81828970507287,82046166544935)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(40967864881489/5000000000000:ℚ), (82153537954307/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(9602867528221/1000000000000:ℚ), (48306280317133/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(222699807371/5000000000000:ℚ), (224191502769/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(1493442066823/156250000000:ℚ), (24041790254881/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (1493442066823/156250000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell18Weight7Data : MinorBoxPowers := ⟨⟨(106759255691,107371409372),(106759255691,107371409372)⟩,⟨(106759255691,107371409372),(106759255691,107371409372)⟩,⟨(81828970507287,82046166544935),(81828970507287,82046166544935)⟩,⟨(346678992972,350666080603),(346678992972,350666080603)⟩,⟨(346672294174791,346962113445578),(348228626112711,348520114400275)⟩⟩

private theorem minor310Cell18Weight7 (p x y z : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(7259/75000:ℚ), (17959/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(7259/75000:ℚ), (17959/75000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(97/50 : ℝ)^p) : minorWeight p x y z≤(2528801/2500000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(793/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(7259/75000:ℚ), (17959/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(7259/75000:ℚ), (17959/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(97/50 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell18Weight7First p hp y hy)
  have boundY : minorWeight p (17959/75000 : ℝ) y (97/50 : ℝ)≤minorWeight p (17959/75000 : ℝ) (17959/75000 : ℝ) (97/50 : ℝ) := by
    rw [minorWeight_swap p (17959/75000 : ℝ) y,minorWeight_swap p (17959/75000 : ℝ) (17959/75000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(17959/75000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell18Weight7Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell18Weight7Data) (by decide +kernel) hp
    (RatInterval.point_contains (17959/75000:ℚ)) (RatInterval.point_contains (17959/75000:ℚ)) (RatInterval.point_contains (97/50:ℚ))
  have exactUpper : ((minor310Cell18Weight7Data.range (RatInterval.point (17959/75000:ℚ)) (RatInterval.point (17959/75000:ℚ)) (RatInterval.point (97/50:ℚ))).hi:ℝ)≤
      (((2528801/2500000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell18Weight8First (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(7259/75000 : ℝ)^p) (17959/75000 : ℝ) := by
  let v0 : ℝ := (7259/75000 : ℝ)
  have h0 : (⟨(7259/75000:ℚ), (7259/75000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (7259/75000:ℚ)
  let v2 : ℝ := (17959/75000 : ℝ)
  have h2 : (⟨(17959/75000:ℚ), (17959/75000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17959/75000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(293/250:ℚ), (147/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1043/250:ℚ), (522/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(81828970507287/10000000000000:ℚ), (99275547736857/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (81828970507287,82046166544935)) (right:=powerIntervalFromScaled (103/50:ℚ) (98988974024317,99275547736857)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(48088377/80000000000:ℚ), (3033729643/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7259/75000:ℚ) (6011047125,6067459286)) (right:=powerIntervalFromScaled (7259/75000:ℚ) (6011047125,6067459286)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(20458745388603/2500000000000:ℚ), (99281615196143/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(9591059838177/1000000000000:ℚ), (23351035894133/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(106759255691/10000000000000:ℚ), (26842852343/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17959/75000:ℚ) (106759255691,107371409372)) (right:=powerIntervalFromScaled (17959/75000:ℚ) (106759255691,107371409372)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(222699807371/5000000000000:ℚ), (224191502769/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(11932776922029/1250000000000:ℚ), (116309779855923/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (11932776922029/1250000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell18Weight8Second (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((17959/75000 : ℝ)^p+(7259/75000 : ℝ)^p) (97/50 : ℝ)≤0 := by
  let v0 : ℝ := (17959/75000 : ℝ)
  have h0 : (⟨(17959/75000:ℚ), (17959/75000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17959/75000:ℚ)
  let v2 : ℝ := (7259/75000 : ℝ)
  have h2 : (⟨(7259/75000:ℚ), (7259/75000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (7259/75000:ℚ)
  let v4 : ℝ := (97/50 : ℝ)
  have h4 : (⟨(97/50:ℚ), (97/50:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97/50:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(293/250:ℚ), (147/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1043/250:ℚ), (522/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(106759255691/10000000000000:ℚ), (26842852343/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17959/75000:ℚ) (106759255691,107371409372)) (right:=powerIntervalFromScaled (17959/75000:ℚ) (106759255691,107371409372)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(48088377/80000000000:ℚ), (3033729643/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7259/75000:ℚ) (6011047125,6067459286)) (right:=powerIntervalFromScaled (7259/75000:ℚ) (6011047125,6067459286)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(3524071963/312500000000:ℚ), (56719434329/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(1321667949/100000000000:ℚ), (66702054771/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(81828970507287/10000000000000:ℚ), (16409233308987/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (81828970507287,82046166544935)) (right:=powerIntervalFromScaled (97/50:ℚ) (81828970507287,82046166544935)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(341390464956401/10000000000000:ℚ), (342624791491649/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-342492624696749/10000000000000:ℚ), (-341257060846859/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-341257060846859/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell18Weight8Data : MinorBoxPowers := ⟨⟨(106759255691,107371409372),(106759255691,107371409372)⟩,⟨(81828970507287,82046166544935),(81828970507287,82046166544935)⟩,⟨(6011047125,6067459286),(6011047125,6067459286)⟩,⟨(4058995759280,4071463137603),(4058995759280,4071463137603)⟩,⟨(345955378200735,346244429201989),(347506442813667,347797156424375)⟩⟩

private theorem minor310Cell18Weight8 (p x y z : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(7259/75000:ℚ), (17959/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(7259/75000:ℚ), (17959/75000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(7259/75000 : ℝ)^p) : minorWeight p x y z≤(117687523/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(793/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(7259/75000:ℚ), (17959/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(7259/75000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell18Weight8First p hp y hy)
  have boundY : minorWeight p (17959/75000 : ℝ) y (7259/75000 : ℝ)≤minorWeight p (17959/75000 : ℝ) (97/50 : ℝ) (7259/75000 : ℝ) := by
    rw [minorWeight_swap p (17959/75000 : ℝ) y,minorWeight_swap p (17959/75000 : ℝ) (97/50 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(97/50 : ℝ)) (by norm_num : 0≤(17959/75000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell18Weight8Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell18Weight8Data) (by decide +kernel) hp
    (RatInterval.point_contains (17959/75000:ℚ)) (RatInterval.point_contains (97/50:ℚ)) (RatInterval.point_contains (7259/75000:ℚ))
  have exactUpper : ((minor310Cell18Weight8Data.range (RatInterval.point (17959/75000:ℚ)) (RatInterval.point (97/50:ℚ)) (RatInterval.point (7259/75000:ℚ))).hi:ℝ)≤
      (((117687523/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell18Weight9Corner0 : MinorBoxPowers := ⟨⟨(12276147008601,12279322080578),(12276147008601,12279322080578)⟩,⟨(12276147008601,12279322080578),(12276147008601,12279322080578)⟩,⟨(21314360171595,21334711143556),(21314360171595,21334711143556)⟩,⟨(11636271483561,11642291414288),(11636271483561,11642291414288)⟩,⟨(130152208814246,130230944714993),(130279883180310,130358726440573)⟩⟩
private theorem minor310Cell18Weight9Corner0Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (30645409/400000000 : ℝ)≤minorWeight p (80009/75000 : ℝ) (80009/75000 : ℝ) (95209/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight9Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (80009/75000:ℚ))
    (RatInterval.point_contains (80009/75000:ℚ)) (RatInterval.point_contains (95209/75000:ℚ))
  have h0 : (((30645409/400000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight9Corner0.range
    (RatInterval.point (80009/75000:ℚ)) (RatInterval.point (80009/75000:ℚ))
    (RatInterval.point (95209/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight9Corner1 : MinorBoxPowers := ⟨⟨(12276147008601,12279322080578),(12276147008601,12279322080578)⟩,⟨(21314360171595,21334711143556),(21314360171595,21334711143556)⟩,⟨(21314360171595,21334711143556),(21314360171595,21334711143556)⟩,⟨(14267429728836,14284745900374),(14267429728836,14284745900374)⟩,⟨(176219140364084,176338337329071),(176456458749186,176575872244939)⟩⟩
private theorem minor310Cell18Weight9Corner1Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (30645409/400000000 : ℝ)≤minorWeight p (80009/75000 : ℝ) (95209/75000 : ℝ) (95209/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight9Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (80009/75000:ℚ))
    (RatInterval.point_contains (95209/75000:ℚ)) (RatInterval.point_contains (95209/75000:ℚ))
  have h0 : (((30645409/400000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight9Corner1.range
    (RatInterval.point (80009/75000:ℚ)) (RatInterval.point (95209/75000:ℚ))
    (RatInterval.point (95209/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight9Corner2 : MinorBoxPowers := ⟨⟨(21314360171595,21334711143556),(21314360171595,21334711143556)⟩,⟨(12276147008601,12279322080578),(12276147008601,12279322080578)⟩,⟨(21314360171595,21334711143556),(21314360171595,21334711143556)⟩,⟨(14267429728836,14284745900374),(14267429728836,14284745900374)⟩,⟨(176219140364084,176338337329071),(176456458749186,176575872244939)⟩⟩
private theorem minor310Cell18Weight9Corner2Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (30645409/400000000 : ℝ)≤minorWeight p (95209/75000 : ℝ) (80009/75000 : ℝ) (95209/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight9Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (95209/75000:ℚ))
    (RatInterval.point_contains (80009/75000:ℚ)) (RatInterval.point_contains (95209/75000:ℚ))
  have h0 : (((30645409/400000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight9Corner2.range
    (RatInterval.point (95209/75000:ℚ)) (RatInterval.point (80009/75000:ℚ))
    (RatInterval.point (95209/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight9Corner3 : MinorBoxPowers := ⟨⟨(21314360171595,21334711143556),(21314360171595,21334711143556)⟩,⟨(21314360171595,21334711143556),(21314360171595,21334711143556)⟩,⟨(21314360171595,21334711143556),(21314360171595,21334711143556)⟩,⟨(17493537457841,17526959099118),(17493537457841,17526959099118)⟩,⟨(227800059314667,227967939565828),(228166616629926,228334853541825)⟩⟩
private theorem minor310Cell18Weight9Corner3Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (30645409/400000000 : ℝ)≤minorWeight p (95209/75000 : ℝ) (95209/75000 : ℝ) (95209/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight9Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (95209/75000:ℚ))
    (RatInterval.point_contains (95209/75000:ℚ)) (RatInterval.point_contains (95209/75000:ℚ))
  have h0 : (((30645409/400000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight9Corner3.range
    (RatInterval.point (95209/75000:ℚ)) (RatInterval.point (95209/75000:ℚ))
    (RatInterval.point (95209/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell18Weight9 (p x y z : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(80009/75000:ℚ), (95209/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(80009/75000:ℚ), (95209/75000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(80009/75000:ℚ), (95209/75000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (30645409/400000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(793/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(80009/75000:ℚ), (95209/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell18Weight9Corner0Sound p hp) (minor310Cell18Weight9Corner1Sound p hp) (minor310Cell18Weight9Corner2Sound p hp) (minor310Cell18Weight9Corner3Sound p hp)


private def minor310Cell18Weight10Corner0 : MinorBoxPowers := ⟨⟨(4430241761154,4434786656156),(4430241761154,4434786656156)⟩,⟨(8639541759490,8641133100150),(8639541759490,8641133100150)⟩,⟨(11498385722228,11500410392972),(11498385722228,11500410392972)⟩,⟨(7007516767575,7015997694313),(7007516767575,7015997694313)⟩,⟨(45465005066561,45481234236099),(45490451416946,45506695670685)⟩⟩
private theorem minor310Cell18Weight10Corner0Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (1422132779/10000000000 : ℝ)≤minorWeight p (19347/25000 : ℝ) (191/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight10Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (19347/25000:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((1422132779/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight10Corner0.range
    (RatInterval.point (19347/25000:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight10Corner1 : MinorBoxPowers := ⟨⟨(4430241761154,4434786656156),(4430241761154,4434786656156)⟩,⟨(11498385722228,11500410392972),(11498385722228,11500410392972)⟩,⟨(11498385722228,11500410392972),(11498385722228,11500410392972)⟩,⟨(7790421184772,7797040292987),(7790421184772,7797040292987)⟩,⟨(54729001459739,54750930397980),(54757896690526,54779844020976)⟩⟩
private theorem minor310Cell18Weight10Corner1Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (1422132779/10000000000 : ℝ)≤minorWeight p (19347/25000 : ℝ) (209/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight10Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (19347/25000:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((1422132779/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight10Corner1.range
    (RatInterval.point (19347/25000:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight10Corner2 : MinorBoxPowers := ⟨⟨(6903616736411,6906839231051),(6903616736411,6906839231051)⟩,⟨(8639541759490,8641133100150),(8639541759490,8641133100150)⟩,⟨(11498385722228,11500410392972),(11498385722228,11500410392972)⟩,⟨(8258434823613,8263811578611),(8258434823613,8263811578611)⟩,⟨(53439375327450,53460487092989),(53462145272870,53483271403471)⟩⟩
private theorem minor310Cell18Weight10Corner2Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (1422132779/10000000000 : ℝ)≤minorWeight p (22247/25000 : ℝ) (191/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight10Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (22247/25000:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((1422132779/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight10Corner2.range
    (RatInterval.point (22247/25000:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight10Corner3 : MinorBoxPowers := ⟨⟨(6903616736411,6906839231051),(6903616736411,6906839231051)⟩,⟨(11498385722228,11500410392972),(11498385722228,11500410392972)⟩,⟨(11498385722228,11500410392972),(11498385722228,11500410392972)⟩,⟨(9181096205239,9183764684573),(9181096205239,9183764684573)⟩,⟨(63298363878940,63325897347414),(63324301442095,63351852309609)⟩⟩
private theorem minor310Cell18Weight10Corner3Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (1422132779/10000000000 : ℝ)≤minorWeight p (22247/25000 : ℝ) (209/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight10Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (22247/25000:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((1422132779/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight10Corner3.range
    (RatInterval.point (22247/25000:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell18Weight10 (p x y z : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(19347/25000:ℚ), (22247/25000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1422132779/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(793/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell18Weight10Corner0Sound p hp) (minor310Cell18Weight10Corner1Sound p hp) (minor310Cell18Weight10Corner2Sound p hp) (minor310Cell18Weight10Corner3Sound p hp)


private def minor310Cell18Weight11Corner0 : MinorBoxPowers := ⟨⟨(8639541759490,8641133100150),(8639541759490,8641133100150)⟩,⟨(8639541759490,8641133100150),(8639541759490,8641133100150)⟩,⟨(6903616736411,6906839231051),(6903616736411,6906839231051)⟩,⟨(8973625272293,8976931329555),(8973625272293,8976931329555)⟩,⟨(44269685361889,44285209781637),(44289441650333,44304977656914)⟩⟩
private theorem minor310Cell18Weight11Corner0Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (875022603/5000000000 : ℝ)≤minorWeight p (191/200 : ℝ) (191/200 : ℝ) (22247/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight11Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (191/200:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (22247/25000:ℚ))
  have h0 : (((875022603/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight11Corner0.range
    (RatInterval.point (191/200:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (22247/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight11Corner1 : MinorBoxPowers := ⟨⟨(8639541759490,8641133100150),(8639541759490,8641133100150)⟩,⟨(11498385722228,11500410392972),(11498385722228,11500410392972)⟩,⟨(6903616736411,6906839231051),(6903616736411,6906839231051)⟩,⟨(9976190246016,9976271135416),(9976190246016,9976271135416)⟩,⟨(53439375327450,53460487092989),(53462145272870,53483271403471)⟩⟩
private theorem minor310Cell18Weight11Corner1Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (875022603/5000000000 : ℝ)≤minorWeight p (191/200 : ℝ) (209/200 : ℝ) (22247/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight11Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (191/200:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (22247/25000:ℚ))
  have h0 : (((875022603/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight11Corner1.range
    (RatInterval.point (191/200:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (22247/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight11Corner2 : MinorBoxPowers := ⟨⟨(11498385722228,11500410392972),(11498385722228,11500410392972)⟩,⟨(8639541759490,8641133100150),(8639541759490,8641133100150)⟩,⟨(6903616736411,6906839231051),(6903616736411,6906839231051)⟩,⟨(9976190246016,9976271135416),(9976190246016,9976271135416)⟩,⟨(53439375327450,53460487092989),(53462145272870,53483271403471)⟩⟩
private theorem minor310Cell18Weight11Corner2Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (875022603/5000000000 : ℝ)≤minorWeight p (209/200 : ℝ) (191/200 : ℝ) (22247/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight11Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (209/200:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (22247/25000:ℚ))
  have h0 : (((875022603/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight11Corner2.range
    (RatInterval.point (209/200:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (22247/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight11Corner3 : MinorBoxPowers := ⟨⟨(11498385722228,11500410392972),(11498385722228,11500410392972)⟩,⟨(11498385722228,11500410392972),(11498385722228,11500410392972)⟩,⟨(6903616736411,6906839231051),(6903616736411,6906839231051)⟩,⟨(11086860544385,11090765304411),(11086860544385,11090765304411)⟩,⟨(63298363878940,63325897347414),(63324301442095,63351852309609)⟩⟩
private theorem minor310Cell18Weight11Corner3Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (875022603/5000000000 : ℝ)≤minorWeight p (209/200 : ℝ) (209/200 : ℝ) (22247/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight11Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (209/200:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (22247/25000:ℚ))
  have h0 : (((875022603/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight11Corner3.range
    (RatInterval.point (209/200:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (22247/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell18Weight11 (p x y z : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(19347/25000:ℚ), (22247/25000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (875022603/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(793/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(19347/25000:ℚ), (22247/25000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell18Weight11Corner0Sound p hp) (minor310Cell18Weight11Corner1Sound p hp) (minor310Cell18Weight11Corner2Sound p hp) (minor310Cell18Weight11Corner3Sound p hp)


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private theorem minor310Cell18Weight12First (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(407/6250:ℚ), (3389/12500:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(191/100 : ℝ)^p) (3389/12500 : ℝ) := by
  let v0 : ℝ := (191/100 : ℝ)
  have h0 : (⟨(191/100:ℚ), (191/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (191/100:ℚ)
  let v2 : ℝ := (3389/12500 : ℝ)
  have h2 : (⟨(3389/12500:ℚ), (3389/12500:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3389/12500:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(293/250:ℚ), (147/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1043/250:ℚ), (522/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(426871261/2500000000000:ℚ), (159216640173/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (407/6250:ℚ) (1707485044,1726243481)) (right:=powerIntervalFromScaled (3389/12500:ℚ) (158387571986,159216640173)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(77882133653049/10000000000000:ℚ), (15616797180717/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (77882133653049,78083985903585)) (right:=powerIntervalFromScaled (191/100:ℚ) (77882133653049,78083985903585)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(77883841138093/10000000000000:ℚ), (39121601271879/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(22819965453461/2500000000000:ℚ), (4600700309573/500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(79193785993/5000000000000:ℚ), (159216640173/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3389/12500:ℚ) (158387571986,159216640173)) (right:=powerIntervalFromScaled (3389/12500:ℚ) (158387571986,159216640173)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(26431718013/400000000000:ℚ), (664888689363/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(90614973124481/10000000000000:ℚ), (18270642648227/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (90614973124481/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell18Weight12Second (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((3389/12500 : ℝ)^p+(191/100 : ℝ)^p) (3389/12500 : ℝ) := by
  let v0 : ℝ := (3389/12500 : ℝ)
  have h0 : (⟨(3389/12500:ℚ), (3389/12500:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3389/12500:ℚ)
  let v2 : ℝ := (191/100 : ℝ)
  have h2 : (⟨(191/100:ℚ), (191/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (191/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(293/250:ℚ), (147/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1043/250:ℚ), (522/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(79193785993/5000000000000:ℚ), (159216640173/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3389/12500:ℚ) (158387571986,159216640173)) (right:=powerIntervalFromScaled (3389/12500:ℚ) (158387571986,159216640173)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(77882133653049/10000000000000:ℚ), (15616797180717/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (77882133653049,78083985903585)) (right:=powerIntervalFromScaled (191/100:ℚ) (77882133653049,78083985903585)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(15608104245007/2000000000000:ℚ), (39121601271879/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(91463490875741/10000000000000:ℚ), (4600700309573/500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(26431718013/400000000000:ℚ), (664888689363/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(45399301093189/5000000000000:ℚ), (18270642648227/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (45399301093189/5000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell18Weight12Data : MinorBoxPowers := ⟨⟨(158387571986,159216640173),(158387571986,159216640173)⟩,⟨(158387571986,159216640173),(158387571986,159216640173)⟩,⟨(77882133653049,78083985903585),(77882133653049,78083985903585)⟩,⟨(464297108807,469170488837),(464297108807,469170488837)⟩,⟨(319751259918948,320012476450471),(321154455166344,321417149712691)⟩⟩

private theorem minor310Cell18Weight12 (p x y z : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(407/6250:ℚ), (3389/12500:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(407/6250:ℚ), (3389/12500:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(191/100 : ℝ)^p) : minorWeight p x y z≤(1834123/1250000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(793/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(407/6250:ℚ), (3389/12500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(407/6250:ℚ), (3389/12500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(191/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell18Weight12First p hp y hy)
  have boundY : minorWeight p (3389/12500 : ℝ) y (191/100 : ℝ)≤minorWeight p (3389/12500 : ℝ) (3389/12500 : ℝ) (191/100 : ℝ) := by
    rw [minorWeight_swap p (3389/12500 : ℝ) y,minorWeight_swap p (3389/12500 : ℝ) (3389/12500 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(3389/12500 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell18Weight12Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell18Weight12Data) (by decide +kernel) hp
    (RatInterval.point_contains (3389/12500:ℚ)) (RatInterval.point_contains (3389/12500:ℚ)) (RatInterval.point_contains (191/100:ℚ))
  have exactUpper : ((minor310Cell18Weight12Data.range (RatInterval.point (3389/12500:ℚ)) (RatInterval.point (3389/12500:ℚ)) (RatInterval.point (191/100:ℚ))).hi:ℝ)≤
      (((1834123/1250000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell18Weight13First (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(407/6250 : ℝ)^p) (3389/12500 : ℝ) := by
  let v0 : ℝ := (407/6250 : ℝ)
  have h0 : (⟨(407/6250:ℚ), (407/6250:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (407/6250:ℚ)
  let v2 : ℝ := (3389/12500 : ℝ)
  have h2 : (⟨(3389/12500:ℚ), (3389/12500:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3389/12500:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(293/250:ℚ), (147/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1043/250:ℚ), (522/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(77882133653049/10000000000000:ℚ), (4157618114519/400000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (77882133653049,78083985903585)) (right:=powerIntervalFromScaled (209/100:ℚ) (103634419610733,103940452862975)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(426871261/2500000000000:ℚ), (1726243481/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (407/6250:ℚ) (1707485044,1726243481)) (right:=powerIntervalFromScaled (407/6250:ℚ) (1707485044,1726243481)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(77883841138093/10000000000000:ℚ), (12992772388307/1250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(22819965453461/2500000000000:ℚ), (122236002629193/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(79193785993/5000000000000:ℚ), (159216640173/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3389/12500:ℚ) (158387571986,159216640173)) (right:=powerIntervalFromScaled (3389/12500:ℚ) (158387571986,159216640173)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(26431718013/400000000000:ℚ), (664888689363/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(90614973124481/10000000000000:ℚ), (30393802419717/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (90614973124481/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell18Weight13Second (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((3389/12500 : ℝ)^p+(407/6250 : ℝ)^p) (191/100 : ℝ)≤0 := by
  let v0 : ℝ := (3389/12500 : ℝ)
  have h0 : (⟨(3389/12500:ℚ), (3389/12500:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3389/12500:ℚ)
  let v2 : ℝ := (407/6250 : ℝ)
  have h2 : (⟨(407/6250:ℚ), (407/6250:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (407/6250:ℚ)
  let v4 : ℝ := (191/100 : ℝ)
  have h4 : (⟨(191/100:ℚ), (191/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (191/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(293/250:ℚ), (147/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1043/250:ℚ), (522/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(79193785993/5000000000000:ℚ), (159216640173/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3389/12500:ℚ) (158387571986,159216640173)) (right:=powerIntervalFromScaled (3389/12500:ℚ) (158387571986,159216640173)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(426871261/2500000000000:ℚ), (1726243481/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (407/6250:ℚ) (1707485044,1726243481)) (right:=powerIntervalFromScaled (407/6250:ℚ) (1707485044,1726243481)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(16009505703/1000000000000:ℚ), (80471441827/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(187631406839/10000000000000:ℚ), (94634415589/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(77882133653049/10000000000000:ℚ), (15616797180717/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (77882133653049,78083985903585)) (right:=powerIntervalFromScaled (191/100:ℚ) (77882133653049,78083985903585)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(8123106540013/250000000000:ℚ), (326078725133371/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-81472773431633/2500000000000:ℚ), (-162367496384671/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-162367496384671/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell18Weight13Data : MinorBoxPowers := ⟨⟨(158387571986,159216640173),(158387571986,159216640173)⟩,⟨(77882133653049,78083985903585),(77882133653049,78083985903585)⟩,⟨(1707485044,1726243481),(1707485044,1726243481)⟩,⟨(4612041744638,4624198301459),(4612041744638,4624198301459)⟩,⟨(318672659548726,318932740955187),(320068347223288,320329897622658)⟩⟩

private theorem minor310Cell18Weight13 (p x y z : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(407/6250:ℚ), (3389/12500:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(407/6250:ℚ), (3389/12500:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(407/6250 : ℝ)^p) : minorWeight p x y z≤(145108097/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(793/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(407/6250:ℚ), (3389/12500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(407/6250 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell18Weight13First p hp y hy)
  have boundY : minorWeight p (3389/12500 : ℝ) y (407/6250 : ℝ)≤minorWeight p (3389/12500 : ℝ) (191/100 : ℝ) (407/6250 : ℝ) := by
    rw [minorWeight_swap p (3389/12500 : ℝ) y,minorWeight_swap p (3389/12500 : ℝ) (191/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(191/100 : ℝ)) (by norm_num : 0≤(3389/12500 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell18Weight13Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell18Weight13Data) (by decide +kernel) hp
    (RatInterval.point_contains (3389/12500:ℚ)) (RatInterval.point_contains (191/100:ℚ)) (RatInterval.point_contains (407/6250:ℚ))
  have exactUpper : ((minor310Cell18Weight13Data.range (RatInterval.point (3389/12500:ℚ)) (RatInterval.point (191/100:ℚ)) (RatInterval.point (407/6250:ℚ))).hi:ℝ)≤
      (((145108097/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell18Weight14Corner0 : MinorBoxPowers := ⟨⟨(10652261119367,10653109936748),(10652261119367,10653109936748)⟩,⟨(10652261119367,10653109936748),(10652261119367,10653109936748)⟩,⟨(23900406661013,23926681714230),(23900406661013,23926681714230)⟩,⟨(10478003969862,10479673900053),(10478003969862,10479673900053)⟩,⟨(127004375582352,127080473932097),(127136807405547,127213016351472)⟩⟩
private theorem minor310Cell18Weight14Corner0Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (687295903/10000000000 : ℝ)≤minorWeight p (25503/25000 : ℝ) (25503/25000 : ℝ) (32903/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight14Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (25503/25000:ℚ))
    (RatInterval.point_contains (25503/25000:ℚ)) (RatInterval.point_contains (32903/25000:ℚ))
  have h0 : (((687295903/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight14Corner0.range
    (RatInterval.point (25503/25000:ℚ)) (RatInterval.point (25503/25000:ℚ))
    (RatInterval.point (32903/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight14Corner1 : MinorBoxPowers := ⟨⟨(10652261119367,10653109936748),(10652261119367,10653109936748)⟩,⟨(23900406661013,23926681714230),(23900406661013,23926681714230)⟩,⟨(23900406661013,23926681714230),(23900406661013,23926681714230)⟩,⟨(14123866118574,14140519961077),(14123866118574,14140519961077)⟩,⟨(195826819447651,195964151746384),(196128304917466,196265919803401)⟩⟩
private theorem minor310Cell18Weight14Corner1Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (687295903/10000000000 : ℝ)≤minorWeight p (25503/25000 : ℝ) (32903/25000 : ℝ) (32903/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight14Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (25503/25000:ℚ))
    (RatInterval.point_contains (32903/25000:ℚ)) (RatInterval.point_contains (32903/25000:ℚ))
  have h0 : (((687295903/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight14Corner1.range
    (RatInterval.point (25503/25000:ℚ)) (RatInterval.point (32903/25000:ℚ))
    (RatInterval.point (32903/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight14Corner2 : MinorBoxPowers := ⟨⟨(23900406661013,23926681714230),(23900406661013,23926681714230)⟩,⟨(10652261119367,10653109936748),(10652261119367,10653109936748)⟩,⟨(23900406661013,23926681714230),(23900406661013,23926681714230)⟩,⟨(14123866118574,14140519961077),(14123866118574,14140519961077)⟩,⟨(195826819447651,195964151746384),(196128304917466,196265919803401)⟩⟩
private theorem minor310Cell18Weight14Corner2Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (687295903/10000000000 : ℝ)≤minorWeight p (32903/25000 : ℝ) (25503/25000 : ℝ) (32903/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight14Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (32903/25000:ℚ))
    (RatInterval.point_contains (25503/25000:ℚ)) (RatInterval.point_contains (32903/25000:ℚ))
  have h0 : (((687295903/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight14Corner2.range
    (RatInterval.point (32903/25000:ℚ)) (RatInterval.point (25503/25000:ℚ))
    (RatInterval.point (32903/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight14Corner3 : MinorBoxPowers := ⟨⟨(23900406661013,23926681714230),(23900406661013,23926681714230)⟩,⟨(23900406661013,23926681714230),(23900406661013,23926681714230)⟩,⟨(23900406661013,23926681714230),(23900406661013,23926681714230)⟩,⟨(19038320152311,19080202941104),(19038320152311,19080202941104)⟩,⟨(276274667403356,276490842875719),(276786556716476,277003253570296)⟩⟩
private theorem minor310Cell18Weight14Corner3Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (687295903/10000000000 : ℝ)≤minorWeight p (32903/25000 : ℝ) (32903/25000 : ℝ) (32903/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight14Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (32903/25000:ℚ))
    (RatInterval.point_contains (32903/25000:ℚ)) (RatInterval.point_contains (32903/25000:ℚ))
  have h0 : (((687295903/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight14Corner3.range
    (RatInterval.point (32903/25000:ℚ)) (RatInterval.point (32903/25000:ℚ))
    (RatInterval.point (32903/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell18Weight14 (p x y z : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(25503/25000:ℚ), (32903/25000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(25503/25000:ℚ), (32903/25000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(25503/25000:ℚ), (32903/25000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (687295903/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(793/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(25503/25000:ℚ), (32903/25000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell18Weight14Corner0Sound p hp) (minor310Cell18Weight14Corner1Sound p hp) (minor310Cell18Weight14Corner2Sound p hp) (minor310Cell18Weight14Corner3Sound p hp)


private def minor310Cell18Weight15Corner0 : MinorBoxPowers := ⟨⟨(4134254142741,4138855815645),(4134254142741,4138855815645)⟩,⟨(8215879539197,8217913234315),(8215879539197,8217913234315)⟩,⟨(12030126791774,12032931047978),(12030126791774,12032931047978)⟩,⟨(6704386160083,6713509943065),(6704386160083,6713509943065)⟩,⟨(44880692658413,44896576384445),(44909972367047,44925873360641)⟩⟩
private theorem minor310Cell18Weight15Corner0Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (672722283/5000000000 : ℝ)≤minorWeight p (56791/75000 : ℝ) (47/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight15Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (56791/75000:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((672722283/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight15Corner0.range
    (RatInterval.point (56791/75000:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight15Corner1 : MinorBoxPowers := ⟨⟨(4134254142741,4138855815645),(4134254142741,4138855815645)⟩,⟨(12030126791774,12032931047978),(12030126791774,12032931047978)⟩,⟨(12030126791774,12032931047978),(12030126791774,12032931047978)⟩,⟨(7721832247932,7728625546279),(7721832247932,7728625546279)⟩,⟨(57333814498682,57357415665580),(57368798304699,57392422123208)⟩⟩
private theorem minor310Cell18Weight15Corner1Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (672722283/5000000000 : ℝ)≤minorWeight p (56791/75000 : ℝ) (53/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight15Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (56791/75000:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((672722283/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight15Corner1.range
    (RatInterval.point (56791/75000:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight15Corner2 : MinorBoxPowers := ⟨⟨(7322698702841,7325573067847),(7322698702841,7325573067847)⟩,⟨(8215879539197,8217913234315),(8215879539197,8217913234315)⟩,⟨(12030126791774,12032931047978),(12030126791774,12032931047978)⟩,⟨(8284936617932,8290240282319),(8284936617932,8290240282319)⟩,⟨(55206183556940,55228416687558),(55232204980743,55254454727452)⟩⟩
private theorem minor310Cell18Weight15Corner2Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (672722283/5000000000 : ℝ)≤minorWeight p (67991/75000 : ℝ) (47/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight15Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (67991/75000:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((672722283/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight15Corner2.range
    (RatInterval.point (67991/75000:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight15Corner3 : MinorBoxPowers := ⟨⟨(7322698702841,7325573067847),(7322698702841,7325573067847)⟩,⟨(12030126791774,12032931047978),(12030126791774,12032931047978)⟩,⟨(12030126791774,12032931047978),(12030126791774,12032931047978)⟩,⟨(9542244318998,9543765239658),(9542244318998,9543765239658)⟩,⟨(68675312744213,68706505230982),(68706589629650,68737803698652)⟩⟩
private theorem minor310Cell18Weight15Corner3Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (672722283/5000000000 : ℝ)≤minorWeight p (67991/75000 : ℝ) (53/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight15Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (67991/75000:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((672722283/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight15Corner3.range
    (RatInterval.point (67991/75000:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell18Weight15 (p x y z : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(56791/75000:ℚ), (67991/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (672722283/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(793/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell18Weight15Corner0Sound p hp) (minor310Cell18Weight15Corner1Sound p hp) (minor310Cell18Weight15Corner2Sound p hp) (minor310Cell18Weight15Corner3Sound p hp)


private def minor310Cell18Weight16Corner0 : MinorBoxPowers := ⟨⟨(8215879539197,8217913234315),(8215879539197,8217913234315)⟩,⟨(8215879539197,8217913234315),(8215879539197,8217913234315)⟩,⟨(7322698702841,7325573067847),(7322698702841,7325573067847)⟩,⟨(8645631318242,8649911993057),(8645631318242,8649911993057)⟩,⟨(42956945756166,42971704974287),(42978096920986,42992868393994)⟩⟩
private theorem minor310Cell18Weight16Corner0Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (416928233/2500000000 : ℝ)≤minorWeight p (47/50 : ℝ) (47/50 : ℝ) (67991/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight16Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (47/50:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (67991/75000:ℚ))
  have h0 : (((416928233/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight16Corner0.range
    (RatInterval.point (47/50:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (67991/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight16Corner1 : MinorBoxPowers := ⟨⟨(8215879539197,8217913234315),(8215879539197,8217913234315)⟩,⟨(12030126791774,12032931047978),(12030126791774,12032931047978)⟩,⟨(7322698702841,7325573067847),(7322698702841,7325573067847)⟩,⟨(9957677425327,9957821075645),(9957677425327,9957821075645)⟩,⟨(55206183556940,55228416687558),(55232204980743,55254454727452)⟩⟩
private theorem minor310Cell18Weight16Corner1Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (416928233/2500000000 : ℝ)≤minorWeight p (47/50 : ℝ) (53/50 : ℝ) (67991/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight16Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (47/50:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (67991/75000:ℚ))
  have h0 : (((416928233/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight16Corner1.range
    (RatInterval.point (47/50:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (67991/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight16Corner2 : MinorBoxPowers := ⟨⟨(12030126791774,12032931047978),(12030126791774,12032931047978)⟩,⟨(8215879539197,8217913234315),(8215879539197,8217913234315)⟩,⟨(7322698702841,7325573067847),(7322698702841,7325573067847)⟩,⟨(9957677425327,9957821075645),(9957677425327,9957821075645)⟩,⟨(55206183556940,55228416687558),(55232204980743,55254454727452)⟩⟩
private theorem minor310Cell18Weight16Corner2Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (416928233/2500000000 : ℝ)≤minorWeight p (53/50 : ℝ) (47/50 : ℝ) (67991/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight16Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (53/50:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (67991/75000:ℚ))
  have h0 : (((416928233/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight16Corner2.range
    (RatInterval.point (53/50:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (67991/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight16Corner3 : MinorBoxPowers := ⟨⟨(12030126791774,12032931047978),(12030126791774,12032931047978)⟩,⟨(12030126791774,12032931047978),(12030126791774,12032931047978)⟩,⟨(7322698702841,7325573067847),(7322698702841,7325573067847)⟩,⟨(11463492420978,11468837388159),(11463492420978,11468837388159)⟩,⟨(68675312744213,68706505230982),(68706589629650,68737803698652)⟩⟩
private theorem minor310Cell18Weight16Corner3Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (416928233/2500000000 : ℝ)≤minorWeight p (53/50 : ℝ) (53/50 : ℝ) (67991/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight16Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (53/50:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (67991/75000:ℚ))
  have h0 : (((416928233/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight16Corner3.range
    (RatInterval.point (53/50:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (67991/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell18Weight16 (p x y z : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(56791/75000:ℚ), (67991/75000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (416928233/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(793/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(56791/75000:ℚ), (67991/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell18Weight16Corner0Sound p hp) (minor310Cell18Weight16Corner1Sound p hp) (minor310Cell18Weight16Corner2Sound p hp) (minor310Cell18Weight16Corner3Sound p hp)


private theorem minor310Cell18Weight17First (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(2509/75000:ℚ), (22709/75000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(47/25 : ℝ)^p) (22709/75000 : ℝ) := by
  let v0 : ℝ := (47/25 : ℝ)
  have h0 : (⟨(47/25:ℚ), (47/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47/25:ℚ)
  let v2 : ℝ := (22709/75000 : ℝ)
  have h2 : (⟨(22709/75000:ℚ), (22709/75000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (22709/75000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(293/250:ℚ), (147/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1043/250:ℚ), (522/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(205882543/10000000000000:ℚ), (226029831471/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2509/75000:ℚ) (205882543,208699675)) (right:=powerIntervalFromScaled (22709/75000:ℚ) (224952232810,226029831471)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(14813534508639/2000000000000:ℚ), (18563734049307/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (74067672543195,74254936197228)) (right:=powerIntervalFromScaled (47/25:ℚ) (74067672543195,74254936197228)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(37033939212869/5000000000000:ℚ), (74480966028699/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(21701888378741/2500000000000:ℚ), (87589616049751/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(22495223281/1000000000000:ℚ), (226029831471/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (22709/75000:ℚ) (224952232810,226029831471)) (right:=powerIntervalFromScaled (22709/75000:ℚ) (224952232810,226029831471)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(938500715283/10000000000000:ℚ), (943900576223/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(85863652938741/10000000000000:ℚ), (21662778833617/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (85863652938741/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell18Weight17Second (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((22709/75000 : ℝ)^p+(47/25 : ℝ)^p) (22709/75000 : ℝ) := by
  let v0 : ℝ := (22709/75000 : ℝ)
  have h0 : (⟨(22709/75000:ℚ), (22709/75000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (22709/75000:ℚ)
  let v2 : ℝ := (47/25 : ℝ)
  have h2 : (⟨(47/25:ℚ), (47/25:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47/25:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(293/250:ℚ), (147/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1043/250:ℚ), (522/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(22495223281/1000000000000:ℚ), (226029831471/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (22709/75000:ℚ) (224952232810,226029831471)) (right:=powerIntervalFromScaled (22709/75000:ℚ) (224952232810,226029831471)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(14813534508639/2000000000000:ℚ), (18563734049307/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (74067672543195,74254936197228)) (right:=powerIntervalFromScaled (47/25:ℚ) (74067672543195,74254936197228)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(14858524955201/2000000000000:ℚ), (74480966028699/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(87070956237477/10000000000000:ℚ), (87589616049751/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(938500715283/10000000000000:ℚ), (943900576223/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(43063527830627/5000000000000:ℚ), (21662778833617/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (43063527830627/5000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell18Weight17Data : MinorBoxPowers := ⟨⟨(224952232810,226029831471),(224952232810,226029831471)⟩,⟨(224952232810,226029831471),(224952232810,226029831471)⟩,⟨(74067672543195,74254936197228),(74067672543195,74254936197228)⟩,⟨(602051480560,607833363903),(602051480560,607833363903)⟩,⟨(294802025020879,295037210752115),(296065614209380,296302106672273)⟩⟩

private theorem minor310Cell18Weight17 (p x y z : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(2509/75000:ℚ), (22709/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(2509/75000:ℚ), (22709/75000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(47/25 : ℝ)^p) : minorWeight p x y z≤(10309179/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(793/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(2509/75000:ℚ), (22709/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(2509/75000:ℚ), (22709/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(47/25 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell18Weight17First p hp y hy)
  have boundY : minorWeight p (22709/75000 : ℝ) y (47/25 : ℝ)≤minorWeight p (22709/75000 : ℝ) (22709/75000 : ℝ) (47/25 : ℝ) := by
    rw [minorWeight_swap p (22709/75000 : ℝ) y,minorWeight_swap p (22709/75000 : ℝ) (22709/75000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(22709/75000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell18Weight17Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell18Weight17Data) (by decide +kernel) hp
    (RatInterval.point_contains (22709/75000:ℚ)) (RatInterval.point_contains (22709/75000:ℚ)) (RatInterval.point_contains (47/25:ℚ))
  have exactUpper : ((minor310Cell18Weight17Data.range (RatInterval.point (22709/75000:ℚ)) (RatInterval.point (22709/75000:ℚ)) (RatInterval.point (47/25:ℚ))).hi:ℝ)≤
      (((10309179/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell18Weight18First (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(2509/75000 : ℝ)^p) (22709/75000 : ℝ) := by
  let v0 : ℝ := (2509/75000 : ℝ)
  have h0 : (⟨(2509/75000:ℚ), (2509/75000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2509/75000:ℚ)
  let v2 : ℝ := (22709/75000 : ℝ)
  have h2 : (⟨(22709/75000:ℚ), (22709/75000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (22709/75000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(293/250:ℚ), (147/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1043/250:ℚ), (522/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(14813534508639/2000000000000:ℚ), (4350134507061/400000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (74067672543195,74254936197228)) (right:=powerIntervalFromScaled (53/25:ℚ) (108426977318999,108753362676525)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(205882543/10000000000000:ℚ), (8347987/400000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2509/75000:ℚ) (205882543,208699675)) (right:=powerIntervalFromScaled (2509/75000:ℚ) (205882543,208699675)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(37033939212869/5000000000000:ℚ), (543767856881/50000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(21701888378741/2500000000000:ℚ), (31973549984603/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(22495223281/1000000000000:ℚ), (226029831471/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (22709/75000:ℚ) (224952232810,226029831471)) (right:=powerIntervalFromScaled (22709/75000:ℚ) (224952232810,226029831471)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(938500715283/10000000000000:ℚ), (943900576223/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(85863652938741/10000000000000:ℚ), (126955699223129/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (85863652938741/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell18Weight18Second (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((22709/75000 : ℝ)^p+(2509/75000 : ℝ)^p) (47/25 : ℝ)≤0 := by
  let v0 : ℝ := (22709/75000 : ℝ)
  have h0 : (⟨(22709/75000:ℚ), (22709/75000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (22709/75000:ℚ)
  let v2 : ℝ := (2509/75000 : ℝ)
  have h2 : (⟨(2509/75000:ℚ), (2509/75000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2509/75000:ℚ)
  let v4 : ℝ := (47/25 : ℝ)
  have h4 : (⟨(47/25:ℚ), (47/25:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47/25:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(293/250:ℚ), (147/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1043/250:ℚ), (522/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(22495223281/1000000000000:ℚ), (226029831471/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (22709/75000:ℚ) (224952232810,226029831471)) (right:=powerIntervalFromScaled (22709/75000:ℚ) (224952232810,226029831471)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(205882543/10000000000000:ℚ), (8347987/400000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2509/75000:ℚ) (205882543,208699675)) (right:=powerIntervalFromScaled (2509/75000:ℚ) (205882543,208699675)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(225158115353/10000000000000:ℚ), (113119265573/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(263885311193/10000000000000:ℚ), (66514128157/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(14813534508639/2000000000000:ℚ), (18563734049307/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (74067672543195,74254936197228)) (right:=powerIntervalFromScaled (47/25:ℚ) (74067672543195,74254936197228)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(309010329850209/10000000000000:ℚ), (2480708908477/80000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-19364045515527/625000000000:ℚ), (-308744273337581/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-308744273337581/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell18Weight18Data : MinorBoxPowers := ⟨⟨(224952232810,226029831471),(224952232810,226029831471)⟩,⟨(74067672543195,74254936197228),(74067672543195,74254936197228)⟩,⟨(205882543,208699675),(205882543,208699675)⟩,⟨(5154973595492,5166605081107),(5154973595492,5166605081107)⟩,⟨(293305621122378,293539261011306),(294559441690747,294794376702208)⟩⟩

private theorem minor310Cell18Weight18 (p x y z : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(2509/75000:ℚ), (22709/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(2509/75000:ℚ), (22709/75000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(2509/75000 : ℝ)^p) : minorWeight p x y z≤(88075453/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(793/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(2509/75000:ℚ), (22709/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(2509/75000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell18Weight18First p hp y hy)
  have boundY : minorWeight p (22709/75000 : ℝ) y (2509/75000 : ℝ)≤minorWeight p (22709/75000 : ℝ) (47/25 : ℝ) (2509/75000 : ℝ) := by
    rw [minorWeight_swap p (22709/75000 : ℝ) y,minorWeight_swap p (22709/75000 : ℝ) (47/25 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(47/25 : ℝ)) (by norm_num : 0≤(22709/75000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell18Weight18Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell18Weight18Data) (by decide +kernel) hp
    (RatInterval.point_contains (22709/75000:ℚ)) (RatInterval.point_contains (47/25:ℚ)) (RatInterval.point_contains (2509/75000:ℚ))
  have exactUpper : ((minor310Cell18Weight18Data.range (RatInterval.point (22709/75000:ℚ)) (RatInterval.point (47/25:ℚ)) (RatInterval.point (2509/75000:ℚ))).hi:ℝ)≤
      (((88075453/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell18Weight19Corner0 : MinorBoxPowers := ⟨⟨(9180976458447,9181964582715),(9180976458447,9181964582715)⟩,⟨(9180976458447,9181964582715),(9180976458447,9181964582715)⟩,⟨(26693481608334,26726551983507),(26693481608334,26726551983507)⟩,⟨(9386792145133,9388812805196),(9386792145133,9388812805196)⟩,⟨(126297571837095,126373080474067),(126463127068740,126538773751147)⟩⟩
private theorem minor310Cell18Weight19Corner0Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (386817/6250000 : ℝ)≤minorWeight p (73009/75000 : ℝ) (73009/75000 : ℝ) (102209/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight19Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (73009/75000:ℚ))
    (RatInterval.point_contains (73009/75000:ℚ)) (RatInterval.point_contains (102209/75000:ℚ))
  have h0 : (((386817/6250000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight19Corner0.range
    (RatInterval.point (73009/75000:ℚ)) (RatInterval.point (73009/75000:ℚ))
    (RatInterval.point (102209/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight19Corner1 : MinorBoxPowers := ⟨⟨(9180976458447,9181964582715),(9180976458447,9181964582715)⟩,⟨(26693481608334,26726551983507),(26693481608334,26726551983507)⟩,⟨(26693481608334,26726551983507),(26693481608334,26726551983507)⟩,⟨(13926911330684,13942664675442),(13926911330684,13942664675442)⟩,⟨(219607418977446,219767364510892),(220004516586551,220164845074723)⟩⟩
private theorem minor310Cell18Weight19Corner1Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (386817/6250000 : ℝ)≤minorWeight p (73009/75000 : ℝ) (102209/75000 : ℝ) (102209/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight19Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (73009/75000:ℚ))
    (RatInterval.point_contains (102209/75000:ℚ)) (RatInterval.point_contains (102209/75000:ℚ))
  have h0 : (((386817/6250000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight19Corner1.range
    (RatInterval.point (73009/75000:ℚ)) (RatInterval.point (102209/75000:ℚ))
    (RatInterval.point (102209/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight19Corner2 : MinorBoxPowers := ⟨⟨(26693481608334,26726551983507),(26693481608334,26726551983507)⟩,⟨(9180976458447,9181964582715),(9180976458447,9181964582715)⟩,⟨(26693481608334,26726551983507),(26693481608334,26726551983507)⟩,⟨(13926911330684,13942664675442),(13926911330684,13942664675442)⟩,⟨(219607418977446,219767364510892),(220004516586551,220164845074723)⟩⟩
private theorem minor310Cell18Weight19Corner2Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (386817/6250000 : ℝ)≤minorWeight p (102209/75000 : ℝ) (73009/75000 : ℝ) (102209/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight19Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (102209/75000:ℚ))
    (RatInterval.point_contains (73009/75000:ℚ)) (RatInterval.point_contains (102209/75000:ℚ))
  have h0 : (((386817/6250000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight19Corner2.range
    (RatInterval.point (102209/75000:ℚ)) (RatInterval.point (73009/75000:ℚ))
    (RatInterval.point (102209/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight19Corner3 : MinorBoxPowers := ⟨⟨(26693481608334,26726551983507),(26693481608334,26726551983507)⟩,⟨(26693481608334,26726551983507),(26693481608334,26726551983507)⟩,⟨(26693481608334,26726551983507),(26693481608334,26726551983507)⟩,⟨(20658507442542,20709726522769),(20658507442542,20709726522769)⟩,⟨(332819329322716,333094366129877),(333514289404055,333790064606557)⟩⟩
private theorem minor310Cell18Weight19Corner3Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (386817/6250000 : ℝ)≤minorWeight p (102209/75000 : ℝ) (102209/75000 : ℝ) (102209/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight19Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (102209/75000:ℚ))
    (RatInterval.point_contains (102209/75000:ℚ)) (RatInterval.point_contains (102209/75000:ℚ))
  have h0 : (((386817/6250000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight19Corner3.range
    (RatInterval.point (102209/75000:ℚ)) (RatInterval.point (102209/75000:ℚ))
    (RatInterval.point (102209/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell18Weight19 (p x y z : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(73009/75000:ℚ), (102209/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(73009/75000:ℚ), (102209/75000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(73009/75000:ℚ), (102209/75000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (386817/6250000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(793/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(73009/75000:ℚ), (102209/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell18Weight19Corner0Sound p hp) (minor310Cell18Weight19Corner1Sound p hp) (minor310Cell18Weight19Corner2Sound p hp) (minor310Cell18Weight19Corner3Sound p hp)


private def minor310Cell18Weight20Corner0 : MinorBoxPowers := ⟨⟨(3852108598693,3856739559575),(3852108598693,3856739559575)⟩,⟨(7806675783177,7809110644723),(7806675783177,7809110644723)⟩,⟨(12578465085220,12582104343251),(12578465085220,12582104343251)⟩,⟨(6408794368047,6418500219928),(6408794368047,6418500219928)⟩,⟨(44438052986444,44453676218387),(44471124994206,44486767653262)⟩⟩
private theorem minor310Cell18Weight20Corner0Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (634989977/5000000000 : ℝ)≤minorWeight p (55541/75000 : ℝ) (37/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight20Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (55541/75000:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((634989977/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight20Corner0.range
    (RatInterval.point (55541/75000:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight20Corner1 : MinorBoxPowers := ⟨⟨(3852108598693,3856739559575),(3852108598693,3856739559575)⟩,⟨(12578465085220,12582104343251),(12578465085220,12582104343251)⟩,⟨(12578465085220,12582104343251),(12578465085220,12582104343251)⟩,⟨(7647685384356,7654664662247),(7647685384356,7654664662247)⟩,⟨(60151866073875,60177307765349),(60193476557352,60218945662379)⟩⟩
private theorem minor310Cell18Weight20Corner1Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (634989977/5000000000 : ℝ)≤minorWeight p (55541/75000 : ℝ) (43/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight20Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (55541/75000:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((634989977/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight20Corner1.range
    (RatInterval.point (55541/75000:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight20Corner2 : MinorBoxPowers := ⟨⟨(7758885951742,7761365930935),(7758885951742,7761365930935)⟩,⟨(7806675783177,7809110644723),(7806675783177,7809110644723)⟩,⟨(12578465085220,12582104343251),(12578465085220,12582104343251)⟩,⟨(8305731925019,8310978035611),(8305731925019,8310978035611)⟩,⟨(57160976041888,57184465371805),(57190248966903,57213757229521)⟩⟩
private theorem minor310Cell18Weight20Corner2Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (634989977/5000000000 : ℝ)≤minorWeight p (69241/75000 : ℝ) (37/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight20Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (69241/75000:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((634989977/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight20Corner2.range
    (RatInterval.point (69241/75000:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight20Corner3 : MinorBoxPowers := ⟨⟨(7758885951742,7761365930935),(7758885951742,7761365930935)⟩,⟨(12578465085220,12582104343251),(12578465085220,12582104343251)⟩,⟨(12578465085220,12582104343251),(12578465085220,12582104343251)⟩,⟨(9911322005592,9911622294626),(9911322005592,9911622294626)⟩,⟨(74420578585869,74455790374037),(74457753384000,74492991528766)⟩⟩
private theorem minor310Cell18Weight20Corner3Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (634989977/5000000000 : ℝ)≤minorWeight p (69241/75000 : ℝ) (43/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight20Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (69241/75000:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((634989977/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight20Corner3.range
    (RatInterval.point (69241/75000:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell18Weight20 (p x y z : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(55541/75000:ℚ), (69241/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (634989977/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(793/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell18Weight20Corner0Sound p hp) (minor310Cell18Weight20Corner1Sound p hp) (minor310Cell18Weight20Corner2Sound p hp) (minor310Cell18Weight20Corner3Sound p hp)


private def minor310Cell18Weight21Corner0 : MinorBoxPowers := ⟨⟨(7806675783177,7809110644723),(7806675783177,7809110644723)⟩,⟨(7806675783177,7809110644723),(7806675783177,7809110644723)⟩,⟨(7758885951742,7761365930935),(7758885951742,7761365930935)⟩,⟨(8324637966864,8329831599177),(8324637966864,8329831599177)⟩,⟨(41798883089640,41812975113306),(41821030051492,41835134764380)⟩⟩
private theorem minor310Cell18Weight21Corner0Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (1590398747/10000000000 : ℝ)≤minorWeight p (37/40 : ℝ) (37/40 : ℝ) (69241/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight21Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (37/40:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (69241/75000:ℚ))
  have h0 : (((1590398747/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight21Corner0.range
    (RatInterval.point (37/40:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (69241/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight21Corner1 : MinorBoxPowers := ⟨⟨(7806675783177,7809110644723),(7806675783177,7809110644723)⟩,⟨(12578465085220,12582104343251),(12578465085220,12582104343251)⟩,⟨(7758885951742,7761365930935),(7758885951742,7761365930935)⟩,⟨(9933882794969,9934106940859),(9933882794969,9934106940859)⟩,⟨(57160976041888,57184465371805),(57190248966903,57213757229521)⟩⟩
private theorem minor310Cell18Weight21Corner1Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (1590398747/10000000000 : ℝ)≤minorWeight p (37/40 : ℝ) (43/40 : ℝ) (69241/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight21Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (37/40:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (69241/75000:ℚ))
  have h0 : (((1590398747/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight21Corner1.range
    (RatInterval.point (37/40:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (69241/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight21Corner2 : MinorBoxPowers := ⟨⟨(12578465085220,12582104343251),(12578465085220,12582104343251)⟩,⟨(7806675783177,7809110644723),(7806675783177,7809110644723)⟩,⟨(7758885951742,7761365930935),(7758885951742,7761365930935)⟩,⟨(9933882794969,9934106940859),(9933882794969,9934106940859)⟩,⟨(57160976041888,57184465371805),(57190248966903,57213757229521)⟩⟩
private theorem minor310Cell18Weight21Corner2Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (1590398747/10000000000 : ℝ)≤minorWeight p (43/40 : ℝ) (37/40 : ℝ) (69241/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight21Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (43/40:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (69241/75000:ℚ))
  have h0 : (((1590398747/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight21Corner2.range
    (RatInterval.point (43/40:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (69241/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight21Corner3 : MinorBoxPowers := ⟨⟨(12578465085220,12582104343251),(12578465085220,12582104343251)⟩,⟨(12578465085220,12582104343251),(12578465085220,12582104343251)⟩,⟨(7758885951742,7761365930935),(7758885951742,7761365930935)⟩,⟨(11847356040444,11854212492723),(11847356040444,11854212492723)⟩,⟨(74420578585869,74455790374037),(74457753384000,74492991528766)⟩⟩
private theorem minor310Cell18Weight21Corner3Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (1590398747/10000000000 : ℝ)≤minorWeight p (43/40 : ℝ) (43/40 : ℝ) (69241/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight21Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (43/40:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (69241/75000:ℚ))
  have h0 : (((1590398747/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight21Corner3.range
    (RatInterval.point (43/40:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (69241/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell18Weight21 (p x y z : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(55541/75000:ℚ), (69241/75000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1590398747/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(793/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(55541/75000:ℚ), (69241/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell18Weight21Corner0Sound p hp) (minor310Cell18Weight21Corner1Sound p hp) (minor310Cell18Weight21Corner2Sound p hp) (minor310Cell18Weight21Corner3Sound p hp)


private theorem minor310Cell18Weight22First (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(67/37500:ℚ), (6271/18750:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(37/20 : ℝ)^p) (6271/18750 : ℝ) := by
  let v0 : ℝ := (37/20 : ℝ)
  have h0 : (⟨(37/20:ℚ), (37/20:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37/20:ℚ)
  let v2 : ℝ := (6271/18750 : ℝ)
  have h2 : (⟨(6271/18750:ℚ), (6271/18750:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (6271/18750:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(293/250:ℚ), (147/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1043/250:ℚ), (522/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(9363/5000000000000:ℚ), (154939553969/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (67/37500:ℚ) (18726,19209)) (right:=powerIntervalFromScaled (6271/18750:ℚ) (308524487230,309879107938)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(70383153678443/10000000000000:ℚ), (14111312353757/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (70383153678443,70556561768785)) (right:=powerIntervalFromScaled (37/20:ℚ) (70383153678443,70556561768785)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(70383153697169/10000000000000:ℚ), (70866440876723/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(41244528066541/5000000000000:ℚ), (83338934471027/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(30852448723/1000000000000:ℚ), (154939553969/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6271/18750:ℚ) (308524487230,309879107938)) (right:=powerIntervalFromScaled (6271/18750:ℚ) (308524487230,309879107938)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1287164160723/10000000000000:ℚ), (5176220619/40000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(20298750244583/2500000000000:ℚ), (2564117822197/312500000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (20298750244583/2500000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell18Weight22Second (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((6271/18750 : ℝ)^p+(37/20 : ℝ)^p) (6271/18750 : ℝ) := by
  let v0 : ℝ := (6271/18750 : ℝ)
  have h0 : (⟨(6271/18750:ℚ), (6271/18750:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (6271/18750:ℚ)
  let v2 : ℝ := (37/20 : ℝ)
  have h2 : (⟨(37/20:ℚ), (37/20:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37/20:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(293/250:ℚ), (147/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1043/250:ℚ), (522/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(30852448723/1000000000000:ℚ), (154939553969/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6271/18750:ℚ) (308524487230,309879107938)) (right:=powerIntervalFromScaled (6271/18750:ℚ) (308524487230,309879107938)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(70383153678443/10000000000000:ℚ), (14111312353757/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (70383153678443,70556561768785)) (right:=powerIntervalFromScaled (37/20:ℚ) (70383153678443,70556561768785)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(70691678165673/10000000000000:ℚ), (70866440876723/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(10356330851271/1250000000000:ℚ), (83338934471027/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(1287164160723/10000000000000:ℚ), (5176220619/40000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(40778295827709/5000000000000:ℚ), (2564117822197/312500000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (40778295827709/5000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell18Weight22Data : MinorBoxPowers := ⟨⟨(308524487230,309879107938),(308524487230,309879107938)⟩,⟨(308524487230,309879107938),(308524487230,309879107938)⟩,⟨(70383153678443,70556561768785),(70383153678443,70556561768785)⟩,⟨(760741596304,767436550352),(760741596304,767436550352)⟩,⟨(271739233158447,271950798916066),(272875804497592,273088523775790)⟩⟩

private theorem minor310Cell18Weight22 (p x y z : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(67/37500:ℚ), (6271/18750:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(67/37500:ℚ), (6271/18750:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(37/20 : ℝ)^p) : minorWeight p x y z≤(5648331/2000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(793/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(67/37500:ℚ), (6271/18750:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(67/37500:ℚ), (6271/18750:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(37/20 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell18Weight22First p hp y hy)
  have boundY : minorWeight p (6271/18750 : ℝ) y (37/20 : ℝ)≤minorWeight p (6271/18750 : ℝ) (6271/18750 : ℝ) (37/20 : ℝ) := by
    rw [minorWeight_swap p (6271/18750 : ℝ) y,minorWeight_swap p (6271/18750 : ℝ) (6271/18750 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(6271/18750 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell18Weight22Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell18Weight22Data) (by decide +kernel) hp
    (RatInterval.point_contains (6271/18750:ℚ)) (RatInterval.point_contains (6271/18750:ℚ)) (RatInterval.point_contains (37/20:ℚ))
  have exactUpper : ((minor310Cell18Weight22Data.range (RatInterval.point (6271/18750:ℚ)) (RatInterval.point (6271/18750:ℚ)) (RatInterval.point (37/20:ℚ))).hi:ℝ)≤
      (((5648331/2000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell18Weight23First (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(67/37500 : ℝ)^p) (6271/18750 : ℝ) := by
  let v0 : ℝ := (67/37500 : ℝ)
  have h0 : (⟨(67/37500:ℚ), (67/37500:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (67/37500:ℚ)
  let v2 : ℝ := (6271/18750 : ℝ)
  have h2 : (⟨(6271/18750:ℚ), (6271/18750:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (6271/18750:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(293/250:ℚ), (147/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1043/250:ℚ), (522/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(70383153678443/10000000000000:ℚ), (56858389340867/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (70383153678443,70556561768785)) (right:=powerIntervalFromScaled (43/20:ℚ) (113369125039933,113716778681734)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(9363/5000000000000:ℚ), (19209/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (67/37500:ℚ) (18726,19209)) (right:=powerIntervalFromScaled (67/37500:ℚ) (18726,19209)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(70383153697169/10000000000000:ℚ), (113716778700943/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(41244528066541/5000000000000:ℚ), (133730931752309/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(30852448723/1000000000000:ℚ), (154939553969/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6271/18750:ℚ) (308524487230,309879107938)) (right:=powerIntervalFromScaled (6271/18750:ℚ) (308524487230,309879107938)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1287164160723/10000000000000:ℚ), (5176220619/40000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(20298750244583/2500000000000:ℚ), (66221883795793/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (20298750244583/2500000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell18Weight23Second (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((6271/18750 : ℝ)^p+(67/37500 : ℝ)^p) (37/20 : ℝ)≤0 := by
  let v0 : ℝ := (6271/18750 : ℝ)
  have h0 : (⟨(6271/18750:ℚ), (6271/18750:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (6271/18750:ℚ)
  let v2 : ℝ := (67/37500 : ℝ)
  have h2 : (⟨(67/37500:ℚ), (67/37500:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (67/37500:ℚ)
  let v4 : ℝ := (37/20 : ℝ)
  have h4 : (⟨(37/20:ℚ), (37/20:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37/20:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(293/250:ℚ), (147/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1043/250:ℚ), (522/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(30852448723/1000000000000:ℚ), (154939553969/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6271/18750:ℚ) (308524487230,309879107938)) (right:=powerIntervalFromScaled (6271/18750:ℚ) (308524487230,309879107938)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(9363/5000000000000:ℚ), (19209/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (67/37500:ℚ) (18726,19209)) (right:=powerIntervalFromScaled (67/37500:ℚ) (18726,19209)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(77131126489/2500000000000:ℚ), (309879127147/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(18079536049/500000000000:ℚ), (14576714141/400000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(70383153678443/10000000000000:ℚ), (14111312353757/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (70383153678443,70556561768785)) (right:=powerIntervalFromScaled (37/20:ℚ) (70383153678443,70556561768785)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(9176203660827/312500000000:ℚ), (294644201946447/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-294282611225467/10000000000000:ℚ), (-293274099292939/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-293274099292939/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell18Weight23Data : MinorBoxPowers := ⟨⟨(308524487230,309879107938),(308524487230,309879107938)⟩,⟨(70383153678443,70556561768785),(70383153678443,70556561768785)⟩,⟨(18726,19209),(18726,19209)⟩,⟨(5686074352948,5697003750149),(5686074352948,5697003750149)⟩,⟨(269752823825212,269962376246614),(270877291798293,271087983508259)⟩⟩

private theorem minor310Cell18Weight23 (p x y z : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(67/37500:ℚ), (6271/18750:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(67/37500:ℚ), (6271/18750:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(67/37500 : ℝ)^p) : minorWeight p x y z≤(5279837/250000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(793/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(67/37500:ℚ), (6271/18750:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(67/37500 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell18Weight23First p hp y hy)
  have boundY : minorWeight p (6271/18750 : ℝ) y (67/37500 : ℝ)≤minorWeight p (6271/18750 : ℝ) (37/20 : ℝ) (67/37500 : ℝ) := by
    rw [minorWeight_swap p (6271/18750 : ℝ) y,minorWeight_swap p (6271/18750 : ℝ) (37/20 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(37/20 : ℝ)) (by norm_num : 0≤(6271/18750 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell18Weight23Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell18Weight23Data) (by decide +kernel) hp
    (RatInterval.point_contains (6271/18750:ℚ)) (RatInterval.point_contains (37/20:ℚ)) (RatInterval.point_contains (67/37500:ℚ))
  have exactUpper : ((minor310Cell18Weight23Data.range (RatInterval.point (6271/18750:ℚ)) (RatInterval.point (37/20:ℚ)) (RatInterval.point (67/37500:ℚ))).hi:ℝ)≤
      (((5279837/250000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private def minor310Cell18Weight24Corner0 : MinorBoxPowers := ⟨⟨(7854666898568,7857056082004),(7854666898568,7857056082004)⟩,⟨(7854666898568,7857056082004),(7854666898568,7857056082004)⟩,⟨(29702214066062,29743017495150),(29702214066062,29743017495150)⟩,⟨(8362505873563,8367593956708),(8362505873563,8367593956708)⟩,⟨(127983899634470,128060816770497),(128200402148145,128277500498183)⟩⟩
private theorem minor310Cell18Weight24Corner0Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (274896487/5000000000 : ℝ)≤minorWeight p (69509/75000 : ℝ) (69509/75000 : ℝ) (105709/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight24Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (69509/75000:ℚ))
    (RatInterval.point_contains (69509/75000:ℚ)) (RatInterval.point_contains (105709/75000:ℚ))
  have h0 : (((274896487/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight24Corner0.range
    (RatInterval.point (69509/75000:ℚ)) (RatInterval.point (69509/75000:ℚ))
    (RatInterval.point (105709/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight24Corner1 : MinorBoxPowers := ⟨⟨(7854666898568,7857056082004),(7854666898568,7857056082004)⟩,⟨(29702214066062,29743017495150),(29702214066062,29743017495150)⟩,⟨(29702214066062,29743017495150),(29702214066062,29743017495150)⟩,⟨(13676901539672,13691525586338),(13676901539672,13691525586338)⟩,⟨(248054142684738,248241932725639),(248576266114039,248764574703860)⟩⟩
private theorem minor310Cell18Weight24Corner1Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (274896487/5000000000 : ℝ)≤minorWeight p (69509/75000 : ℝ) (105709/75000 : ℝ) (105709/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight24Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (69509/75000:ℚ))
    (RatInterval.point_contains (105709/75000:ℚ)) (RatInterval.point_contains (105709/75000:ℚ))
  have h0 : (((274896487/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight24Corner1.range
    (RatInterval.point (69509/75000:ℚ)) (RatInterval.point (105709/75000:ℚ))
    (RatInterval.point (105709/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight24Corner2 : MinorBoxPowers := ⟨⟨(29702214066062,29743017495150),(29702214066062,29743017495150)⟩,⟨(7854666898568,7857056082004),(7854666898568,7857056082004)⟩,⟨(29702214066062,29743017495150),(29702214066062,29743017495150)⟩,⟨(13676901539672,13691525586338),(13676901539672,13691525586338)⟩,⟨(248054142684738,248241932725639),(248576266114039,248764574703860)⟩⟩
private theorem minor310Cell18Weight24Corner2Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (274896487/5000000000 : ℝ)≤minorWeight p (105709/75000 : ℝ) (69509/75000 : ℝ) (105709/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight24Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (105709/75000:ℚ))
    (RatInterval.point_contains (69509/75000:ℚ)) (RatInterval.point_contains (105709/75000:ℚ))
  have h0 : (((274896487/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight24Corner2.range
    (RatInterval.point (105709/75000:ℚ)) (RatInterval.point (69509/75000:ℚ))
    (RatInterval.point (105709/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight24Corner3 : MinorBoxPowers := ⟨⟨(29702214066062,29743017495150),(29702214066062,29743017495150)⟩,⟨(29702214066062,29743017495150),(29702214066062,29743017495150)⟩,⟨(29702214066062,29743017495150),(29702214066062,29743017495150)⟩,⟨(22355008703067,22416471296469),(22355008703067,22416471296469)⟩,⟨(398430814373843,398776981655167),(399353382006248,399700568705459)⟩⟩
private theorem minor310Cell18Weight24Corner3Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (274896487/5000000000 : ℝ)≤minorWeight p (105709/75000 : ℝ) (105709/75000 : ℝ) (105709/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight24Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (105709/75000:ℚ))
    (RatInterval.point_contains (105709/75000:ℚ)) (RatInterval.point_contains (105709/75000:ℚ))
  have h0 : (((274896487/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight24Corner3.range
    (RatInterval.point (105709/75000:ℚ)) (RatInterval.point (105709/75000:ℚ))
    (RatInterval.point (105709/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell18Weight24 (p x y z : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(69509/75000:ℚ), (105709/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(69509/75000:ℚ), (105709/75000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(69509/75000:ℚ), (105709/75000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (274896487/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(793/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(69509/75000:ℚ), (105709/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell18Weight24Corner0Sound p hp) (minor310Cell18Weight24Corner1Sound p hp) (minor310Cell18Weight24Corner2Sound p hp) (minor310Cell18Weight24Corner3Sound p hp)


private def minor310Cell18Weight25Corner0 : MinorBoxPowers := ⟨⟨(3583447538811,3588082205907),(3583447538811,3588082205907)⟩,⟨(7411659549236,7414456071282),(7411659549236,7414456071282)⟩,⟨(13143676198073,13148207746007),(13143676198073,13148207746007)⟩,⟨(6120692660964,6130921294029),(6120692660964,6130921294029)⟩,⟨(44134323253107,44149768340528),(44171178438668,44186645116300)⟩⟩
private theorem minor310Cell18Weight25Corner0Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (598079821/5000000000 : ℝ)≤minorWeight p (18097/25000 : ℝ) (91/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight25Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (18097/25000:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((598079821/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight25Corner0.range
    (RatInterval.point (18097/25000:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight25Corner1 : MinorBoxPowers := ⟨⟨(3583447538811,3588082205907),(3583447538811,3588082205907)⟩,⟨(13143676198073,13148207746007),(13143676198073,13148207746007)⟩,⟨(13143676198073,13148207746007),(13143676198073,13148207746007)⟩,⟨(7568005813014,7575182228350),(7568005813014,7575182228350)⟩,⟨(63192871528057,63220334257604),(63241699909698,63269195376434)⟩⟩
private theorem minor310Cell18Weight25Corner1Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (598079821/5000000000 : ℝ)≤minorWeight p (18097/25000 : ℝ) (109/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight25Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (18097/25000:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((598079821/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight25Corner1.range
    (RatInterval.point (18097/25000:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight25Corner2 : MinorBoxPowers := ⟨⟨(8212548899705,8214585965330),(8212548899705,8214585965330)⟩,⟨(7411659549236,7414456071282),(7411659549236,7414456071282)⟩,⟨(13143676198073,13148207746007),(13143676198073,13148207746007)⟩,⟨(8320814294010,8326018551610),(8320814294010,8326018551610)⟩,⟨(59311816702784,59336706416623),(59344350071800,59369261110613)⟩⟩
private theorem minor310Cell18Weight25Corner2Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (598079821/5000000000 : ℝ)≤minorWeight p (23497/25000 : ℝ) (91/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight25Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (23497/25000:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((598079821/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight25Corner2.range
    (RatInterval.point (23497/25000:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight25Corner3 : MinorBoxPowers := ⟨⟨(8212548899705,8214585965330),(8212548899705,8214585965330)⟩,⟨(13143676198073,13148207746007),(13143676198073,13148207746007)⟩,⟨(13143676198073,13148207746007),(13143676198073,13148207746007)⟩,⟨(10287378477109,10288373299269),(10287378477109,10288373299269)⟩,⟨(80553432153122,80593049742474),(80597101490345,80636750856655)⟩⟩
private theorem minor310Cell18Weight25Corner3Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (598079821/5000000000 : ℝ)≤minorWeight p (23497/25000 : ℝ) (109/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight25Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (23497/25000:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((598079821/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight25Corner3.range
    (RatInterval.point (23497/25000:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell18Weight25 (p x y z : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(18097/25000:ℚ), (23497/25000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (598079821/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(793/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell18Weight25Corner0Sound p hp) (minor310Cell18Weight25Corner1Sound p hp) (minor310Cell18Weight25Corner2Sound p hp) (minor310Cell18Weight25Corner3Sound p hp)


private def minor310Cell18Weight26Corner0 : MinorBoxPowers := ⟨⟨(7411659549236,7414456071282),(7411659549236,7414456071282)⟩,⟨(7411659549236,7414456071282),(7411659549236,7414456071282)⟩,⟨(8212548899705,8214585965330),(8212548899705,8214585965330)⟩,⟨(8010605689415,8016651855327),(8010605689415,8016651855327)⟩,⟨(40790406511950,40803923678620),(40813171464612,40826701543556)⟩⟩
private theorem minor310Cell18Weight26Corner0Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (758865301/5000000000 : ℝ)≤minorWeight p (91/100 : ℝ) (91/100 : ℝ) (23497/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight26Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (91/100:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (23497/25000:ℚ))
  have h0 : (((758865301/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight26Corner0.range
    (RatInterval.point (91/100:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (23497/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight26Corner1 : MinorBoxPowers := ⟨⟨(7411659549236,7414456071282),(7411659549236,7414456071282)⟩,⟨(13143676198073,13148207746007),(13143676198073,13148207746007)⟩,⟨(8212548899705,8214585965330),(8212548899705,8214585965330)⟩,⟨(9904812050096,9905134278022),(9904812050096,9905134278022)⟩,⟨(59311816702784,59336706416623),(59344350071800,59369261110613)⟩⟩
private theorem minor310Cell18Weight26Corner1Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (758865301/5000000000 : ℝ)≤minorWeight p (91/100 : ℝ) (109/100 : ℝ) (23497/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight26Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (91/100:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (23497/25000:ℚ))
  have h0 : (((758865301/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight26Corner1.range
    (RatInterval.point (91/100:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (23497/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight26Corner2 : MinorBoxPowers := ⟨⟨(13143676198073,13148207746007),(13143676198073,13148207746007)⟩,⟨(7411659549236,7414456071282),(7411659549236,7414456071282)⟩,⟨(8212548899705,8214585965330),(8212548899705,8214585965330)⟩,⟨(9904812050096,9905134278022),(9904812050096,9905134278022)⟩,⟨(59311816702784,59336706416623),(59344350071800,59369261110613)⟩⟩
private theorem minor310Cell18Weight26Corner2Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (758865301/5000000000 : ℝ)≤minorWeight p (109/100 : ℝ) (91/100 : ℝ) (23497/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight26Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (109/100:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (23497/25000:ℚ))
  have h0 : (((758865301/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight26Corner2.range
    (RatInterval.point (109/100:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (23497/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight26Corner3 : MinorBoxPowers := ⟨⟨(13143676198073,13148207746007),(13143676198073,13148207746007)⟩,⟨(13143676198073,13148207746007),(13143676198073,13148207746007)⟩,⟨(8212548899705,8214585965330),(8212548899705,8214585965330)⟩,⟨(12238486444989,12246926830688),(12238486444989,12246926830688)⟩,⟨(80553432153122,80593049742474),(80597101490345,80636750856655)⟩⟩
private theorem minor310Cell18Weight26Corner3Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (758865301/5000000000 : ℝ)≤minorWeight p (109/100 : ℝ) (109/100 : ℝ) (23497/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight26Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (109/100:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (23497/25000:ℚ))
  have h0 : (((758865301/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight26Corner3.range
    (RatInterval.point (109/100:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (23497/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell18Weight26 (p x y z : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(18097/25000:ℚ), (23497/25000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (758865301/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(793/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(18097/25000:ℚ), (23497/25000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell18Weight26Corner0Sound p hp) (minor310Cell18Weight26Corner1Sound p hp) (minor310Cell18Weight26Corner2Sound p hp) (minor310Cell18Weight26Corner3Sound p hp)


private theorem minor310Cell18Weight27First (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (9153/25000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(91/50 : ℝ)^p) (9153/25000 : ℝ) := by
  let v0 : ℝ := (91/50 : ℝ)
  have h0 : (⟨(91/50:ℚ), (91/50:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (91/50:ℚ)
  let v2 : ℝ := (9153/25000 : ℝ)
  have h2 : (⟨(9153/25000:ℚ), (9153/25000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (9153/25000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(293/250:ℚ), (147/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1043/250:ℚ), (522/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (20643512731/500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (9153/25000:ℚ) (411214186428,412870254620)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(66826150230027/10000000000000:ℚ), (53589131079/8000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (66826150230027,66986413848750)) (right:=powerIntervalFromScaled (91/50:ℚ) (66826150230027,66986413848750)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(66826150230027/10000000000000:ℚ), (6739928410337/1000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(78320248069591/10000000000000:ℚ), (19815389526391/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(102803546607/2500000000000:ℚ), (20643512731/500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (9153/25000:ℚ) (411214186428,412870254620)) (right:=powerIntervalFromScaled (9153/25000:ℚ) (411214186428,412870254620)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1715585585777/10000000000000:ℚ), (862073091647/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(76596101886297/10000000000000:ℚ), (77545972519787/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (76596101886297/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell18Weight27Second (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((9153/25000 : ℝ)^p+(91/50 : ℝ)^p) (9153/25000 : ℝ) := by
  let v0 : ℝ := (9153/25000 : ℝ)
  have h0 : (⟨(9153/25000:ℚ), (9153/25000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (9153/25000:ℚ)
  let v2 : ℝ := (91/50 : ℝ)
  have h2 : (⟨(91/50:ℚ), (91/50:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (91/50:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(293/250:ℚ), (147/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1043/250:ℚ), (522/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(102803546607/2500000000000:ℚ), (20643512731/500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (9153/25000:ℚ) (411214186428,412870254620)) (right:=powerIntervalFromScaled (9153/25000:ℚ) (411214186428,412870254620)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(66826150230027/10000000000000:ℚ), (53589131079/8000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (66826150230027,66986413848750)) (right:=powerIntervalFromScaled (91/50:ℚ) (66826150230027,66986413848750)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(13447472883291/2000000000000:ℚ), (6739928410337/1000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(15760438219217/2000000000000:ℚ), (19815389526391/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(1715585585777/10000000000000:ℚ), (862073091647/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(77078044912791/10000000000000:ℚ), (77545972519787/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (77078044912791/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell18Weight27Data : MinorBoxPowers := ⟨⟨(411214186428,412870254620),(411214186428,412870254620)⟩,⟨(411214186428,412870254620),(411214186428,412870254620)⟩,⟨(66826150230027,66986413848750),(66826150230027,66986413848750)⟩,⟨(941114279658,948709775235),(941114279658,948709775235)⟩,⟨(250478951696766,250669152131426),(251500182864365,251691400119438)⟩⟩

private theorem minor310Cell18Weight27 (p x y z : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (9153/25000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (9153/25000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(91/50 : ℝ)^p) : minorWeight p x y z≤(37875829/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(793/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (9153/25000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (9153/25000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(91/50 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell18Weight27First p hp y hy)
  have boundY : minorWeight p (9153/25000 : ℝ) y (91/50 : ℝ)≤minorWeight p (9153/25000 : ℝ) (9153/25000 : ℝ) (91/50 : ℝ) := by
    rw [minorWeight_swap p (9153/25000 : ℝ) y,minorWeight_swap p (9153/25000 : ℝ) (9153/25000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(9153/25000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell18Weight27Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell18Weight27Data) (by decide +kernel) hp
    (RatInterval.point_contains (9153/25000:ℚ)) (RatInterval.point_contains (9153/25000:ℚ)) (RatInterval.point_contains (91/50:ℚ))
  have exactUpper : ((minor310Cell18Weight27Data.range (RatInterval.point (9153/25000:ℚ)) (RatInterval.point (9153/25000:ℚ)) (RatInterval.point (91/50:ℚ))).hi:ℝ)≤
      (((37875829/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell18Weight28First (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (9153/25000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (9153/25000 : ℝ)
  have h2 : (⟨(9153/25000:ℚ), (9153/25000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (9153/25000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(293/250:ℚ), (147/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1043/250:ℚ), (522/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(66826150230027/10000000000000:ℚ), (118833208621117/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (66826150230027,66986413848750)) (right:=powerIntervalFromScaled (109/50:ℚ) (118463346703140,118833208621117)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(66826150230027/10000000000000:ℚ), (118833208621119/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(78320248069591/10000000000000:ℚ), (34936963334609/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(102803546607/2500000000000:ℚ), (20643512731/500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (9153/25000:ℚ) (411214186428,412870254620)) (right:=powerIntervalFromScaled (9153/25000:ℚ) (411214186428,412870254620)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1715585585777/10000000000000:ℚ), (862073091647/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(76596101886297/10000000000000:ℚ), (138032267752659/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (76596101886297/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell18Weight28Second (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((9153/25000 : ℝ)^p+(0 : ℝ)^p) (91/50 : ℝ)≤0 := by
  let v0 : ℝ := (9153/25000 : ℝ)
  have h0 : (⟨(9153/25000:ℚ), (9153/25000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (9153/25000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (91/50 : ℝ)
  have h4 : (⟨(91/50:ℚ), (91/50:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (91/50:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(293/250:ℚ), (147/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1043/250:ℚ), (522/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(102803546607/2500000000000:ℚ), (20643512731/500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (9153/25000:ℚ) (411214186428,412870254620)) (right:=powerIntervalFromScaled (9153/25000:ℚ) (411214186428,412870254620)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(102803546607/2500000000000:ℚ), (206435127311/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(481943026493/10000000000000:ℚ), (121383854859/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(66826150230027/10000000000000:ℚ), (53589131079/8000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (66826150230027,66986413848750)) (right:=powerIntervalFromScaled (91/50:ℚ) (66826150230027,66986413848750)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(34849837344959/1250000000000:ℚ), (13986763211619/500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-279253321205887/10000000000000:ℚ), (-69578290835059/2500000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-69578290835059/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell18Weight28Data : MinorBoxPowers := ⟨⟨(411214186428,412870254620),(411214186428,412870254620)⟩,⟨(66826150230027,66986413848750),(66826150230027,66986413848750)⟩,⟨(0,2),(0,2)⟩,⟨(6203904927731,6213987201620),(6203904927731,6213987201620)⟩,⟨(247919136801707,248106792803153),(248925813762909,249114469651955)⟩⟩

private theorem minor310Cell18Weight28 (p x y z : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (9153/25000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (9153/25000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(125322863/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(793/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (9153/25000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell18Weight28First p hp y hy)
  have boundY : minorWeight p (9153/25000 : ℝ) y (0 : ℝ)≤minorWeight p (9153/25000 : ℝ) (91/50 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (9153/25000 : ℝ) y,minorWeight_swap p (9153/25000 : ℝ) (91/50 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(91/50 : ℝ)) (by norm_num : 0≤(9153/25000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell18Weight28Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell18Weight28Data) (by decide +kernel) hp
    (RatInterval.point_contains (9153/25000:ℚ)) (RatInterval.point_contains (91/50:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell18Weight28Data.range (RatInterval.point (9153/25000:ℚ)) (RatInterval.point (91/50:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((125322863/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell18Weight29Corner0 : MinorBoxPowers := ⟨⟨(6665995910915,6669401691837),(6665995910915,6669401691837)⟩,⟨(6665995910915,6669401691837),(6665995910915,6669401691837)⟩,⟨(32935284078277,32984826375949),(32935284078277,32984826375949)⟩,⟨(7405638789440,7413208078956),(7405638789440,7413208078956)⟩,⟨(132073166683142,132153520994648),(132344297349132,132424880621709)⟩⟩
private theorem minor310Cell18Weight29Corner0Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (473237457/10000000000 : ℝ)≤minorWeight p (22003/25000 : ℝ) (22003/25000 : ℝ) (36403/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight29Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (22003/25000:ℚ))
    (RatInterval.point_contains (22003/25000:ℚ)) (RatInterval.point_contains (36403/25000:ℚ))
  have h0 : (((473237457/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight29Corner0.range
    (RatInterval.point (22003/25000:ℚ)) (RatInterval.point (22003/25000:ℚ))
    (RatInterval.point (36403/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight29Corner1 : MinorBoxPowers := ⟨⟨(6665995910915,6669401691837),(6665995910915,6669401691837)⟩,⟨(32935284078277,32984826375949),(32935284078277,32984826375949)⟩,⟨(32935284078277,32984826375949),(32935284078277,32984826375949)⟩,⟨(13374272722723,13387550779500),(13374272722723,13387550779500)⟩,⟨(281718940831982,281940672916460),(282389883535289,282612302134631)⟩⟩
private theorem minor310Cell18Weight29Corner1Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (473237457/10000000000 : ℝ)≤minorWeight p (22003/25000 : ℝ) (36403/25000 : ℝ) (36403/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight29Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (22003/25000:ℚ))
    (RatInterval.point_contains (36403/25000:ℚ)) (RatInterval.point_contains (36403/25000:ℚ))
  have h0 : (((473237457/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight29Corner1.range
    (RatInterval.point (22003/25000:ℚ)) (RatInterval.point (36403/25000:ℚ))
    (RatInterval.point (36403/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight29Corner2 : MinorBoxPowers := ⟨⟨(32935284078277,32984826375949),(32935284078277,32984826375949)⟩,⟨(6665995910915,6669401691837),(6665995910915,6669401691837)⟩,⟨(32935284078277,32984826375949),(32935284078277,32984826375949)⟩,⟨(13374272722723,13387550779500),(13374272722723,13387550779500)⟩,⟨(281718940831982,281940672916460),(282389883535289,282612302134631)⟩⟩
private theorem minor310Cell18Weight29Corner2Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (473237457/10000000000 : ℝ)≤minorWeight p (36403/25000 : ℝ) (22003/25000 : ℝ) (36403/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight29Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (36403/25000:ℚ))
    (RatInterval.point_contains (22003/25000:ℚ)) (RatInterval.point_contains (36403/25000:ℚ))
  have h0 : (((473237457/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight29Corner2.range
    (RatInterval.point (36403/25000:ℚ)) (RatInterval.point (22003/25000:ℚ))
    (RatInterval.point (36403/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight29Corner3 : MinorBoxPowers := ⟨⟨(32935284078277,32984826375949),(32935284078277,32984826375949)⟩,⟨(32935284078277,32984826375949),(32935284078277,32984826375949)⟩,⟨(32935284078277,32984826375949),(32935284078277,32984826375949)⟩,⟨(24128713096506,24201358042090),(24128713096506,24201358042090)⟩,⟨(474189172400612,474620631224837),(475391501077152,475824337860943)⟩⟩
private theorem minor310Cell18Weight29Corner3Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (473237457/10000000000 : ℝ)≤minorWeight p (36403/25000 : ℝ) (36403/25000 : ℝ) (36403/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight29Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (36403/25000:ℚ))
    (RatInterval.point_contains (36403/25000:ℚ)) (RatInterval.point_contains (36403/25000:ℚ))
  have h0 : (((473237457/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight29Corner3.range
    (RatInterval.point (36403/25000:ℚ)) (RatInterval.point (36403/25000:ℚ))
    (RatInterval.point (36403/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell18Weight29 (p x y z : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(22003/25000:ℚ), (36403/25000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(22003/25000:ℚ), (36403/25000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(22003/25000:ℚ), (36403/25000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (473237457/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(793/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(22003/25000:ℚ), (36403/25000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell18Weight29Corner0Sound p hp) (minor310Cell18Weight29Corner1Sound p hp) (minor310Cell18Weight29Corner2Sound p hp) (minor310Cell18Weight29Corner3Sound p hp)


private def minor310Cell18Weight30Corner0 : MinorBoxPowers := ⟨⟨(3327914786727,3332529446994),(3327914786727,3332529446994)⟩,⟨(7030560667422,7033681003931),(7030560667422,7033681003931)⟩,⟨(13726036388106,13731519405747),(13726036388106,13731519405747)⟩,⟨(5840031733081,5850725370253),(5840031733081,5850725370253)⟩,⟨(43967279117195,43982626439235),(44007939627556,44023310733083)⟩⟩
private theorem minor310Cell18Weight30Corner0Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (1124333179/10000000000 : ℝ)≤minorWeight p (53041/75000 : ℝ) (179/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight30Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (53041/75000:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((1124333179/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight30Corner0.range
    (RatInterval.point (53041/75000:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight30Corner1 : MinorBoxPowers := ⟨⟨(3327914786727,3332529446994),(3327914786727,3332529446994)⟩,⟨(13726036388106,13731519405747),(13726036388106,13731519405747)⟩,⟨(13726036388106,13731519405747),(13726036388106,13731519405747)⟩,⟨(7482820999727,7490205024151),(7482820999727,7490205024151)⟩,⟨(66467003202326,66496680455189),(66523696670576,66553412609733)⟩⟩
private theorem minor310Cell18Weight30Corner1Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (1124333179/10000000000 : ℝ)≤minorWeight p (53041/75000 : ℝ) (221/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight30Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (53041/75000:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((1124333179/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight30Corner1.range
    (RatInterval.point (53041/75000:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight30Corner2 : MinorBoxPowers := ⟨⟨(8684059142229,8685602461059),(8684059142229,8685602461059)⟩,⟨(7030560667422,7033681003931),(7030560667422,7033681003931)⟩,⟨(13726036388106,13731519405747),(13726036388106,13731519405747)⟩,⟨(8330179059551,8335357283614),(8330179059551,8335357283614)⟩,⟨(61667349820194,61693794274256),(61703160781090,61729629037570)⟩⟩
private theorem minor310Cell18Weight30Corner2Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (1124333179/10000000000 : ℝ)≤minorWeight p (71741/75000 : ℝ) (179/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight30Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (71741/75000:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((1124333179/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight30Corner2.range
    (RatInterval.point (71741/75000:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight30Corner3 : MinorBoxPowers := ⟨⟨(8684059142229,8685602461059),(8684059142229,8685602461059)⟩,⟨(13726036388106,13731519405747),(13726036388106,13731519405747)⟩,⟨(13726036388106,13731519405747),(13726036388106,13731519405747)⟩,⟨(10671075986789,10673441797453),(10671075986789,10673441797453)⟩,⟨(87093845686307,87138283126964),(87144645887163,87189121229269)⟩⟩
private theorem minor310Cell18Weight30Corner3Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (1124333179/10000000000 : ℝ)≤minorWeight p (71741/75000 : ℝ) (221/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight30Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (71741/75000:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((1124333179/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight30Corner3.range
    (RatInterval.point (71741/75000:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell18Weight30 (p x y z : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(53041/75000:ℚ), (71741/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1124333179/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(793/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell18Weight30Corner0Sound p hp) (minor310Cell18Weight30Corner1Sound p hp) (minor310Cell18Weight30Corner2Sound p hp) (minor310Cell18Weight30Corner3Sound p hp)


private def minor310Cell18Weight31Corner0 : MinorBoxPowers := ⟨⟨(7030560667422,7033681003931),(7030560667422,7033681003931)⟩,⟨(7030560667422,7033681003931),(7030560667422,7033681003931)⟩,⟨(8684059142229,8685602461059),(8684059142229,8685602461059)⟩,⟨(7703494539535,7710334059341),(7703494539535,7710334059341)⟩,⟨(39926970346910,39939999999975),(39949993430695,39963036026342)⟩⟩
private theorem minor310Cell18Weight31Corner0Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (1449368703/10000000000 : ℝ)≤minorWeight p (179/200 : ℝ) (179/200 : ℝ) (71741/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight31Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (179/200:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (71741/75000:ℚ))
  have h0 : (((1449368703/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight31Corner0.range
    (RatInterval.point (179/200:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (71741/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight31Corner1 : MinorBoxPowers := ⟨⟨(7030560667422,7033681003931),(7030560667422,7033681003931)⟩,⟨(13726036388106,13731519405747),(13726036388106,13731519405747)⟩,⟨(8684059142229,8685602461059),(8684059142229,8685602461059)⟩,⟨(9870472173155,9870909887993),(9870472173155,9870909887993)⟩,⟨(61667349820194,61693794274256),(61703160781090,61729629037570)⟩⟩
private theorem minor310Cell18Weight31Corner1Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (1449368703/10000000000 : ℝ)≤minorWeight p (179/200 : ℝ) (221/200 : ℝ) (71741/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight31Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (179/200:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (71741/75000:ℚ))
  have h0 : (((1449368703/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight31Corner1.range
    (RatInterval.point (179/200:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (71741/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight31Corner2 : MinorBoxPowers := ⟨⟨(13726036388106,13731519405747),(13726036388106,13731519405747)⟩,⟨(7030560667422,7033681003931),(7030560667422,7033681003931)⟩,⟨(8684059142229,8685602461059),(8684059142229,8685602461059)⟩,⟨(9870472173155,9870909887993),(9870472173155,9870909887993)⟩,⟨(61667349820194,61693794274256),(61703160781090,61729629037570)⟩⟩
private theorem minor310Cell18Weight31Corner2Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (1449368703/10000000000 : ℝ)≤minorWeight p (221/200 : ℝ) (179/200 : ℝ) (71741/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight31Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (221/200:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (71741/75000:ℚ))
  have h0 : (((1449368703/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight31Corner2.range
    (RatInterval.point (221/200:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (71741/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight31Corner3 : MinorBoxPowers := ⟨⟨(13726036388106,13731519405747),(13726036388106,13731519405747)⟩,⟨(13726036388106,13731519405747),(13726036388106,13731519405747)⟩,⟨(8684059142229,8685602461059),(8684059142229,8685602461059)⟩,⟨(12636918357490,12647016288652),(12636918357490,12647016288652)⟩,⟨(87093845686307,87138283126964),(87144645887163,87189121229269)⟩⟩
private theorem minor310Cell18Weight31Corner3Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (1449368703/10000000000 : ℝ)≤minorWeight p (221/200 : ℝ) (221/200 : ℝ) (71741/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight31Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (221/200:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (71741/75000:ℚ))
  have h0 : (((1449368703/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight31Corner3.range
    (RatInterval.point (221/200:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (71741/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell18Weight31 (p x y z : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(53041/75000:ℚ), (71741/75000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1449368703/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(793/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(53041/75000:ℚ), (71741/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell18Weight31Corner0Sound p hp) (minor310Cell18Weight31Corner1Sound p hp) (minor310Cell18Weight31Corner2Sound p hp) (minor310Cell18Weight31Corner3Sound p hp)


private theorem minor310Cell18Weight32First (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (14917/37500:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(179/100 : ℝ)^p) (14917/37500 : ℝ) := by
  let v0 : ℝ := (179/100 : ℝ)
  have h0 : (⟨(179/100:ℚ), (179/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (179/100:ℚ)
  let v2 : ℝ := (14917/37500 : ℝ)
  have h2 : (⟨(14917/37500:ℚ), (14917/37500:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (14917/37500:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(293/250:ℚ), (147/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1043/250:ℚ), (522/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (268571861009/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (14917/37500:ℚ) (535166728145,537143722018)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(12678848425829/2000000000000:ℚ), (992844541361/156250000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (63394242129145,63542050647104)) (right:=powerIntervalFromScaled (179/100:ℚ) (63394242129145,63542050647104)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(12678848425829/2000000000000:ℚ), (32039597184561/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(74298051775357/10000000000000:ℚ), (9419641572261/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(107033345629/2000000000000:ℚ), (268571861009/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (14917/37500:ℚ) (535166728145,537143722018)) (right:=powerIntervalFromScaled (14917/37500:ℚ) (535166728145,537143722018)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(111635779491/500000000000:ℚ), (560778045787/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(72054939592209/10000000000000:ℚ), (18281104247067/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (72054939592209/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell18Weight32Second (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((14917/37500 : ℝ)^p+(179/100 : ℝ)^p) (14917/37500 : ℝ) := by
  let v0 : ℝ := (14917/37500 : ℝ)
  have h0 : (⟨(14917/37500:ℚ), (14917/37500:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (14917/37500:ℚ)
  let v2 : ℝ := (179/100 : ℝ)
  have h2 : (⟨(179/100:ℚ), (179/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (179/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(293/250:ℚ), (147/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1043/250:ℚ), (522/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(107033345629/2000000000000:ℚ), (268571861009/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (14917/37500:ℚ) (535166728145,537143722018)) (right:=powerIntervalFromScaled (14917/37500:ℚ) (535166728145,537143722018)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(12678848425829/2000000000000:ℚ), (992844541361/156250000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (63394242129145,63542050647104)) (right:=powerIntervalFromScaled (179/100:ℚ) (63394242129145,63542050647104)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(6392940885729/1000000000000:ℚ), (32039597184561/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(74925267180743/10000000000000:ℚ), (9419641572261/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(111635779491/500000000000:ℚ), (560778045787/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(14536430999519/2000000000000:ℚ), (18281104247067/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (14536430999519/2000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell18Weight32Data : MinorBoxPowers := ⟨⟨(535166728145,537143722018),(535166728145,537143722018)⟩,⟨(535166728145,537143722018),(535166728145,537143722018)⟩,⟨(63394242129145,63542050647104),(63394242129145,63542050647104)⟩,⟨(1143871717640,1152338628223),(1143871717640,1152338628223)⟩,⟨(230938787366434,231109726086394),(231855479132566,232027313008797)⟩⟩

private theorem minor310Cell18Weight32 (p x y z : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (14917/37500:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (14917/37500:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(179/100 : ℝ)^p) : minorWeight p x y z≤(12474503/2500000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(793/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (14917/37500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (14917/37500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(179/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell18Weight32First p hp y hy)
  have boundY : minorWeight p (14917/37500 : ℝ) y (179/100 : ℝ)≤minorWeight p (14917/37500 : ℝ) (14917/37500 : ℝ) (179/100 : ℝ) := by
    rw [minorWeight_swap p (14917/37500 : ℝ) y,minorWeight_swap p (14917/37500 : ℝ) (14917/37500 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(14917/37500 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell18Weight32Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell18Weight32Data) (by decide +kernel) hp
    (RatInterval.point_contains (14917/37500:ℚ)) (RatInterval.point_contains (14917/37500:ℚ)) (RatInterval.point_contains (179/100:ℚ))
  have exactUpper : ((minor310Cell18Weight32Data.range (RatInterval.point (14917/37500:ℚ)) (RatInterval.point (14917/37500:ℚ)) (RatInterval.point (179/100:ℚ))).hi:ℝ)≤
      (((12474503/2500000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell18Weight33First (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (14917/37500 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (14917/37500 : ℝ)
  have h2 : (⟨(14917/37500:ℚ), (14917/37500:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (14917/37500:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(293/250:ℚ), (147/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1043/250:ℚ), (522/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(12678848425829/2000000000000:ℚ), (15513145800457/1250000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (63394242129145,63542050647104)) (right:=powerIntervalFromScaled (221/100:ℚ) (123712132207158,124105166403656)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(12678848425829/2000000000000:ℚ), (62052583201829/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(74298051775357/10000000000000:ℚ), (72973837845351/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(107033345629/2000000000000:ℚ), (268571861009/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (14917/37500:ℚ) (535166728145,537143722018)) (right:=powerIntervalFromScaled (14917/37500:ℚ) (535166728145,537143722018)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(111635779491/500000000000:ℚ), (560778045787/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(72054939592209/10000000000000:ℚ), (71857480050441/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (72054939592209/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell18Weight33Second (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((14917/37500 : ℝ)^p+(0 : ℝ)^p) (179/100 : ℝ)≤0 := by
  let v0 : ℝ := (14917/37500 : ℝ)
  have h0 : (⟨(14917/37500:ℚ), (14917/37500:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (14917/37500:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (179/100 : ℝ)
  have h4 : (⟨(179/100:ℚ), (179/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (179/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(293/250:ℚ), (147/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1043/250:ℚ), (522/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(107033345629/2000000000000:ℚ), (268571861009/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (14917/37500:ℚ) (535166728145,537143722018)) (right:=powerIntervalFromScaled (14917/37500:ℚ) (535166728145,537143722018)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(107033345629/2000000000000:ℚ), (26857186101/500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(125443081077/2000000000000:ℚ), (78960127137/1250000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(12678848425829/2000000000000:ℚ), (992844541361/156250000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (63394242129145,63542050647104)) (right:=powerIntervalFromScaled (179/100:ℚ) (63394242129145,63542050647104)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(33060097270349/1250000000000:ℚ), (265351603502307/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-132362194048461/5000000000000:ℚ), (-8245284285803/312500000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-8245284285803/312500000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell18Weight33Data : MinorBoxPowers := ⟨⟨(535166728145,537143722018),(535166728145,537143722018)⟩,⟨(63394242129145,63542050647104),(63394242129145,63542050647104)⟩,⟨(0,2),(0,2)⟩,⟨(6707239673540,6716357618679),(6707239673540,6716357618679)⟩,⟨(227718008494736,227885808929394),(228617605330584,228786281245648)⟩⟩

private theorem minor310Cell18Weight33 (p x y z : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (14917/37500:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (14917/37500:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(471907/16000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(793/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (14917/37500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell18Weight33First p hp y hy)
  have boundY : minorWeight p (14917/37500 : ℝ) y (0 : ℝ)≤minorWeight p (14917/37500 : ℝ) (179/100 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (14917/37500 : ℝ) y,minorWeight_swap p (14917/37500 : ℝ) (179/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(179/100 : ℝ)) (by norm_num : 0≤(14917/37500 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell18Weight33Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell18Weight33Data) (by decide +kernel) hp
    (RatInterval.point_contains (14917/37500:ℚ)) (RatInterval.point_contains (179/100:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell18Weight33Data.range (RatInterval.point (14917/37500:ℚ)) (RatInterval.point (179/100:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((471907/16000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell18Weight34Corner0 : MinorBoxPowers := ⟨⟨(5606850421528,5610937680040),(5606850421528,5610937680040)⟩,⟨(5606850421528,5610937680040),(5606850421528,5610937680040)⟩,⟨(36401421277723,36460777895913),(36401421277723,36460777895913)⟩,⟨(6514975532667,6524477514320),(6514975532667,6524477514320)⟩,⟨(138619700306731,138705619023028),(138951081741494,139037284093324)⟩⟩
private theorem minor310Cell18Weight34Corner0Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (403937643/10000000000 : ℝ)≤minorWeight p (62509/75000 : ℝ) (62509/75000 : ℝ) (112709/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight34Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (62509/75000:ℚ))
    (RatInterval.point_contains (62509/75000:ℚ)) (RatInterval.point_contains (112709/75000:ℚ))
  have h0 : (((403937643/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight34Corner0.range
    (RatInterval.point (62509/75000:ℚ)) (RatInterval.point (62509/75000:ℚ))
    (RatInterval.point (112709/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight34Corner1 : MinorBoxPowers := ⟨⟨(5606850421528,5610937680040),(5606850421528,5610937680040)⟩,⟨(36401421277723,36460777895913),(36401421277723,36460777895913)⟩,⟨(36401421277723,36460777895913),(36401421277723,36460777895913)⟩,⟨(13019567089285,13031297459100),(13019567089285,13031297459100)⟩,⟨(321204653868958,321467401317481),(322052619463903,322316260825059)⟩⟩
private theorem minor310Cell18Weight34Corner1Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (403937643/10000000000 : ℝ)≤minorWeight p (62509/75000 : ℝ) (112709/75000 : ℝ) (112709/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight34Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (62509/75000:ℚ))
    (RatInterval.point_contains (112709/75000:ℚ)) (RatInterval.point_contains (112709/75000:ℚ))
  have h0 : (((403937643/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight34Corner1.range
    (RatInterval.point (62509/75000:ℚ)) (RatInterval.point (112709/75000:ℚ))
    (RatInterval.point (112709/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight34Corner2 : MinorBoxPowers := ⟨⟨(36401421277723,36460777895913),(36401421277723,36460777895913)⟩,⟨(5606850421528,5610937680040),(5606850421528,5610937680040)⟩,⟨(36401421277723,36460777895913),(36401421277723,36460777895913)⟩,⟨(13019567089285,13031297459100),(13019567089285,13031297459100)⟩,⟨(321204653868958,321467401317481),(322052619463903,322316260825059)⟩⟩
private theorem minor310Cell18Weight34Corner2Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (403937643/10000000000 : ℝ)≤minorWeight p (112709/75000 : ℝ) (62509/75000 : ℝ) (112709/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight34Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (112709/75000:ℚ))
    (RatInterval.point_contains (62509/75000:ℚ)) (RatInterval.point_contains (112709/75000:ℚ))
  have h0 : (((403937643/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight34Corner2.range
    (RatInterval.point (112709/75000:ℚ)) (RatInterval.point (62509/75000:ℚ))
    (RatInterval.point (112709/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight34Corner3 : MinorBoxPowers := ⟨⟨(36401421277723,36460777895913),(36401421277723,36460777895913)⟩,⟨(36401421277723,36460777895913),(36401421277723,36460777895913)⟩,⟨(36401421277723,36460777895913),(36401421277723,36460777895913)⟩,⟨(25980490670773,26065287983971),(25980490670773,26065287983971)⟩,⟨(561261588534497,561794593248116),(562804325005613,563339159215326)⟩⟩
private theorem minor310Cell18Weight34Corner3Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (403937643/10000000000 : ℝ)≤minorWeight p (112709/75000 : ℝ) (112709/75000 : ℝ) (112709/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight34Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (112709/75000:ℚ))
    (RatInterval.point_contains (112709/75000:ℚ)) (RatInterval.point_contains (112709/75000:ℚ))
  have h0 : (((403937643/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight34Corner3.range
    (RatInterval.point (112709/75000:ℚ)) (RatInterval.point (112709/75000:ℚ))
    (RatInterval.point (112709/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell18Weight34 (p x y z : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(62509/75000:ℚ), (112709/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(62509/75000:ℚ), (112709/75000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(62509/75000:ℚ), (112709/75000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (403937643/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(793/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(62509/75000:ℚ), (112709/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell18Weight34Corner0Sound p hp) (minor310Cell18Weight34Corner1Sound p hp) (minor310Cell18Weight34Corner2Sound p hp) (minor310Cell18Weight34Corner3Sound p hp)


private def minor310Cell18Weight35Corner0 : MinorBoxPowers := ⟨⟨(3085155606687,3089728375737),(3085155606687,3089728375737)⟩,⟨(6663109750495,6666517692858),(6663109750495,6666517692858)⟩,⟨(14325822567794,14332318146507),(14325822567794,14332318146507)⟩,⟨(5566761686494,5577864072593),(5566761686494,5577864072593)⟩,⟨(43935224425226,43950553003818),(43979743174199,43995097785878)⟩⟩
private theorem minor310Cell18Weight35Corner0Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (527391481/5000000000 : ℝ)≤minorWeight p (51791/75000 : ℝ) (22/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight35Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (51791/75000:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((527391481/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight35Corner0.range
    (RatInterval.point (51791/75000:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight35Corner1 : MinorBoxPowers := ⟨⟨(3085155606687,3089728375737),(3085155606687,3089728375737)⟩,⟨(14325822567794,14332318146507),(14325822567794,14332318146507)⟩,⟨(14325822567794,14332318146507),(14325822567794,14332318146507)⟩,⟨(7392160737213,7399762099766),(7392160737213,7399762099766)⟩,⟨(69984882779700,70016981775144),(70050147465506,70082291790466)⟩⟩
private theorem minor310Cell18Weight35Corner1Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (527391481/5000000000 : ℝ)≤minorWeight p (51791/75000 : ℝ) (28/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight35Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (51791/75000:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((527391481/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight35Corner1.range
    (RatInterval.point (51791/75000:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight35Corner2 : MinorBoxPowers := ⟨⟨(9173789436472,9174785836319),(9173789436472,9174785836319)⟩,⟨(6663109750495,6666517692858),(6663109750495,6666517692858)⟩,⟨(14325822567794,14332318146507),(14325822567794,14332318146507)⟩,⟨(8333823330491,8338991414025),(8333823330491,8338991414025)⟩,⟨(64236798875823,64264963438093),(64275912108135,64304103044414)⟩⟩
private theorem minor310Cell18Weight35Corner2Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (527391481/5000000000 : ℝ)≤minorWeight p (72991/75000 : ℝ) (22/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight35Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (72991/75000:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((527391481/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight35Corner2.range
    (RatInterval.point (72991/75000:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight35Corner3 : MinorBoxPowers := ⟨⟨(9173789436472,9174785836319),(9173789436472,9174785836319)⟩,⟨(14325822567794,14332318146507),(14325822567794,14332318146507)⟩,⟨(14325822567794,14332318146507),(14325822567794,14332318146507)⟩,⟨(11062756605877,11066570671420),(11062756605877,11066570671420)⟩,⟨(94062507460657,94112207728022),(94121116250313,94170861309307)⟩⟩
private theorem minor310Cell18Weight35Corner3Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (527391481/5000000000 : ℝ)≤minorWeight p (72991/75000 : ℝ) (28/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight35Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (72991/75000:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((527391481/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight35Corner3.range
    (RatInterval.point (72991/75000:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell18Weight35 (p x y z : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(51791/75000:ℚ), (72991/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (527391481/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(793/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell18Weight35Corner0Sound p hp) (minor310Cell18Weight35Corner1Sound p hp) (minor310Cell18Weight35Corner2Sound p hp) (minor310Cell18Weight35Corner3Sound p hp)


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private def minor310Cell18Weight36Corner0 : MinorBoxPowers := ⟨⟨(6663109750495,6666517692858),(6663109750495,6666517692858)⟩,⟨(6663109750495,6666517692858),(6663109750495,6666517692858)⟩,⟨(9173789436472,9174785836319),(9173789436472,9174785836319)⟩,⟨(7403264141840,7410839088230),(7403264141840,7410839088230)⟩,⟨(39204578614133,39217203769293),(39227514580711,39240152530752)⟩⟩
private theorem minor310Cell18Weight36Corner0Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (55400093/400000000 : ℝ)≤minorWeight p (22/25 : ℝ) (22/25 : ℝ) (72991/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight36Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (22/25:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (72991/75000:ℚ))
  have h0 : (((55400093/400000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight36Corner0.range
    (RatInterval.point (22/25:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (72991/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight36Corner1 : MinorBoxPowers := ⟨⟨(6663109750495,6666517692858),(6663109750495,6666517692858)⟩,⟨(14325822567794,14332318146507),(14325822567794,14332318146507)⟩,⟨(9173789436472,9174785836319),(9173789436472,9174785836319)⟩,⟨(9830871447091,9831441838463),(9830871447091,9831441838463)⟩,⟨(64236798875823,64264963438093),(64275912108135,64304103044414)⟩⟩
private theorem minor310Cell18Weight36Corner1Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (55400093/400000000 : ℝ)≤minorWeight p (22/25 : ℝ) (28/25 : ℝ) (72991/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight36Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (22/25:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (72991/75000:ℚ))
  have h0 : (((55400093/400000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight36Corner1.range
    (RatInterval.point (22/25:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (72991/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight36Corner2 : MinorBoxPowers := ⟨⟨(14325822567794,14332318146507),(14325822567794,14332318146507)⟩,⟨(6663109750495,6666517692858),(6663109750495,6666517692858)⟩,⟨(9173789436472,9174785836319),(9173789436472,9174785836319)⟩,⟨(9830871447091,9831441838463),(9830871447091,9831441838463)⟩,⟨(64236798875823,64264963438093),(64275912108135,64304103044414)⟩⟩
private theorem minor310Cell18Weight36Corner2Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (55400093/400000000 : ℝ)≤minorWeight p (28/25 : ℝ) (22/25 : ℝ) (72991/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight36Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (28/25:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (72991/75000:ℚ))
  have h0 : (((55400093/400000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight36Corner2.range
    (RatInterval.point (28/25:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (72991/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight36Corner3 : MinorBoxPowers := ⟨⟨(14325822567794,14332318146507),(14325822567794,14332318146507)⟩,⟨(14325822567794,14332318146507),(14325822567794,14332318146507)⟩,⟨(9173789436472,9174785836319),(9173789436472,9174785836319)⟩,⟨(13042686188744,13054516434591),(13042686188744,13054516434591)⟩,⟨(94062507460657,94112207728022),(94121116250313,94170861309307)⟩⟩
private theorem minor310Cell18Weight36Corner3Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (55400093/400000000 : ℝ)≤minorWeight p (28/25 : ℝ) (28/25 : ℝ) (72991/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight36Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (28/25:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (72991/75000:ℚ))
  have h0 : (((55400093/400000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight36Corner3.range
    (RatInterval.point (28/25:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (72991/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell18Weight36 (p x y z : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(51791/75000:ℚ), (72991/75000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (55400093/400000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(793/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(51791/75000:ℚ), (72991/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell18Weight36Corner0Sound p hp) (minor310Cell18Weight36Corner1Sound p hp) (minor310Cell18Weight36Corner2Sound p hp) (minor310Cell18Weight36Corner3Sound p hp)


private theorem minor310Cell18Weight37First (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (32209/75000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(44/25 : ℝ)^p) (32209/75000 : ℝ) := by
  let v0 : ℝ := (44/25 : ℝ)
  have h0 : (⟨(44/25:ℚ), (44/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44/25:ℚ)
  let v2 : ℝ := (32209/75000 : ℝ)
  have h2 : (⟨(32209/75000:ℚ), (32209/75000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (32209/75000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(293/250:ℚ), (147/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1043/250:ℚ), (522/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (684872112193/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (32209/75000:ℚ) (682560490917,684872112193)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(12017003231823/2000000000000:ℚ), (60221037447991/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (60085016159115,60221037447991)) (right:=powerIntervalFromScaled (44/25:ℚ) (60085016159115,60221037447991)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(12017003231823/2000000000000:ℚ), (7613238695023/1250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(35209819469241/5000000000000:ℚ), (71625349642777/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(682560490917/10000000000000:ℚ), (684872112193/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (32209/75000:ℚ) (682560490917,684872112193)) (right:=powerIntervalFromScaled (32209/75000:ℚ) (682560490917,684872112193)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(569528473621/2000000000000:ℚ), (1430012970259/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(16889903249491/2500000000000:ℚ), (4298606704667/625000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (16889903249491/2500000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell18Weight37Second (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((32209/75000 : ℝ)^p+(44/25 : ℝ)^p) (32209/75000 : ℝ) := by
  let v0 : ℝ := (32209/75000 : ℝ)
  have h0 : (⟨(32209/75000:ℚ), (32209/75000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (32209/75000:ℚ)
  let v2 : ℝ := (44/25 : ℝ)
  have h2 : (⟨(44/25:ℚ), (44/25:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44/25:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(293/250:ℚ), (147/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1043/250:ℚ), (522/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(682560490917/10000000000000:ℚ), (684872112193/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (32209/75000:ℚ) (682560490917,684872112193)) (right:=powerIntervalFromScaled (32209/75000:ℚ) (682560490917,684872112193)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(12017003231823/2000000000000:ℚ), (60221037447991/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (60085016159115,60221037447991)) (right:=powerIntervalFromScaled (44/25:ℚ) (60085016159115,60221037447991)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(3797973540627/625000000000:ℚ), (7613238695023/1250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(71219599833837/10000000000000:ℚ), (71625349642777/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(569528473621/2000000000000:ℚ), (1430012970259/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(68359573893319/10000000000000:ℚ), (4298606704667/625000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (68359573893319/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell18Weight37Data : MinorBoxPowers := ⟨⟨(682560490917,684872112193),(682560490917,684872112193)⟩,⟨(682560490917,684872112193),(682560490917,684872112193)⟩,⟨(60085016159115,60221037447991),(60085016159115,60221037447991)⟩,⟨(1369677685092,1378970744233),(1369677685092,1378970744233)⟩,⟨(213038046223972,213191681171335),(213860157368023,214014579454997)⟩⟩

private theorem minor310Cell18Weight37 (p x y z : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (32209/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (32209/75000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(44/25 : ℝ)^p) : minorWeight p x y z≤(64728849/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(793/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (32209/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (32209/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(44/25 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell18Weight37First p hp y hy)
  have boundY : minorWeight p (32209/75000 : ℝ) y (44/25 : ℝ)≤minorWeight p (32209/75000 : ℝ) (32209/75000 : ℝ) (44/25 : ℝ) := by
    rw [minorWeight_swap p (32209/75000 : ℝ) y,minorWeight_swap p (32209/75000 : ℝ) (32209/75000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(32209/75000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell18Weight37Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell18Weight37Data) (by decide +kernel) hp
    (RatInterval.point_contains (32209/75000:ℚ)) (RatInterval.point_contains (32209/75000:ℚ)) (RatInterval.point_contains (44/25:ℚ))
  have exactUpper : ((minor310Cell18Weight37Data.range (RatInterval.point (32209/75000:ℚ)) (RatInterval.point (32209/75000:ℚ)) (RatInterval.point (44/25:ℚ))).hi:ℝ)≤
      (((64728849/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell18Weight38First (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (32209/75000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (32209/75000 : ℝ)
  have h2 : (⟨(32209/75000:ℚ), (32209/75000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (32209/75000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(293/250:ℚ), (147/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1043/250:ℚ), (522/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(12017003231823/2000000000000:ℚ), (129535172034777/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (60085016159115,60221037447991)) (right:=powerIntervalFromScaled (56/25:ℚ) (129117977351347,129535172034777)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(12017003231823/2000000000000:ℚ), (129535172034779/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(35209819469241/5000000000000:ℚ), (152333362312901/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(682560490917/10000000000000:ℚ), (684872112193/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (32209/75000:ℚ) (682560490917,684872112193)) (right:=powerIntervalFromScaled (32209/75000:ℚ) (682560490917,684872112193)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(569528473621/2000000000000:ℚ), (1430012970259/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(16889903249491/2500000000000:ℚ), (37371429986199/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (16889903249491/2500000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell18Weight38Second (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((32209/75000 : ℝ)^p+(0 : ℝ)^p) (44/25 : ℝ)≤0 := by
  let v0 : ℝ := (32209/75000 : ℝ)
  have h0 : (⟨(32209/75000:ℚ), (32209/75000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (32209/75000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (44/25 : ℝ)
  have h4 : (⟨(44/25:ℚ), (44/25:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44/25:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(293/250:ℚ), (147/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1043/250:ℚ), (522/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(682560490917/10000000000000:ℚ), (684872112193/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (32209/75000:ℚ) (682560490917,684872112193)) (right:=powerIntervalFromScaled (32209/75000:ℚ) (682560490917,684872112193)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(682560490917/10000000000000:ℚ), (136974422439/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(399980447677/5000000000000:ℚ), (402704801971/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(12017003231823/2000000000000:ℚ), (60221037447991/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (60085016159115,60221037447991)) (right:=powerIntervalFromScaled (44/25:ℚ) (60085016159115,60221037447991)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(250674687415827/10000000000000:ℚ), (251483052382811/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-250683091487457/10000000000000:ℚ), (-49973855562377/2000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-49973855562377/2000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell18Weight38Data : MinorBoxPowers := ⟨⟨(682560490917,684872112193),(682560490917,684872112193)⟩,⟨(60085016159115,60221037447991),(60085016159115,60221037447991)⟩,⟨(0,2),(0,2)⟩,⟨(7195021358410,7203082233425),(7195021358410,7203082233425)⟩,⟨(209066569132543,209216412137027),(209869003882185,210019611622779)⟩⟩

private theorem minor310Cell18Weight38 (p x y z : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (32209/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (32209/75000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(68907069/2000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(793/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (32209/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell18Weight38First p hp y hy)
  have boundY : minorWeight p (32209/75000 : ℝ) y (0 : ℝ)≤minorWeight p (32209/75000 : ℝ) (44/25 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (32209/75000 : ℝ) y,minorWeight_swap p (32209/75000 : ℝ) (44/25 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(44/25 : ℝ)) (by norm_num : 0≤(32209/75000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell18Weight38Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell18Weight38Data) (by decide +kernel) hp
    (RatInterval.point_contains (32209/75000:ℚ)) (RatInterval.point_contains (44/25:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell18Weight38Data.range (RatInterval.point (32209/75000:ℚ)) (RatInterval.point (44/25:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((68907069/2000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell18Weight39Corner0 : MinorBoxPowers := ⟨⟨(4669192777123,4673673580711),(4669192777123,4673673580711)⟩,⟨(4669192777123,4673673580711),(4669192777123,4673673580711)⟩,⟨(40109403565393,40179721112959),(40109403565393,40179721112959)⟩,⟨(5689258198583,5700182862313),(5689258198583,5700182862313)⟩,⟨(147726376336056,147820156122773),(148125623404265,148219750920680)⟩⟩
private theorem minor310Cell18Weight39Corner0Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (34225427/1000000000 : ℝ)≤minorWeight p (59009/75000 : ℝ) (59009/75000 : ℝ) (116209/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight39Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (59009/75000:ℚ))
    (RatInterval.point_contains (59009/75000:ℚ)) (RatInterval.point_contains (116209/75000:ℚ))
  have h0 : (((34225427/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight39Corner0.range
    (RatInterval.point (59009/75000:ℚ)) (RatInterval.point (59009/75000:ℚ))
    (RatInterval.point (116209/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight39Corner1 : MinorBoxPowers := ⟨⟨(4669192777123,4673673580711),(4669192777123,4673673580711)⟩,⟨(40109403565393,40179721112959),(40109403565393,40179721112959)⟩,⟨(40109403565393,40179721112959),(40109403565393,40179721112959)⟩,⟨(12613441484334,12623440540469),(12613441484334,12623440540469)⟩,⟨(367168909280149,367480838583792),(368226997623313,368540075764563)⟩⟩
private theorem minor310Cell18Weight39Corner1Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (34225427/1000000000 : ℝ)≤minorWeight p (59009/75000 : ℝ) (116209/75000 : ℝ) (116209/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight39Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (59009/75000:ℚ))
    (RatInterval.point_contains (116209/75000:ℚ)) (RatInterval.point_contains (116209/75000:ℚ))
  have h0 : (((34225427/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight39Corner1.range
    (RatInterval.point (59009/75000:ℚ)) (RatInterval.point (116209/75000:ℚ))
    (RatInterval.point (116209/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight39Corner2 : MinorBoxPowers := ⟨⟨(40109403565393,40179721112959),(40109403565393,40179721112959)⟩,⟨(4669192777123,4673673580711),(4669192777123,4673673580711)⟩,⟨(40109403565393,40179721112959),(40109403565393,40179721112959)⟩,⟨(12613441484334,12623440540469),(12613441484334,12623440540469)⟩,⟨(367168909280149,367480838583792),(368226997623313,368540075764563)⟩⟩
private theorem minor310Cell18Weight39Corner2Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (34225427/1000000000 : ℝ)≤minorWeight p (116209/75000 : ℝ) (59009/75000 : ℝ) (116209/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight39Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (116209/75000:ℚ))
    (RatInterval.point_contains (59009/75000:ℚ)) (RatInterval.point_contains (116209/75000:ℚ))
  have h0 : (((34225427/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight39Corner2.range
    (RatInterval.point (116209/75000:ℚ)) (RatInterval.point (59009/75000:ℚ))
    (RatInterval.point (116209/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight39Corner3 : MinorBoxPowers := ⟨⟨(40109403565393,40179721112959),(40109403565393,40179721112959)⟩,⟨(40109403565393,40179721112959),(40109403565393,40179721112959)⟩,⟨(40109403565393,40179721112959),(40109403565393,40179721112959)⟩,⟨(27911193363753,28009143813929),(27911193363753,28009143813929)⟩,⟨(660906282112242,661559394438442),(662859502328785,663515006301157)⟩⟩
private theorem minor310Cell18Weight39Corner3Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (34225427/1000000000 : ℝ)≤minorWeight p (116209/75000 : ℝ) (116209/75000 : ℝ) (116209/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight39Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (116209/75000:ℚ))
    (RatInterval.point_contains (116209/75000:ℚ)) (RatInterval.point_contains (116209/75000:ℚ))
  have h0 : (((34225427/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight39Corner3.range
    (RatInterval.point (116209/75000:ℚ)) (RatInterval.point (116209/75000:ℚ))
    (RatInterval.point (116209/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell18Weight39 (p x y z : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(59009/75000:ℚ), (116209/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(59009/75000:ℚ), (116209/75000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(59009/75000:ℚ), (116209/75000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (34225427/1000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(793/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(59009/75000:ℚ), (116209/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell18Weight39Corner0Sound p hp) (minor310Cell18Weight39Corner1Sound p hp) (minor310Cell18Weight39Corner2Sound p hp) (minor310Cell18Weight39Corner3Sound p hp)


private def minor310Cell18Weight40Corner0 : MinorBoxPowers := ⟨⟨(2854816731474,2859327512868),(2854816731474,2859327512868)⟩,⟨(6309038204729,6312699159041),(6309038204729,6312699159041)⟩,⟨(14943312296950,14950883459304),(14943312296950,14950883459304)⟩,⟨(5300832013501,5312288426766),(5300832013501,5312288426766)⟩,⟨(44036979699032,44052367796343),(44085440030568,44100856492807)⟩⟩
private theorem minor310Cell18Weight40Corner0Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (1543327/15625000 : ℝ)≤minorWeight p (16847/25000 : ℝ) (173/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight40Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (16847/25000:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((1543327/15625000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight40Corner0.range
    (RatInterval.point (16847/25000:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight40Corner1 : MinorBoxPowers := ⟨⟨(2854816731474,2859327512868),(2854816731474,2859327512868)⟩,⟨(14943312296950,14950883459304),(14943312296950,14950883459304)⟩,⟨(14943312296950,14950883459304),(14943312296950,14950883459304)⟩,⟨(7296057234234,7303884863219),(7296057234234,7303884863219)⟩,⟨(73757573978963,73792316440471),(73832178051533,73866973253706)⟩⟩
private theorem minor310Cell18Weight40Corner1Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (1543327/15625000 : ℝ)≤minorWeight p (16847/25000 : ℝ) (227/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight40Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (16847/25000:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((1543327/15625000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight40Corner1.range
    (RatInterval.point (16847/25000:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight40Corner2 : MinorBoxPowers := ⟨⟨(9682113684536,9682507621173),(9682113684536,9682507621173)⟩,⟨(6309038204729,6312699159041),(6309038204729,6312699159041)⟩,⟨(14943312296950,14950883459304),(14943312296950,14950883459304)⟩,⟨(8331745982905,8336919847517),(8331745982905,8336919847517)⟩,⟨(67029964965711,67060026874547),(67072412048758,67102503005819)⟩⟩
private theorem minor310Cell18Weight40Corner2Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (1543327/15625000 : ℝ)≤minorWeight p (24747/25000 : ℝ) (173/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight40Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (24747/25000:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((1543327/15625000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight40Corner2.range
    (RatInterval.point (24747/25000:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight40Corner3 : MinorBoxPowers := ⟨⟨(9682113684536,9682507621173),(9682113684536,9682507621173)⟩,⟨(14943312296950,14950883459304),(14943312296950,14950883459304)⟩,⟨(14943312296950,14950883459304),(14943312296950,14950883459304)⟩,⟨(11462461709221,11467802676553),(11462461709221,11467802676553)⟩,⟨(101480836407221,101536272818721),(101547974654603,101603463578698)⟩⟩
private theorem minor310Cell18Weight40Corner3Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (1543327/15625000 : ℝ)≤minorWeight p (24747/25000 : ℝ) (227/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight40Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (24747/25000:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((1543327/15625000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight40Corner3.range
    (RatInterval.point (24747/25000:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell18Weight40 (p x y z : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(16847/25000:ℚ), (24747/25000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1543327/15625000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(793/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell18Weight40Corner0Sound p hp) (minor310Cell18Weight40Corner1Sound p hp) (minor310Cell18Weight40Corner2Sound p hp) (minor310Cell18Weight40Corner3Sound p hp)


private def minor310Cell18Weight41Corner0 : MinorBoxPowers := ⟨⟨(6309038204729,6312699159041),(6309038204729,6312699159041)⟩,⟨(6309038204729,6312699159041),(6309038204729,6312699159041)⟩,⟨(9682113684536,9682507621173),(9682113684536,9682507621173)⟩,⟨(7109873680002,7118127386437),(7109873680002,7118127386437)⟩,⟨(38619788433883,38632088436453),(38642303309238,38654615791988)⟩⟩
private theorem minor310Cell18Weight41Corner0Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (662173491/5000000000 : ℝ)≤minorWeight p (173/200 : ℝ) (173/200 : ℝ) (24747/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight41Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (173/200:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (24747/25000:ℚ))
  have h0 : (((662173491/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight41Corner0.range
    (RatInterval.point (173/200:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (24747/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight41Corner1 : MinorBoxPowers := ⟨⟨(6309038204729,6312699159041),(6309038204729,6312699159041)⟩,⟨(14943312296950,14950883459304),(14943312296950,14950883459304)⟩,⟨(9682113684536,9682507621173),(9682113684536,9682507621173)⟩,⟨(9786019471160,9786739479415),(9786019471160,9786739479415)⟩,⟨(67029964965711,67060026874547),(67072412048758,67102503005819)⟩⟩
private theorem minor310Cell18Weight41Corner1Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (662173491/5000000000 : ℝ)≤minorWeight p (173/200 : ℝ) (227/200 : ℝ) (24747/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight41Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (173/200:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (24747/25000:ℚ))
  have h0 : (((662173491/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight41Corner1.range
    (RatInterval.point (173/200:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (24747/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight41Corner2 : MinorBoxPowers := ⟨⟨(14943312296950,14950883459304),(14943312296950,14950883459304)⟩,⟨(6309038204729,6312699159041),(6309038204729,6312699159041)⟩,⟨(9682113684536,9682507621173),(9682113684536,9682507621173)⟩,⟨(9786019471160,9786739479415),(9786019471160,9786739479415)⟩,⟨(67029964965711,67060026874547),(67072412048758,67102503005819)⟩⟩
private theorem minor310Cell18Weight41Corner2Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (662173491/5000000000 : ℝ)≤minorWeight p (227/200 : ℝ) (173/200 : ℝ) (24747/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight41Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (227/200:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (24747/25000:ℚ))
  have h0 : (((662173491/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight41Corner2.range
    (RatInterval.point (227/200:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (24747/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight41Corner3 : MinorBoxPowers := ⟨⟨(14943312296950,14950883459304),(14943312296950,14950883459304)⟩,⟨(14943312296950,14950883459304),(14943312296950,14950883459304)⟩,⟨(9682113684536,9682507621173),(9682113684536,9682507621173)⟩,⟨(13455824044455,13469462524953),(13455824044455,13469462524953)⟩,⟨(101480836407221,101536272818721),(101547974654603,101603463578698)⟩⟩
private theorem minor310Cell18Weight41Corner3Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (662173491/5000000000 : ℝ)≤minorWeight p (227/200 : ℝ) (227/200 : ℝ) (24747/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight41Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (227/200:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (24747/25000:ℚ))
  have h0 : (((662173491/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight41Corner3.range
    (RatInterval.point (227/200:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (24747/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell18Weight41 (p x y z : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(16847/25000:ℚ), (24747/25000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (662173491/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(793/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(16847/25000:ℚ), (24747/25000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell18Weight41Corner0Sound p hp) (minor310Cell18Weight41Corner1Sound p hp) (minor310Cell18Weight41Corner2Sound p hp) (minor310Cell18Weight41Corner3Sound p hp)


private theorem minor310Cell18Weight42First (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (1441/3125:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(173/100 : ℝ)^p) (1441/3125 : ℝ) := by
  let v0 : ℝ := (173/100 : ℝ)
  have h0 : (⟨(173/100:ℚ), (173/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (173/100:ℚ)
  let v2 : ℝ := (1441/3125 : ℝ)
  have h2 : (⟨(1441/3125:ℚ), (1441/3125:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1441/3125:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(293/250:ℚ), (147/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1043/250:ℚ), (522/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (429129017893/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (1441/3125:ℚ) (855604646098,858258035786)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(28448033025169/5000000000000:ℚ), (7127618338411/1250000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (56896066050338,57020946707288)) (right:=powerIntervalFromScaled (173/100:ℚ) (56896066050338,57020946707288)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(28448033025169/5000000000000:ℚ), (28939602371537/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(16670547352749/2500000000000:ℚ), (531765193577/78125000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(427802323049/5000000000000:ℚ), (429129017893/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1441/3125:ℚ) (855604646098,858258035786)) (right:=powerIntervalFromScaled (1441/3125:ℚ) (855604646098,858258035786)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(22309891147/62500000000:ℚ), (3584085557443/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(63098103853553/10000000000000:ℚ), (2015511318573/312500000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (63098103853553/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell18Weight42Second (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((1441/3125 : ℝ)^p+(173/100 : ℝ)^p) (1441/3125 : ℝ) := by
  let v0 : ℝ := (1441/3125 : ℝ)
  have h0 : (⟨(1441/3125:ℚ), (1441/3125:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1441/3125:ℚ)
  let v2 : ℝ := (173/100 : ℝ)
  have h2 : (⟨(173/100:ℚ), (173/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (173/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(293/250:ℚ), (147/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1043/250:ℚ), (522/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(427802323049/5000000000000:ℚ), (429129017893/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1441/3125:ℚ) (855604646098,858258035786)) (right:=powerIntervalFromScaled (1441/3125:ℚ) (855604646098,858258035786)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(28448033025169/5000000000000:ℚ), (7127618338411/1250000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (56896066050338,57020946707288)) (right:=powerIntervalFromScaled (173/100:ℚ) (56896066050338,57020946707288)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(14437917674109/2500000000000:ℚ), (28939602371537/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(33842479028111/5000000000000:ℚ), (531765193577/78125000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(22309891147/62500000000:ℚ), (3584085557443/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(64100872498779/10000000000000:ℚ), (2015511318573/312500000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (64100872498779/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell18Weight42Data : MinorBoxPowers := ⟨⟨(855604646098,858258035786),(855604646098,858258035786)⟩,⟨(855604646098,858258035786),(855604646098,858258035786)⟩,⟨(56896066050338,57020946707288),(56896066050338,57020946707288)⟩,⟨(1619162481058,1629220703187),(1619162481058,1629220703187)⟩,⟨(196697937385043,196836086494972),(197434620490024,197573461067579)⟩⟩

private theorem minor310Cell18Weight42 (p x y z : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (1441/3125:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (1441/3125:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(173/100 : ℝ)^p) : minorWeight p x y z≤(82828561/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(793/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (1441/3125:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (1441/3125:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(173/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell18Weight42First p hp y hy)
  have boundY : minorWeight p (1441/3125 : ℝ) y (173/100 : ℝ)≤minorWeight p (1441/3125 : ℝ) (1441/3125 : ℝ) (173/100 : ℝ) := by
    rw [minorWeight_swap p (1441/3125 : ℝ) y,minorWeight_swap p (1441/3125 : ℝ) (1441/3125 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(1441/3125 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell18Weight42Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell18Weight42Data) (by decide +kernel) hp
    (RatInterval.point_contains (1441/3125:ℚ)) (RatInterval.point_contains (1441/3125:ℚ)) (RatInterval.point_contains (173/100:ℚ))
  have exactUpper : ((minor310Cell18Weight42Data.range (RatInterval.point (1441/3125:ℚ)) (RatInterval.point (1441/3125:ℚ)) (RatInterval.point (173/100:ℚ))).hi:ℝ)≤
      (((82828561/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell18Weight43First (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (1441/3125 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (1441/3125 : ℝ)
  have h2 : (⟨(1441/3125:ℚ), (1441/3125:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1441/3125:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(293/250:ℚ), (147/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1043/250:ℚ), (522/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(28448033025169/5000000000000:ℚ), (135125751548077/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (56896066050338,57020946707288)) (right:=powerIntervalFromScaled (227/100:ℚ) (134683383769486,135125751548077)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(28448033025169/5000000000000:ℚ), (135125751548079/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(16670547352749/2500000000000:ℚ), (158907883820541/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(427802323049/5000000000000:ℚ), (429129017893/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1441/3125:ℚ) (855604646098,858258035786)) (right:=powerIntervalFromScaled (1441/3125:ℚ) (855604646098,858258035786)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(22309891147/62500000000:ℚ), (3584085557443/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(63098103853553/10000000000000:ℚ), (155338301237021/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (63098103853553/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell18Weight43Second (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((1441/3125 : ℝ)^p+(0 : ℝ)^p) (173/100 : ℝ)≤0 := by
  let v0 : ℝ := (1441/3125 : ℝ)
  have h0 : (⟨(1441/3125:ℚ), (1441/3125:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1441/3125:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (173/100 : ℝ)
  have h4 : (⟨(173/100:ℚ), (173/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (173/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(293/250:ℚ), (147/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1043/250:ℚ), (522/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(427802323049/5000000000000:ℚ), (429129017893/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1441/3125:ℚ) (855604646098,858258035786)) (right:=powerIntervalFromScaled (1441/3125:ℚ) (855604646098,858258035786)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(427802323049/5000000000000:ℚ), (214564508947/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(501384322613/5000000000000:ℚ), (1009311450087/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(28448033025169/5000000000000:ℚ), (7127618338411/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (56896066050338,57020946707288)) (right:=powerIntervalFromScaled (173/100:ℚ) (56896066050338,57020946707288)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(23737038756201/1000000000000:ℚ), (47623894689927/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-237116704804409/10000000000000:ℚ), (-236361076111923/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-236361076111923/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell18Weight43Data : MinorBoxPowers := ⟨⟨(855604646098,858258035786),(855604646098,858258035786)⟩,⟨(56896066050338,57020946707288),(56896066050338,57020946707288)⟩,⟨(0,2),(0,2)⟩,⟨(7666328650196,7673261394556),(7666328650196,7673261394556)⟩,⟨(191884280181452,192017927215454),(192598714667111,192733028108158)⟩⟩

private theorem minor310Cell18Weight43 (p x y z : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (1441/3125:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (1441/3125:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(3124141/78125000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(793/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (1441/3125:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell18Weight43First p hp y hy)
  have boundY : minorWeight p (1441/3125 : ℝ) y (0 : ℝ)≤minorWeight p (1441/3125 : ℝ) (173/100 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (1441/3125 : ℝ) y,minorWeight_swap p (1441/3125 : ℝ) (173/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(173/100 : ℝ)) (by norm_num : 0≤(1441/3125 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell18Weight43Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell18Weight43Data) (by decide +kernel) hp
    (RatInterval.point_contains (1441/3125:ℚ)) (RatInterval.point_contains (173/100:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell18Weight43Data.range (RatInterval.point (1441/3125:ℚ)) (RatInterval.point (173/100:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((3124141/78125000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell18Weight44Corner0 : MinorBoxPowers := ⟨⟨(3845064214447,3849695581219),(3845064214447,3849695581219)⟩,⟨(3845064214447,3849695581219),(3845064214447,3849695581219)⟩,⟨(44068055865340,44150553594644),(44068055865340,44150553594644)⟩,⟨(4927182330399,4939059027538),(4927182330399,4939059027538)⟩,⟨(159540187404051,159644361397843),(160016995268355,160121593213351)⟩⟩
private theorem minor310Cell18Weight44Corner0Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (288071489/10000000000 : ℝ)≤minorWeight p (18503/25000 : ℝ) (18503/25000 : ℝ) (39903/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight44Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (18503/25000:ℚ))
    (RatInterval.point_contains (18503/25000:ℚ)) (RatInterval.point_contains (39903/25000:ℚ))
  have h0 : (((288071489/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight44Corner0.range
    (RatInterval.point (18503/25000:ℚ)) (RatInterval.point (18503/25000:ℚ))
    (RatInterval.point (39903/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight44Corner1 : MinorBoxPowers := ⟨⟨(3845064214447,3849695581219),(3845064214447,3849695581219)⟩,⟨(44068055865340,44150553594644),(44068055865340,44150553594644)⟩,⟨(44068055865340,44150553594644),(44068055865340,44150553594644)⟩,⟨(12156678198402,12164783701799),(12156678198402,12164783701799)⟩,⟨(420323445784590,420693937367218),(421630177793265,422002129900929)⟩⟩
private theorem minor310Cell18Weight44Corner1Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (288071489/10000000000 : ℝ)≤minorWeight p (18503/25000 : ℝ) (39903/25000 : ℝ) (39903/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight44Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (18503/25000:ℚ))
    (RatInterval.point_contains (39903/25000:ℚ)) (RatInterval.point_contains (39903/25000:ℚ))
  have h0 : (((288071489/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight44Corner1.range
    (RatInterval.point (18503/25000:ℚ)) (RatInterval.point (39903/25000:ℚ))
    (RatInterval.point (39903/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight44Corner2 : MinorBoxPowers := ⟨⟨(44068055865340,44150553594644),(44068055865340,44150553594644)⟩,⟨(3845064214447,3849695581219),(3845064214447,3849695581219)⟩,⟨(44068055865340,44150553594644),(44068055865340,44150553594644)⟩,⟨(12156678198402,12164783701799),(12156678198402,12164783701799)⟩,⟨(420323445784590,420693937367218),(421630177793265,422002129900929)⟩⟩
private theorem minor310Cell18Weight44Corner2Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (288071489/10000000000 : ℝ)≤minorWeight p (39903/25000 : ℝ) (18503/25000 : ℝ) (39903/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight44Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (39903/25000:ℚ))
    (RatInterval.point_contains (18503/25000:ℚ)) (RatInterval.point_contains (39903/25000:ℚ))
  have h0 : (((288071489/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight44Corner2.range
    (RatInterval.point (39903/25000:ℚ)) (RatInterval.point (18503/25000:ℚ))
    (RatInterval.point (39903/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight44Corner3 : MinorBoxPowers := ⟨⟨(44068055865340,44150553594644),(44068055865340,44150553594644)⟩,⟨(44068055865340,44150553594644),(44068055865340,44150553594644)⟩,⟨(44068055865340,44150553594644),(44068055865340,44150553594644)⟩,⟨(29921655925876,30033790630903),(29921655925876,30033790630903)⟩,⟨(774476448831727,775270765020950),(776920654807073,777718055353004)⟩⟩
private theorem minor310Cell18Weight44Corner3Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (288071489/10000000000 : ℝ)≤minorWeight p (39903/25000 : ℝ) (39903/25000 : ℝ) (39903/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight44Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (39903/25000:ℚ))
    (RatInterval.point_contains (39903/25000:ℚ)) (RatInterval.point_contains (39903/25000:ℚ))
  have h0 : (((288071489/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight44Corner3.range
    (RatInterval.point (39903/25000:ℚ)) (RatInterval.point (39903/25000:ℚ))
    (RatInterval.point (39903/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell18Weight44 (p x y z : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(18503/25000:ℚ), (39903/25000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(18503/25000:ℚ), (39903/25000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(18503/25000:ℚ), (39903/25000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (288071489/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(793/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(18503/25000:ℚ), (39903/25000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell18Weight44Corner0Sound p hp) (minor310Cell18Weight44Corner1Sound p hp) (minor310Cell18Weight44Corner2Sound p hp) (minor310Cell18Weight44Corner3Sound p hp)


private def minor310Cell18Weight45Corner0 : MinorBoxPowers := ⟨⟨(2636546391563,2640976835439),(2636546391563,2640976835439)⟩,⟨(5968078241037,5971959205111),(5968078241037,5971959205111)⟩,⟨(15578783775538,15587495494769),(15578783775538,15587495494769)⟩,⟨(5042191578142,5053948842025),(5042191578142,5053948842025)⟩,⟨(44271869430170,44287395130746),(44324384942928,44339941448430)⟩⟩
private theorem minor310Cell18Weight45Corner0Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (923336009/10000000000 : ℝ)≤minorWeight p (49291/75000 : ℝ) (17/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight45Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (49291/75000:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((923336009/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight45Corner0.range
    (RatInterval.point (49291/75000:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight45Corner1 : MinorBoxPowers := ⟨⟨(2636546391563,2640976835439),(2636546391563,2640976835439)⟩,⟨(15578783775538,15587495494769),(15578783775538,15587495494769)⟩,⟨(15578783775538,15587495494769),(15578783775538,15587495494769)⟩,⟨(7194545214721,7202607177590),(7194545214721,7202607177590)⟩,⟨(77796575643618,77834198576851),(77881352522856,77919036455066)⟩⟩
private theorem minor310Cell18Weight45Corner1Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (923336009/10000000000 : ℝ)≤minorWeight p (49291/75000 : ℝ) (23/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight45Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (49291/75000:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((923336009/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight45Corner1.range
    (RatInterval.point (49291/75000:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight45Corner2 : MinorBoxPowers := ⟨⟨(10209140441755,10209406917290),(10209140441755,10209406917290)⟩,⟨(5968078241037,5971959205111),(5968078241037,5971959205111)⟩,⟨(15578783775538,15587495494769),(15578783775538,15587495494769)⟩,⟨(8323947657385,8329143208383),(8323947657385,8329143208383)⟩,⟨(70056234484670,70088383038094),(70104034385796,70136216148666)⟩⟩
private theorem minor310Cell18Weight45Corner2Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (923336009/10000000000 : ℝ)≤minorWeight p (75491/75000 : ℝ) (17/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight45Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (75491/75000:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((923336009/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight45Corner2.range
    (RatInterval.point (75491/75000:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight45Corner3 : MinorBoxPowers := ⟨⟨(10209140441755,10209406917290),(10209140441755,10209406917290)⟩,⟨(15578783775538,15587495494769),(15578783775538,15587495494769)⟩,⟨(15578783775538,15587495494769),(15578783775538,15587495494769)⟩,⟨(11870232274022,11877180162224),(11870232274022,11877180162224)⟩,⟨(109369809844754,109431486569601),(109448617619794,109510357376743)⟩⟩
private theorem minor310Cell18Weight45Corner3Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (923336009/10000000000 : ℝ)≤minorWeight p (75491/75000 : ℝ) (23/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight45Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (75491/75000:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((923336009/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight45Corner3.range
    (RatInterval.point (75491/75000:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell18Weight45 (p x y z : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(49291/75000:ℚ), (75491/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (923336009/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(793/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell18Weight45Corner0Sound p hp) (minor310Cell18Weight45Corner1Sound p hp) (minor310Cell18Weight45Corner2Sound p hp) (minor310Cell18Weight45Corner3Sound p hp)


private def minor310Cell18Weight46Corner0 : MinorBoxPowers := ⟨⟨(5968078241037,5971959205111),(5968078241037,5971959205111)⟩,⟨(5968078241037,5971959205111),(5968078241037,5971959205111)⟩,⟨(10209140441755,10209406917290),(10209140441755,10209406917290)⟩,⟨(6823281884297,6832158953557),(6823281884297,6832158953557)⟩,⟨(38168938402048,38180989148726),(38192253913424,38204317519596)⟩⟩
private theorem minor310Cell18Weight46Corner0Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (1267128157/10000000000 : ℝ)≤minorWeight p (17/20 : ℝ) (17/20 : ℝ) (75491/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight46Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (17/20:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (75491/75000:ℚ))
  have h0 : (((1267128157/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight46Corner0.range
    (RatInterval.point (17/20:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (75491/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight46Corner1 : MinorBoxPowers := ⟨⟨(5968078241037,5971959205111),(5968078241037,5971959205111)⟩,⟨(15578783775538,15587495494769),(15578783775538,15587495494769)⟩,⟨(10209140441755,10209406917290),(10209140441755,10209406917290)⟩,⟨(9735927179398,9736813461216),(9735927179398,9736813461216)⟩,⟨(70056234484670,70088383038094),(70104034385796,70136216148666)⟩⟩
private theorem minor310Cell18Weight46Corner1Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (1267128157/10000000000 : ℝ)≤minorWeight p (17/20 : ℝ) (23/20 : ℝ) (75491/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight46Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (17/20:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (75491/75000:ℚ))
  have h0 : (((1267128157/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight46Corner1.range
    (RatInterval.point (17/20:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (75491/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight46Corner2 : MinorBoxPowers := ⟨⟨(15578783775538,15587495494769),(15578783775538,15587495494769)⟩,⟨(5968078241037,5971959205111),(5968078241037,5971959205111)⟩,⟨(10209140441755,10209406917290),(10209140441755,10209406917290)⟩,⟨(9735927179398,9736813461216),(9735927179398,9736813461216)⟩,⟨(70056234484670,70088383038094),(70104034385796,70136216148666)⟩⟩
private theorem minor310Cell18Weight46Corner2Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (1267128157/10000000000 : ℝ)≤minorWeight p (23/20 : ℝ) (17/20 : ℝ) (75491/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight46Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (23/20:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (75491/75000:ℚ))
  have h0 : (((1267128157/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight46Corner2.range
    (RatInterval.point (23/20:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (75491/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight46Corner3 : MinorBoxPowers := ⟨⟨(15578783775538,15587495494769),(15578783775538,15587495494769)⟩,⟨(15578783775538,15587495494769),(15578783775538,15587495494769)⟩,⟨(10209140441755,10209406917290),(10209140441755,10209406917290)⟩,⟨(13876365731968,13891889511511),(13876365731968,13891889511511)⟩,⟨(109369809844754,109431486569601),(109448617619794,109510357376743)⟩⟩
private theorem minor310Cell18Weight46Corner3Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (1267128157/10000000000 : ℝ)≤minorWeight p (23/20 : ℝ) (23/20 : ℝ) (75491/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight46Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (23/20:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (75491/75000:ℚ))
  have h0 : (((1267128157/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight46Corner3.range
    (RatInterval.point (23/20:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (75491/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell18Weight46 (p x y z : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(49291/75000:ℚ), (75491/75000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1267128157/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(793/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(49291/75000:ℚ), (75491/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell18Weight46Corner0Sound p hp) (minor310Cell18Weight46Corner1Sound p hp) (minor310Cell18Weight46Corner2Sound p hp) (minor310Cell18Weight46Corner3Sound p hp)


private theorem minor310Cell18Weight47First (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (36959/75000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(17/10 : ℝ)^p) (36959/75000 : ℝ) := by
  let v0 : ℝ := (17/10 : ℝ)
  have h0 : (⟨(17/10:ℚ), (17/10:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17/10:ℚ)
  let v2 : ℝ := (36959/75000 : ℝ)
  have h2 : (⟨(36959/75000:ℚ), (36959/75000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (36959/75000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(293/250:ℚ), (147/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1043/250:ℚ), (522/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (529766130723/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (36959/75000:ℚ) (1056537267830,1059532261446)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(26912496289111/5000000000000:ℚ), (134848395383/25000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (53824992578222,53939358153200)) (right:=powerIntervalFromScaled (17/10:ℚ) (53824992578222,53939358153200)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(26912496289111/5000000000000:ℚ), (27499445207323/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(15770722825419/2500000000000:ℚ), (8084836890953/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(105653726783/1000000000000:ℚ), (529766130723/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (36959/75000:ℚ) (1056537267830,1059532261446)) (right:=powerIntervalFromScaled (36959/75000:ℚ) (1056537267830,1059532261446)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(2203936740693/5000000000000:ℚ), (4424606723799/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(58658284577877/10000000000000:ℚ), (30135410823119/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (58658284577877/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell18Weight47Second (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((36959/75000 : ℝ)^p+(17/10 : ℝ)^p) (36959/75000 : ℝ) := by
  let v0 : ℝ := (36959/75000 : ℝ)
  have h0 : (⟨(36959/75000:ℚ), (36959/75000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (36959/75000:ℚ)
  let v2 : ℝ := (17/10 : ℝ)
  have h2 : (⟨(17/10:ℚ), (17/10:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17/10:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(293/250:ℚ), (147/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1043/250:ℚ), (522/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(105653726783/1000000000000:ℚ), (529766130723/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (36959/75000:ℚ) (1056537267830,1059532261446)) (right:=powerIntervalFromScaled (36959/75000:ℚ) (1056537267830,1059532261446)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(26912496289111/5000000000000:ℚ), (134848395383/25000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (53824992578222,53939358153200)) (right:=powerIntervalFromScaled (17/10:ℚ) (53824992578222,53939358153200)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(13720382461513/2500000000000:ℚ), (27499445207323/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(16080288244893/2500000000000:ℚ), (8084836890953/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(2203936740693/5000000000000:ℚ), (4424606723799/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(59896546255773/10000000000000:ℚ), (30135410823119/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (59896546255773/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell18Weight47Data : MinorBoxPowers := ⟨⟨(1056537267830,1059532261446),(1056537267830,1059532261446)⟩,⟨(1056537267830,1059532261446),(1056537267830,1059532261446)⟩,⟨(53824992578222,53939358153200),(53824992578222,53939358153200)⟩,⟨(1892926918200,1903673987263),(1892926918200,1903673987263)⟩,⟨(181841820838321,181966168017503),(182501458557345,182626412658519)⟩⟩

private theorem minor310Cell18Weight47 (p x y z : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (36959/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (36959/75000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(17/10 : ℝ)^p) : minorWeight p x y z≤(104688459/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(793/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (36959/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (36959/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(17/10 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell18Weight47First p hp y hy)
  have boundY : minorWeight p (36959/75000 : ℝ) y (17/10 : ℝ)≤minorWeight p (36959/75000 : ℝ) (36959/75000 : ℝ) (17/10 : ℝ) := by
    rw [minorWeight_swap p (36959/75000 : ℝ) y,minorWeight_swap p (36959/75000 : ℝ) (36959/75000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(36959/75000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell18Weight47Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell18Weight47Data) (by decide +kernel) hp
    (RatInterval.point_contains (36959/75000:ℚ)) (RatInterval.point_contains (36959/75000:ℚ)) (RatInterval.point_contains (17/10:ℚ))
  have exactUpper : ((minor310Cell18Weight47Data.range (RatInterval.point (36959/75000:ℚ)) (RatInterval.point (36959/75000:ℚ)) (RatInterval.point (17/10:ℚ))).hi:ℝ)≤
      (((104688459/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private theorem minor310Cell18Weight48First (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (36959/75000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (36959/75000 : ℝ)
  have h2 : (⟨(36959/75000:ℚ), (36959/75000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (36959/75000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(293/250:ℚ), (147/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1043/250:ℚ), (522/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(26912496289111/5000000000000:ℚ), (140879436938703/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (53824992578222,53939358153200)) (right:=powerIntervalFromScaled (23/10:ℚ) (140410858864991,140879436938703)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(26912496289111/5000000000000:ℚ), (28175887387741/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(15770722825419/2500000000000:ℚ), (82837108919959/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(105653726783/1000000000000:ℚ), (529766130723/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (36959/75000:ℚ) (1056537267830,1059532261446)) (right:=powerIntervalFromScaled (36959/75000:ℚ) (1056537267830,1059532261446)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(2203936740693/5000000000000:ℚ), (4424606723799/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(58658284577877/10000000000000:ℚ), (40316586089633/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (58658284577877/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell18Weight48Second (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((36959/75000 : ℝ)^p+(0 : ℝ)^p) (17/10 : ℝ)≤0 := by
  let v0 : ℝ := (36959/75000 : ℝ)
  have h0 : (⟨(36959/75000:ℚ), (36959/75000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (36959/75000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (17/10 : ℝ)
  have h4 : (⟨(17/10:ℚ), (17/10:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17/10:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(293/250:ℚ), (147/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1043/250:ℚ), (522/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(105653726783/1000000000000:ℚ), (529766130723/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (36959/75000:ℚ) (1056537267830,1059532261446)) (right:=powerIntervalFromScaled (36959/75000:ℚ) (1056537267830,1059532261446)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(105653726783/1000000000000:ℚ), (132441532681/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(154782709737/1250000000000:ℚ), (1246009939463/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(26912496289111/5000000000000:ℚ), (134848395383/25000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (53824992578222,53939358153200)) (right:=powerIntervalFromScaled (17/10:ℚ) (53824992578222,53939358153200)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(112278934518171/5000000000000:ℚ), (56312689911941/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-56003124492467/2500000000000:ℚ), (-223311859096879/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-223311859096879/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell18Weight48Data : MinorBoxPowers := ⟨⟨(1056537267830,1059532261446),(1056537267830,1059532261446)⟩,⟨(53824992578222,53939358153200),(53824992578222,53939358153200)⟩,⟨(0,2),(0,2)⟩,⟨(8120351994559,8126104886549),(8120351994559,8126104886549)⟩,⟨(176092967276228,176212049150798),(176727843486852,176847504687992)⟩⟩

private theorem minor310Cell18Weight48 (p x y z : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (36959/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (36959/75000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(115366687/2500000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(793/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (36959/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell18Weight48First p hp y hy)
  have boundY : minorWeight p (36959/75000 : ℝ) y (0 : ℝ)≤minorWeight p (36959/75000 : ℝ) (17/10 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (36959/75000 : ℝ) y,minorWeight_swap p (36959/75000 : ℝ) (17/10 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(17/10 : ℝ)) (by norm_num : 0≤(36959/75000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell18Weight48Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell18Weight48Data) (by decide +kernel) hp
    (RatInterval.point_contains (36959/75000:ℚ)) (RatInterval.point_contains (17/10:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell18Weight48Data.range (RatInterval.point (36959/75000:ℚ)) (RatInterval.point (17/10:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((115366687/2500000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell18Weight49Corner0 : MinorBoxPowers := ⟨⟨(3126588704238,3131170275765),(3126588704238,3131170275765)⟩,⟨(3126588704238,3131170275765),(3126588704238,3131170275765)⟩,⟨(48286248948291,48382220210379),(48286248948291,48382220210379)⟩,⟨(4227392267630,4239790630493),(4227392267630,4239790630493)⟩,⟨(174247619944713,174365021006547),(174813886477442,174931802828418)⟩⟩
private theorem minor310Cell18Weight49Corner0Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (60241971/2500000000 : ℝ)≤minorWeight p (52009/75000 : ℝ) (52009/75000 : ℝ) (123209/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight49Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (52009/75000:ℚ))
    (RatInterval.point_contains (52009/75000:ℚ)) (RatInterval.point_contains (123209/75000:ℚ))
  have h0 : (((60241971/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight49Corner0.range
    (RatInterval.point (52009/75000:ℚ)) (RatInterval.point (52009/75000:ℚ))
    (RatInterval.point (123209/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight49Corner1 : MinorBoxPowers := ⟨⟨(3126588704238,3131170275765),(3126588704238,3131170275765)⟩,⟨(48286248948291,48382220210379),(48286248948291,48382220210379)⟩,⟨(48286248948291,48382220210379),(48286248948291,48382220210379)⟩,⟨(11650198788873,11656273511381),(11650198788873,11656273511381)⟩,⟨(481433674010832,481873446407544),(483033553590793,483475165442293)⟩⟩
private theorem minor310Cell18Weight49Corner1Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (60241971/2500000000 : ℝ)≤minorWeight p (52009/75000 : ℝ) (123209/75000 : ℝ) (123209/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight49Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (52009/75000:ℚ))
    (RatInterval.point_contains (123209/75000:ℚ)) (RatInterval.point_contains (123209/75000:ℚ))
  have h0 : (((60241971/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight49Corner1.range
    (RatInterval.point (52009/75000:ℚ)) (RatInterval.point (123209/75000:ℚ))
    (RatInterval.point (123209/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight49Corner2 : MinorBoxPowers := ⟨⟨(48286248948291,48382220210379),(48286248948291,48382220210379)⟩,⟨(3126588704238,3131170275765),(3126588704238,3131170275765)⟩,⟨(48286248948291,48382220210379),(48286248948291,48382220210379)⟩,⟨(11650198788873,11656273511381),(11650198788873,11656273511381)⟩,⟨(481433674010832,481873446407544),(483033553590793,483475165442293)⟩⟩
private theorem minor310Cell18Weight49Corner2Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (60241971/2500000000 : ℝ)≤minorWeight p (123209/75000 : ℝ) (52009/75000 : ℝ) (123209/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight49Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (123209/75000:ℚ))
    (RatInterval.point_contains (52009/75000:ℚ)) (RatInterval.point_contains (123209/75000:ℚ))
  have h0 : (((60241971/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight49Corner2.range
    (RatInterval.point (123209/75000:ℚ)) (RatInterval.point (52009/75000:ℚ))
    (RatInterval.point (123209/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight49Corner3 : MinorBoxPowers := ⟨⟨(48286248948291,48382220210379),(48286248948291,48382220210379)⟩,⟨(48286248948291,48382220210379),(48286248948291,48382220210379)⟩,⟨(48286248948291,48382220210379),(48286248948291,48382220210379)⟩,⟨(32012696769544,32140076806318),(32012696769544,32140076806318)⟩,⟨(903424245259988,904383636588729),(906451424352706,907414745776905)⟩⟩
private theorem minor310Cell18Weight49Corner3Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (60241971/2500000000 : ℝ)≤minorWeight p (123209/75000 : ℝ) (123209/75000 : ℝ) (123209/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight49Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (123209/75000:ℚ))
    (RatInterval.point_contains (123209/75000:ℚ)) (RatInterval.point_contains (123209/75000:ℚ))
  have h0 : (((60241971/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight49Corner3.range
    (RatInterval.point (123209/75000:ℚ)) (RatInterval.point (123209/75000:ℚ))
    (RatInterval.point (123209/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell18Weight49 (p x y z : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(52009/75000:ℚ), (123209/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(52009/75000:ℚ), (123209/75000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(52009/75000:ℚ), (123209/75000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (60241971/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(793/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(52009/75000:ℚ), (123209/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell18Weight49Corner0Sound p hp) (minor310Cell18Weight49Corner1Sound p hp) (minor310Cell18Weight49Corner2Sound p hp) (minor310Cell18Weight49Corner3Sound p hp)


private def minor310Cell18Weight50Corner0 : MinorBoxPowers := ⟨⟨(2429994345591,2434327806590),(2429994345591,2434327806590)⟩,⟨(5639962886457,5644032426563),(5639962886457,5644032426563)⟩,⟨(16232515836654,16242435055950),(16232515836654,16242435055950)⟩,⟨(4790788596913,4802795092157),(4790788596913,4802795092157)⟩,⟨(44639708254021,44655450032063),(44696422782839,44712197940120)⟩⟩
private theorem minor310Cell18Weight50Corner0Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (172343331/2000000000 : ℝ)≤minorWeight p (48041/75000 : ℝ) (167/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight50Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (48041/75000:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((172343331/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight50Corner0.range
    (RatInterval.point (48041/75000:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight50Corner1 : MinorBoxPowers := ⟨⟨(2429994345591,2434327806590),(2429994345591,2434327806590)⟩,⟨(16232515836654,16242435055950),(16232515836654,16242435055950)⟩,⟨(16232515836654,16242435055950),(16232515836654,16242435055950)⟩,⟨(7087662027918,7095965468974),(7087662027918,7095965468974)⟩,⟨(82113815260424,82154571738820),(82209666941769,82250493609536)⟩⟩
private theorem minor310Cell18Weight50Corner1Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (172343331/2000000000 : ℝ)≤minorWeight p (48041/75000 : ℝ) (233/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight50Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (48041/75000:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((172343331/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight50Corner1.range
    (RatInterval.point (48041/75000:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight50Corner2 : MinorBoxPowers := ⟨⟨(10755058004977,10756045278671),(10755058004977,10756045278671)⟩,⟨(5639962886457,5644032426563),(5639962886457,5644032426563)⟩,⟨(16232515836654,16242435055950),(16232515836654,16242435055950)⟩,⟨(8310430760585,8315663842044),(8310430760585,8315663842044)⟩,⟨(73325790941452,73360228508030),(73382502393992,73416979972093)⟩⟩
private theorem minor310Cell18Weight50Corner2Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (172343331/2000000000 : ℝ)≤minorWeight p (76741/75000 : ℝ) (167/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight50Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (76741/75000:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((172343331/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight50Corner2.range
    (RatInterval.point (76741/75000:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight50Corner3 : MinorBoxPowers := ⟨⟨(10755058004977,10756045278671),(10755058004977,10756045278671)⟩,⟨(16232515836654,16242435055950),(16232515836654,16242435055950)⟩,⟨(16232515836654,16242435055950),(16232515836654,16242435055950)⟩,⟨(12286108889195,12294745081302),(12286108889195,12294745081302)⟩,⟨(117751381448166,117819835103149),(117846987441750,117915519230545)⟩⟩
private theorem minor310Cell18Weight50Corner3Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (172343331/2000000000 : ℝ)≤minorWeight p (76741/75000 : ℝ) (233/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight50Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (76741/75000:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((172343331/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight50Corner3.range
    (RatInterval.point (76741/75000:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell18Weight50 (p x y z : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(48041/75000:ℚ), (76741/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (172343331/2000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(793/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell18Weight50Corner0Sound p hp) (minor310Cell18Weight50Corner1Sound p hp) (minor310Cell18Weight50Corner2Sound p hp) (minor310Cell18Weight50Corner3Sound p hp)


private def minor310Cell18Weight51Corner0 : MinorBoxPowers := ⟨⟨(5639962886457,5644032426563),(5639962886457,5644032426563)⟩,⟨(5639962886457,5644032426563),(5639962886457,5644032426563)⟩,⟨(10755058004977,10756045278671),(10755058004977,10756045278671)⟩,⟨(6543447018566,6552893331483),(6543447018566,6552893331483)⟩,⟨(37849161257937,37861035973724),(37875575349458,37887464581607)⟩⟩
private theorem minor310Cell18Weight51Corner0Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (1213101113/10000000000 : ℝ)≤minorWeight p (167/200 : ℝ) (167/200 : ℝ) (76741/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight51Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (167/200:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (76741/75000:ℚ))
  have h0 : (((1213101113/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight51Corner0.range
    (RatInterval.point (167/200:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (76741/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight51Corner1 : MinorBoxPowers := ⟨⟨(5639962886457,5644032426563),(5639962886457,5644032426563)⟩,⟨(16232515836654,16242435055950),(16232515836654,16242435055950)⟩,⟨(10755058004977,10756045278671),(10755058004977,10756045278671)⟩,⟨(9680606861898,9681675755439),(9680606861898,9681675755439)⟩,⟨(73325790941452,73360228508030),(73382502393992,73416979972093)⟩⟩
private theorem minor310Cell18Weight51Corner1Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (1213101113/10000000000 : ℝ)≤minorWeight p (167/200 : ℝ) (233/200 : ℝ) (76741/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight51Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (167/200:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (76741/75000:ℚ))
  have h0 : (((1213101113/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight51Corner1.range
    (RatInterval.point (167/200:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (76741/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight51Corner2 : MinorBoxPowers := ⟨⟨(16232515836654,16242435055950),(16232515836654,16242435055950)⟩,⟨(5639962886457,5644032426563),(5639962886457,5644032426563)⟩,⟨(10755058004977,10756045278671),(10755058004977,10756045278671)⟩,⟨(9680606861898,9681675755439),(9680606861898,9681675755439)⟩,⟨(73325790941452,73360228508030),(73382502393992,73416979972093)⟩⟩
private theorem minor310Cell18Weight51Corner2Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (1213101113/10000000000 : ℝ)≤minorWeight p (233/200 : ℝ) (167/200 : ℝ) (76741/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight51Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (233/200:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (76741/75000:ℚ))
  have h0 : (((1213101113/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight51Corner2.range
    (RatInterval.point (233/200:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (76741/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight51Corner3 : MinorBoxPowers := ⟨⟨(16232515836654,16242435055950),(16232515836654,16242435055950)⟩,⟨(16232515836654,16242435055950),(16232515836654,16242435055950)⟩,⟨(10755058004977,10756045278671),(10755058004977,10756045278671)⟩,⟨(14304344766775,14321832047964),(14304344766775,14321832047964)⟩,⟨(117751381448166,117819835103149),(117846987441750,117915519230545)⟩⟩
private theorem minor310Cell18Weight51Corner3Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (1213101113/10000000000 : ℝ)≤minorWeight p (233/200 : ℝ) (233/200 : ℝ) (76741/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight51Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (233/200:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (76741/75000:ℚ))
  have h0 : (((1213101113/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight51Corner3.range
    (RatInterval.point (233/200:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (76741/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell18Weight51 (p x y z : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(48041/75000:ℚ), (76741/75000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1213101113/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(793/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(48041/75000:ℚ), (76741/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell18Weight51Corner0Sound p hp) (minor310Cell18Weight51Corner1Sound p hp) (minor310Cell18Weight51Corner2Sound p hp) (minor310Cell18Weight51Corner3Sound p hp)


private theorem minor310Cell18Weight52First (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (19667/37500:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(167/100 : ℝ)^p) (19667/37500 : ℝ) := by
  let v0 : ℝ := (167/100 : ℝ)
  have h0 : (⟨(167/100:ℚ), (167/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (167/100:ℚ)
  let v2 : ℝ := (19667/37500 : ℝ)
  have h2 : (⟨(19667/37500:ℚ), (19667/37500:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (19667/37500:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(293/250:ℚ), (147/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1043/250:ℚ), (522/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (1290952100141/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (19667/37500:ℚ) (1287623682406,1290952100141)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(10173880732841/2000000000000:ℚ), (50973858890041/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (50869403664205,50973858890041)) (right:=powerIntervalFromScaled (167/100:ℚ) (50869403664205,50973858890041)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(10173880732841/2000000000000:ℚ), (26132405495091/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(3726183818403/625000000000:ℚ), (12292683544891/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(643811841203/5000000000000:ℚ), (1290952100141/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (19667/37500:ℚ) (1287623682406,1290952100141)) (right:=powerIntervalFromScaled (19667/37500:ℚ) (1287623682406,1290952100141)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(5371966002997/10000000000000:ℚ), (5391015970189/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(54227925124259/10000000000000:ℚ), (28045725860729/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (54227925124259/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell18Weight52Second (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((19667/37500 : ℝ)^p+(167/100 : ℝ)^p) (19667/37500 : ℝ) := by
  let v0 : ℝ := (19667/37500 : ℝ)
  have h0 : (⟨(19667/37500:ℚ), (19667/37500:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (19667/37500:ℚ)
  let v2 : ℝ := (167/100 : ℝ)
  have h2 : (⟨(167/100:ℚ), (167/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (167/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(293/250:ℚ), (147/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1043/250:ℚ), (522/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(643811841203/5000000000000:ℚ), (1290952100141/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (19667/37500:ℚ) (1287623682406,1290952100141)) (right:=powerIntervalFromScaled (19667/37500:ℚ) (1287623682406,1290952100141)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(10173880732841/2000000000000:ℚ), (50973858890041/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (50869403664205,50973858890041)) (right:=powerIntervalFromScaled (167/100:ℚ) (50869403664205,50973858890041)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(52157027346611/10000000000000:ℚ), (26132405495091/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(15282009012557/2500000000000:ℚ), (12292683544891/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(5371966002997/10000000000000:ℚ), (5391015970189/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(55737020080039/10000000000000:ℚ), (28045725860729/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (55737020080039/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell18Weight52Data : MinorBoxPowers := ⟨⟨(1287623682406,1290952100141),(1287623682406,1290952100141)⟩,⟨(1287623682406,1290952100141),(1287623682406,1290952100141)⟩,⟨(50869403664205,50973858890041),(50869403664205,50973858890041)⟩,⟨(2191545598892,2202890228637),(2191545598892,2202890228637)⟩,⟨(168395500081961,168507601539078),(168985741473737,169098375297873)⟩⟩

private theorem minor310Cell18Weight52 (p x y z : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (19667/37500:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (19667/37500:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(167/100 : ℝ)^p) : minorWeight p x y z≤(26163291/2000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(793/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (19667/37500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (19667/37500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(167/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell18Weight52First p hp y hy)
  have boundY : minorWeight p (19667/37500 : ℝ) y (167/100 : ℝ)≤minorWeight p (19667/37500 : ℝ) (19667/37500 : ℝ) (167/100 : ℝ) := by
    rw [minorWeight_swap p (19667/37500 : ℝ) y,minorWeight_swap p (19667/37500 : ℝ) (19667/37500 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(19667/37500 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell18Weight52Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell18Weight52Data) (by decide +kernel) hp
    (RatInterval.point_contains (19667/37500:ℚ)) (RatInterval.point_contains (19667/37500:ℚ)) (RatInterval.point_contains (167/100:ℚ))
  have exactUpper : ((minor310Cell18Weight52Data.range (RatInterval.point (19667/37500:ℚ)) (RatInterval.point (19667/37500:ℚ)) (RatInterval.point (167/100:ℚ))).hi:ℝ)≤
      (((26163291/2000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell18Weight53First (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (19667/37500 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (19667/37500 : ℝ)
  have h2 : (⟨(19667/37500:ℚ), (19667/37500:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (19667/37500:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(293/250:ℚ), (147/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1043/250:ℚ), (522/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(10173880732841/2000000000000:ℚ), (36699691524589/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (50869403664205,50973858890041)) (right:=powerIntervalFromScaled (233/100:ℚ) (146302915747696,146798766098356)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(10173880732841/2000000000000:ℚ), (73399383049179/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(3726183818403/625000000000:ℚ), (17263534893167/1000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(643811841203/5000000000000:ℚ), (1290952100141/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (19667/37500:ℚ) (1287623682406,1290952100141)) (right:=powerIntervalFromScaled (19667/37500:ℚ) (1287623682406,1290952100141)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(5371966002997/10000000000000:ℚ), (5391015970189/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(54227925124259/10000000000000:ℚ), (167263382928673/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (54227925124259/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell18Weight53Second (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((19667/37500 : ℝ)^p+(0 : ℝ)^p) (167/100 : ℝ)≤0 := by
  let v0 : ℝ := (19667/37500 : ℝ)
  have h0 : (⟨(19667/37500:ℚ), (19667/37500:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (19667/37500:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (167/100 : ℝ)
  have h4 : (⟨(167/100:ℚ), (167/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (167/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(293/250:ℚ), (147/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1043/250:ℚ), (522/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(643811841203/5000000000000:ℚ), (1290952100141/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (19667/37500:ℚ) (1287623682406,1290952100141)) (right:=powerIntervalFromScaled (19667/37500:ℚ) (1287623682406,1290952100141)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(643811841203/5000000000000:ℚ), (1290952100143/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(1509094955779/10000000000000:ℚ), (1518159669769/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(10173880732841/2000000000000:ℚ), (50973858890041/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (50869403664205,50973858890041)) (right:=powerIntervalFromScaled (167/100:ℚ) (50869403664205,50973858890041)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(212227152087063/10000000000000:ℚ), (53216708681203/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-211357739769033/10000000000000:ℚ), (-105354496208647/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-105354496208647/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell18Weight53Data : MinorBoxPowers := ⟨⟨(1287623682406,1290952100141),(1287623682406,1290952100141)⟩,⟨(50869403664205,50973858890041),(50869403664205,50973858890041)⟩,⟨(0,2),(0,2)⟩,⟨(8556375307482,8560913963554),(8556375307482,8560913963554)⟩,⟨(161616868084535,161722890991156),(162179944169206,162286469482523)⟩⟩

private theorem minor310Cell18Weight53 (p x y z : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (19667/37500:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (19667/37500:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(529704237/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(793/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (19667/37500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell18Weight53First p hp y hy)
  have boundY : minorWeight p (19667/37500 : ℝ) y (0 : ℝ)≤minorWeight p (19667/37500 : ℝ) (167/100 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (19667/37500 : ℝ) y,minorWeight_swap p (19667/37500 : ℝ) (167/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(167/100 : ℝ)) (by norm_num : 0≤(19667/37500 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell18Weight53Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell18Weight53Data) (by decide +kernel) hp
    (RatInterval.point_contains (19667/37500:ℚ)) (RatInterval.point_contains (167/100:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell18Weight53Data.range (RatInterval.point (19667/37500:ℚ)) (RatInterval.point (167/100:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((529704237/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell18Weight54Corner0 : MinorBoxPowers := ⟨⟨(2505977236464,2510348850837),(2505977236464,2510348850837)⟩,⟨(2505977236464,2510348850837),(2505977236464,2510348850837)⟩,⟨(52772898318345,52883711988272),(52772898318345,52883711988272)⟩,⟨(3588475698576,3601006630517),(3588475698576,3601006630517)⟩,⟨(192070059486639,192203879750766),(192740038246707,192874483585074)⟩⟩
private theorem minor310Cell18Weight54Corner0Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (186052381/10000000000 : ℝ)≤minorWeight p (48509/75000 : ℝ) (48509/75000 : ℝ) (126709/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight54Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (48509/75000:ℚ))
    (RatInterval.point_contains (48509/75000:ℚ)) (RatInterval.point_contains (126709/75000:ℚ))
  have h0 : (((186052381/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight54Corner0.range
    (RatInterval.point (48509/75000:ℚ)) (RatInterval.point (48509/75000:ℚ))
    (RatInterval.point (126709/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight54Corner1 : MinorBoxPowers := ⟨⟨(2505977236464,2510348850837),(2505977236464,2510348850837)⟩,⟨(52772898318345,52883711988272),(52772898318345,52883711988272)⟩,⟨(52772898318345,52883711988272),(52772898318345,52883711988272)⟩,⟨(11095081761531,11099017496130),(11095081761531,11099017496130)⟩,⟨(551318476065781,551839713595189),(553262587538943,553786122524537)⟩⟩
private theorem minor310Cell18Weight54Corner1Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (186052381/10000000000 : ℝ)≤minorWeight p (48509/75000 : ℝ) (126709/75000 : ℝ) (126709/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight54Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (48509/75000:ℚ))
    (RatInterval.point_contains (126709/75000:ℚ)) (RatInterval.point_contains (126709/75000:ℚ))
  have h0 : (((186052381/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight54Corner1.range
    (RatInterval.point (48509/75000:ℚ)) (RatInterval.point (126709/75000:ℚ))
    (RatInterval.point (126709/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight54Corner2 : MinorBoxPowers := ⟨⟨(52772898318345,52883711988272),(52772898318345,52883711988272)⟩,⟨(2505977236464,2510348850837),(2505977236464,2510348850837)⟩,⟨(52772898318345,52883711988272),(52772898318345,52883711988272)⟩,⟨(11095081761531,11099017496130),(11095081761531,11099017496130)⟩,⟨(551318476065781,551839713595189),(553262587538943,553786122524537)⟩⟩
private theorem minor310Cell18Weight54Corner2Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (186052381/10000000000 : ℝ)≤minorWeight p (126709/75000 : ℝ) (48509/75000 : ℝ) (126709/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight54Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (126709/75000:ℚ))
    (RatInterval.point_contains (48509/75000:ℚ)) (RatInterval.point_contains (126709/75000:ℚ))
  have h0 : (((186052381/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight54Corner2.range
    (RatInterval.point (126709/75000:ℚ)) (RatInterval.point (48509/75000:ℚ))
    (RatInterval.point (126709/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight54Corner3 : MinorBoxPowers := ⟨⟨(52772898318345,52883711988272),(52772898318345,52883711988272)⟩,⟨(52772898318345,52883711988272),(52772898318345,52883711988272)⟩,⟨(52772898318345,52883711988272),(52772898318345,52883711988272)⟩,⟨(34185118753157,34328834783020),(34185118753157,34328834783020)⟩,⟨(1049304814851341,1050456181761491),(1053019562948857,1054175883910109)⟩⟩
private theorem minor310Cell18Weight54Corner3Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (186052381/10000000000 : ℝ)≤minorWeight p (126709/75000 : ℝ) (126709/75000 : ℝ) (126709/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight54Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (126709/75000:ℚ))
    (RatInterval.point_contains (126709/75000:ℚ)) (RatInterval.point_contains (126709/75000:ℚ))
  have h0 : (((186052381/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight54Corner3.range
    (RatInterval.point (126709/75000:ℚ)) (RatInterval.point (126709/75000:ℚ))
    (RatInterval.point (126709/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell18Weight54 (p x y z : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(48509/75000:ℚ), (126709/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(48509/75000:ℚ), (126709/75000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(48509/75000:ℚ), (126709/75000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (186052381/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(793/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(48509/75000:ℚ), (126709/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell18Weight54Corner0Sound p hp) (minor310Cell18Weight54Corner1Sound p hp) (minor310Cell18Weight54Corner2Sound p hp) (minor310Cell18Weight54Corner3Sound p hp)


private def minor310Cell18Weight55Corner0 : MinorBoxPowers := ⟨⟨(2234811912227,2239033406696),(2234811912227,2239033406696)⟩,⟨(5324425996000,5328654223321),(5324425996000,5328654223321)⟩,⟨(16904787939685,16915983591296),(16904787939685,16915983591296)⟩,⟨(4546570618585,4558776295591),(4546570618585,4558776295591)⟩,⟨(45140786096420,45156823368648),(45201873845879,45217947232591)⟩⟩
private theorem minor310Cell18Weight55Corner0Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (2509189/31250000 : ℝ)≤minorWeight p (15597/25000 : ℝ) (41/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight55Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (15597/25000:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((2509189/31250000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight55Corner0.range
    (RatInterval.point (15597/25000:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight55Corner1 : MinorBoxPowers := ⟨⟨(2234811912227,2239033406696),(2234811912227,2239033406696)⟩,⟨(16904787939685,16915983591296),(16904787939685,16915983591296)⟩,⟨(16904787939685,16915983591296),(16904787939685,16915983591296)⟩,⟨(6975447770737,6983998846417),(6975447770737,6983998846417)⟩,⟨(86721642932937,86765802890813),(86829543420487,86873783781100)⟩⟩
private theorem minor310Cell18Weight55Corner1Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (2509189/31250000 : ℝ)≤minorWeight p (15597/25000 : ℝ) (59/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight55Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (15597/25000:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((2509189/31250000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight55Corner1.range
    (RatInterval.point (15597/25000:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight55Corner2 : MinorBoxPowers := ⟨⟨(11320635083671,11322406010491),(11320635083671,11322406010491)⟩,⟨(5324425996000,5328654223321),(5324425996000,5328654223321)⟩,⟨(16904787939685,16915983591296),(16904787939685,16915983591296)⟩,⟨(8291199471026,8296485820740),(8291199471026,8296485820740)⟩,⟨(76851564547625,76888509003521),(76917934099145,76954926116436)⟩⟩
private theorem minor310Cell18Weight55Corner2Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (2509189/31250000 : ℝ)≤minorWeight p (25997/25000 : ℝ) (41/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight55Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (25997/25000:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((2509189/31250000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight55Corner2.range
    (RatInterval.point (25997/25000:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight55Corner3 : MinorBoxPowers := ⟨⟨(11320635083671,11322406010491),(11320635083671,11322406010491)⟩,⟨(16904787939685,16915983591296),(16904787939685,16915983591296)⟩,⟨(16904787939685,16915983591296),(16904787939685,16915983591296)⟩,⟨(12710131764393,12720538999330),(12710131764393,12720538999330)⟩,⟨(126650911607293,126726714932539),(126765170717374,126841069385439)⟩⟩
private theorem minor310Cell18Weight55Corner3Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (2509189/31250000 : ℝ)≤minorWeight p (25997/25000 : ℝ) (59/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight55Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (25997/25000:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((2509189/31250000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight55Corner3.range
    (RatInterval.point (25997/25000:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell18Weight55 (p x y z : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(15597/25000:ℚ), (25997/25000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (2509189/31250000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(793/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell18Weight55Corner0Sound p hp) (minor310Cell18Weight55Corner1Sound p hp) (minor310Cell18Weight55Corner2Sound p hp) (minor310Cell18Weight55Corner3Sound p hp)


private def minor310Cell18Weight56Corner0 : MinorBoxPowers := ⟨⟨(5324425996000,5328654223321),(5324425996000,5328654223321)⟩,⟨(5324425996000,5328654223321),(5324425996000,5328654223321)⟩,⟨(11320635083671,11322406010491),(11320635083671,11322406010491)⟩,⟨(6270326866570,6280289590951),(6270326866570,6280289590951)⟩,⟨(37659816231825,37671587016929),(37689357233313,37701144218597)⟩⟩
private theorem minor310Cell18Weight56Corner0Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (1134832/9765625 : ℝ)≤minorWeight p (41/50 : ℝ) (41/50 : ℝ) (25997/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight56Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (41/50:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (25997/25000:ℚ))
  have h0 : (((1134832/9765625:ℚ):ℚ):ℝ)≤(minor310Cell18Weight56Corner0.range
    (RatInterval.point (41/50:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (25997/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight56Corner1 : MinorBoxPowers := ⟨⟨(5324425996000,5328654223321),(5324425996000,5328654223321)⟩,⟨(16904787939685,16915983591296),(16904787939685,16915983591296)⟩,⟨(11320635083671,11322406010491),(11320635083671,11322406010491)⟩,⟨(9620072189007,9621339678542),(9620072189007,9621339678542)⟩,⟨(76851564547625,76888509003521),(76917934099145,76954926116436)⟩⟩
private theorem minor310Cell18Weight56Corner1Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (1134832/9765625 : ℝ)≤minorWeight p (41/50 : ℝ) (59/50 : ℝ) (25997/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight56Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (41/50:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (25997/25000:ℚ))
  have h0 : (((1134832/9765625:ℚ):ℚ):ℝ)≤(minor310Cell18Weight56Corner1.range
    (RatInterval.point (41/50:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (25997/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight56Corner2 : MinorBoxPowers := ⟨⟨(16904787939685,16915983591296),(16904787939685,16915983591296)⟩,⟨(5324425996000,5328654223321),(5324425996000,5328654223321)⟩,⟨(11320635083671,11322406010491),(11320635083671,11322406010491)⟩,⟨(9620072189007,9621339678542),(9620072189007,9621339678542)⟩,⟨(76851564547625,76888509003521),(76917934099145,76954926116436)⟩⟩
private theorem minor310Cell18Weight56Corner2Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (1134832/9765625 : ℝ)≤minorWeight p (59/50 : ℝ) (41/50 : ℝ) (25997/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight56Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (59/50:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (25997/25000:ℚ))
  have h0 : (((1134832/9765625:ℚ):ℚ):ℝ)≤(minor310Cell18Weight56Corner2.range
    (RatInterval.point (59/50:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (25997/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight56Corner3 : MinorBoxPowers := ⟨⟨(16904787939685,16915983591296),(16904787939685,16915983591296)⟩,⟨(16904787939685,16915983591296),(16904787939685,16915983591296)⟩,⟨(11320635083671,11322406010491),(11320635083671,11322406010491)⟩,⟨(14739794378791,14759324496325),(14739794378791,14759324496325)⟩,⟨(126650911607293,126726714932539),(126765170717374,126841069385439)⟩⟩
private theorem minor310Cell18Weight56Corner3Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (1134832/9765625 : ℝ)≤minorWeight p (59/50 : ℝ) (59/50 : ℝ) (25997/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight56Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (59/50:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (25997/25000:ℚ))
  have h0 : (((1134832/9765625:ℚ):ℚ):ℝ)≤(minor310Cell18Weight56Corner3.range
    (RatInterval.point (59/50:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (25997/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell18Weight56 (p x y z : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(15597/25000:ℚ), (25997/25000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1134832/9765625 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(793/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(15597/25000:ℚ), (25997/25000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell18Weight56Corner0Sound p hp) (minor310Cell18Weight56Corner1Sound p hp) (minor310Cell18Weight56Corner2Sound p hp) (minor310Cell18Weight56Corner3Sound p hp)


private theorem minor310Cell18Weight57First (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (13903/25000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(41/25 : ℝ)^p) (13903/25000 : ℝ) := by
  let v0 : ℝ := (41/25 : ℝ)
  have h0 : (⟨(41/25:ℚ), (41/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/25:ℚ)
  let v2 : ℝ := (13903/25000 : ℝ)
  have h2 : (⟨(13903/25000:ℚ), (13903/25000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (13903/25000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(293/250:ℚ), (147/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1043/250:ℚ), (522/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (310959996231/2000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (13903/25000:ℚ) (1551155013067,1554799981155)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(24013457240017/5000000000000:ℚ), (2406102175267/500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (48026914480034,48122043505340)) (right:=powerIntervalFromScaled (41/25:ℚ) (48026914480034,48122043505340)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(24013457240017/5000000000000:ℚ), (9935368697299/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(56287543770599/10000000000000:ℚ), (58419967940119/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(1551155013067/10000000000000:ℚ), (310959996231/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13903/25000:ℚ) (1551155013067,1554799981155)) (right:=powerIntervalFromScaled (13903/25000:ℚ) (1551155013067,1554799981155)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1294283742903/2000000000000:ℚ), (811605590163/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(9958939809859/2000000000000:ℚ), (12987137306401/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (9958939809859/2000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell18Weight57Second (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((13903/25000 : ℝ)^p+(41/25 : ℝ)^p) (13903/25000 : ℝ) := by
  let v0 : ℝ := (13903/25000 : ℝ)
  have h0 : (⟨(13903/25000:ℚ), (13903/25000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (13903/25000:ℚ)
  let v2 : ℝ := (41/25 : ℝ)
  have h2 : (⟨(41/25:ℚ), (41/25:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/25:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(293/250:ℚ), (147/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1043/250:ℚ), (522/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(1551155013067/10000000000000:ℚ), (310959996231/2000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13903/25000:ℚ) (1551155013067,1554799981155)) (right:=powerIntervalFromScaled (13903/25000:ℚ) (1551155013067,1554799981155)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(24013457240017/5000000000000:ℚ), (2406102175267/500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (48026914480034,48122043505340)) (right:=powerIntervalFromScaled (41/25:ℚ) (48026914480034,48122043505340)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(49578069493101/10000000000000:ℚ), (9935368697299/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(29052748722957/5000000000000:ℚ), (58419967940119/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(1294283742903/2000000000000:ℚ), (811605590163/1250000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(5161265272461/1000000000000:ℚ), (12987137306401/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (5161265272461/1000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell18Weight57Data : MinorBoxPowers := ⟨⟨(1551155013067,1554799981155),(1551155013067,1554799981155)⟩,⟨(1551155013067,1554799981155),(1551155013067,1554799981155)⟩,⟨(48026914480034,48122043505340),(48026914480034,48122043505340)⟩,⟨(2515569642790,2527405911940),(2515569642790,2527405911940)⟩,⟨(156287560428557,156388851386336),(156815356953662,156917114658626)⟩⟩

private theorem minor310Cell18Weight57 (p x y z : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (13903/25000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (13903/25000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(41/25 : ℝ)^p) : minorWeight p x y z≤(32343021/2000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(793/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (13903/25000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (13903/25000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(41/25 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell18Weight57First p hp y hy)
  have boundY : minorWeight p (13903/25000 : ℝ) y (41/25 : ℝ)≤minorWeight p (13903/25000 : ℝ) (13903/25000 : ℝ) (41/25 : ℝ) := by
    rw [minorWeight_swap p (13903/25000 : ℝ) y,minorWeight_swap p (13903/25000 : ℝ) (13903/25000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(13903/25000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell18Weight57Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell18Weight57Data) (by decide +kernel) hp
    (RatInterval.point_contains (13903/25000:ℚ)) (RatInterval.point_contains (13903/25000:ℚ)) (RatInterval.point_contains (41/25:ℚ))
  have exactUpper : ((minor310Cell18Weight57Data.range (RatInterval.point (13903/25000:ℚ)) (RatInterval.point (13903/25000:ℚ)) (RatInterval.point (41/25:ℚ))).hi:ℝ)≤
      (((32343021/2000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell18Weight58First (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (13903/25000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (13903/25000 : ℝ)
  have h2 : (⟨(13903/25000:ℚ), (13903/25000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (13903/25000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(293/250:ℚ), (147/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1043/250:ℚ), (522/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(24013457240017/5000000000000:ℚ), (30577256550367/2000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (48026914480034,48122043505340)) (right:=powerIntervalFromScaled (59/25:ℚ) (152362073172152,152886282751835)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(24013457240017/5000000000000:ℚ), (152886282751837/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(56287543770599/10000000000000:ℚ), (179794268516161/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(1551155013067/10000000000000:ℚ), (310959996231/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13903/25000:ℚ) (1551155013067,1554799981155)) (right:=powerIntervalFromScaled (13903/25000:ℚ) (1551155013067,1554799981155)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1294283742903/2000000000000:ℚ), (811605590163/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(9958939809859/2000000000000:ℚ), (86661424900823/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (9958939809859/2000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell18Weight58Second (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((13903/25000 : ℝ)^p+(0 : ℝ)^p) (41/25 : ℝ)≤0 := by
  let v0 : ℝ := (13903/25000 : ℝ)
  have h0 : (⟨(13903/25000:ℚ), (13903/25000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (13903/25000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (41/25 : ℝ)
  have h4 : (⟨(41/25:ℚ), (41/25:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/25:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(293/250:ℚ), (147/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1043/250:ℚ), (522/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(1551155013067/10000000000000:ℚ), (310959996231/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13903/25000:ℚ) (1551155013067,1554799981155)) (right:=powerIntervalFromScaled (13903/25000:ℚ) (1551155013067,1554799981155)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(1551155013067/10000000000000:ℚ), (1554799981157/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(908976837657/5000000000000:ℚ), (1828444777841/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(24013457240017/5000000000000:ℚ), (2406102175267/500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (48026914480034,48122043505340)) (right:=powerIntervalFromScaled (41/25:ℚ) (48026914480034,48122043505340)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(200368287210701/10000000000000:ℚ), (2009576536783/100000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-99569850001493/5000000000000:ℚ), (-9926992121643/500000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-9926992121643/500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell18Weight58Data : MinorBoxPowers := ⟨⟨(1551155013067,1554799981155),(1551155013067,1554799981155)⟩,⟨(48026914480034,48122043505340),(48026914480034,48122043505340)⟩,⟨(0,2),(0,2)⟩,⟨(8973761809498,8977067452477),(8973761809498,8977067452477)⟩,⟨(148382695221136,148477046772151),(148881080949157,148975867135669)⟩⟩

private theorem minor310Cell18Weight58 (p x y z : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (13903/25000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (13903/25000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(604994231/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(793/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (13903/25000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell18Weight58First p hp y hy)
  have boundY : minorWeight p (13903/25000 : ℝ) y (0 : ℝ)≤minorWeight p (13903/25000 : ℝ) (41/25 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (13903/25000 : ℝ) y,minorWeight_swap p (13903/25000 : ℝ) (41/25 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(41/25 : ℝ)) (by norm_num : 0≤(13903/25000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell18Weight58Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell18Weight58Data) (by decide +kernel) hp
    (RatInterval.point_contains (13903/25000:ℚ)) (RatInterval.point_contains (41/25:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell18Weight58Data.range (RatInterval.point (13903/25000:ℚ)) (RatInterval.point (41/25:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((604994231/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell18Weight59Corner0 : MinorBoxPowers := ⟨⟨(1975532630653,1979571784729),(1975532630653,1979571784729)⟩,⟨(1975532630653,1979571784729),(1975532630653,1979571784729)⟩,⟨(57536963157667,57664065031402),(57536963157667,57664065031402)⟩,⟨(3008957215978,3021273961562),(3008957215978,3021273961562)⟩,⟨(213259405898611,213413252715791),(214049885409216,214204489259433)⟩⟩
private theorem minor310Cell18Weight59Corner0Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (140471249/10000000000 : ℝ)≤minorWeight p (15003/25000 : ℝ) (15003/25000 : ℝ) (43403/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight59Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (15003/25000:ℚ))
    (RatInterval.point_contains (15003/25000:ℚ)) (RatInterval.point_contains (43403/25000:ℚ))
  have h0 : (((140471249/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight59Corner0.range
    (RatInterval.point (15003/25000:ℚ)) (RatInterval.point (15003/25000:ℚ))
    (RatInterval.point (43403/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight59Corner1 : MinorBoxPowers := ⟨⟨(1975532630653,1979571784729),(1975532630653,1979571784729)⟩,⟨(57536963157667,57664065031402),(57536963157667,57664065031402)⟩,⟨(57536963157667,57664065031402),(57536963157667,57664065031402)⟩,⟨(10492585320465,10494307382925),(10492585320465,10494307382925)⟩,⟨(630850236871101,631466720912589),(633196876354232,633816208208461)⟩⟩
private theorem minor310Cell18Weight59Corner1Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (140471249/10000000000 : ℝ)≤minorWeight p (15003/25000 : ℝ) (43403/25000 : ℝ) (43403/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight59Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (15003/25000:ℚ))
    (RatInterval.point_contains (43403/25000:ℚ)) (RatInterval.point_contains (43403/25000:ℚ))
  have h0 : (((140471249/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight59Corner1.range
    (RatInterval.point (15003/25000:ℚ)) (RatInterval.point (43403/25000:ℚ))
    (RatInterval.point (43403/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight59Corner2 : MinorBoxPowers := ⟨⟨(57536963157667,57664065031402),(57536963157667,57664065031402)⟩,⟨(1975532630653,1979571784729),(1975532630653,1979571784729)⟩,⟨(57536963157667,57664065031402),(57536963157667,57664065031402)⟩,⟨(10492585320465,10494307382925),(10492585320465,10494307382925)⟩,⟨(630850236871101,631466720912589),(633196876354232,633816208208461)⟩⟩
private theorem minor310Cell18Weight59Corner2Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (140471249/10000000000 : ℝ)≤minorWeight p (43403/25000 : ℝ) (15003/25000 : ℝ) (43403/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight59Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (43403/25000:ℚ))
    (RatInterval.point_contains (15003/25000:ℚ)) (RatInterval.point_contains (43403/25000:ℚ))
  have h0 : (((140471249/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight59Corner2.range
    (RatInterval.point (43403/25000:ℚ)) (RatInterval.point (15003/25000:ℚ))
    (RatInterval.point (43403/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell18Weight59Corner3 : MinorBoxPowers := ⟨⟨(57536963157667,57664065031402),(57536963157667,57664065031402)⟩,⟨(57536963157667,57664065031402),(57536963157667,57664065031402)⟩,⟨(57536963157667,57664065031402),(57536963157667,57664065031402)⟩,⟨(36439709906486,36600881814613),(36439709906486,36600881814613)⟩,⟨(1213780354674717,1215153894841677),(1218301064738549,1219680789246201)⟩⟩
private theorem minor310Cell18Weight59Corner3Sound (p : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p) :
    (140471249/10000000000 : ℝ)≤minorWeight p (43403/25000 : ℝ) (43403/25000 : ℝ) (43403/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell18Weight59Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (43403/25000:ℚ))
    (RatInterval.point_contains (43403/25000:ℚ)) (RatInterval.point_contains (43403/25000:ℚ))
  have h0 : (((140471249/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell18Weight59Corner3.range
    (RatInterval.point (43403/25000:ℚ)) (RatInterval.point (43403/25000:ℚ))
    (RatInterval.point (43403/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell18Weight59 (p x y z : ℝ) (hp : (⟨(793/250:ℚ), (397/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(15003/25000:ℚ), (43403/25000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(15003/25000:ℚ), (43403/25000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(15003/25000:ℚ), (43403/25000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (140471249/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(793/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(15003/25000:ℚ), (43403/25000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell18Weight59Corner0Sound p hp) (minor310Cell18Weight59Corner1Sound p hp) (minor310Cell18Weight59Corner2Sound p hp) (minor310Cell18Weight59Corner3Sound p hp)


end HlawkaSchatten.MiddlePrimal

end

theorem solution : (∀ (p x y z : ℝ) (hp : (((793/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((397/125 : ℚ) : ℝ)))
    (hx : (((60541/75000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((64241/75000 : ℚ) : ℝ))) (hy : (((197/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((203/200 : ℚ) : ℝ))) (hz : (((197/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((203/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1577128077/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((793/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((397/125 : ℚ) : ℝ)))
    (hx : (((197/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((203/200 : ℚ) : ℝ))) (hy : (((197/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((203/200 : ℚ) : ℝ))) (hz : (((60541/75000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((64241/75000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (965717699/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((793/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((397/125 : ℚ) : ℝ)))
    (hx : (((4817/37500 : ℚ) : ℝ) ≤ x ∧ x ≤ ((1948/9375 : ℚ) : ℝ))) (hy : (((4817/37500 : ℚ) : ℝ) ≤ y ∧ y ≤ ((1948/9375 : ℚ) : ℝ))) (hz : (((197/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((203/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(197/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(334719/500000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((793/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((397/125 : ℚ) : ℝ)))
    (hx : (((4817/37500 : ℚ) : ℝ) ≤ x ∧ x ≤ ((1948/9375 : ℚ) : ℝ))) (hy : (((197/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((203/100 : ℚ) : ℝ))) (hz : (((4817/37500 : ℚ) : ℝ) ≤ z ∧ z ≤ ((1948/9375 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(4817/37500 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(9354701/1000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((793/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((397/125 : ℚ) : ℝ)))
    (hx : (((83509/75000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((91709/75000 : ℚ) : ℝ))) (hy : (((83509/75000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((91709/75000 : ℚ) : ℝ))) (hz : (((83509/75000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((91709/75000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (857499147/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((793/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((397/125 : ℚ) : ℝ)))
    (hx : (((59291/75000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((65491/75000 : ℚ) : ℝ))) (hy : (((97/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((103/100 : ℚ) : ℝ))) (hz : (((97/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((103/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (374887549/2500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((793/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((397/125 : ℚ) : ℝ)))
    (hx : (((97/100 : ℚ) : ℝ) ≤ x ∧ x ≤ ((103/100 : ℚ) : ℝ))) (hy : (((97/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((103/100 : ℚ) : ℝ))) (hz : (((59291/75000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((65491/75000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (918901723/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((793/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((397/125 : ℚ) : ℝ)))
    (hx : (((7259/75000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((17959/75000 : ℚ) : ℝ))) (hy : (((7259/75000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((17959/75000 : ℚ) : ℝ))) (hz : (((97/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((103/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(97/50 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(2528801/2500000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((793/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((397/125 : ℚ) : ℝ)))
    (hx : (((7259/75000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((17959/75000 : ℚ) : ℝ))) (hy : (((97/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((103/50 : ℚ) : ℝ))) (hz : (((7259/75000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((17959/75000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(7259/75000 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(117687523/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((793/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((397/125 : ℚ) : ℝ)))
    (hx : (((80009/75000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((95209/75000 : ℚ) : ℝ))) (hy : (((80009/75000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((95209/75000 : ℚ) : ℝ))) (hz : (((80009/75000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((95209/75000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (30645409/400000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((793/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((397/125 : ℚ) : ℝ)))
    (hx : (((19347/25000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((22247/25000 : ℚ) : ℝ))) (hy : (((191/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((209/200 : ℚ) : ℝ))) (hz : (((191/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((209/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1422132779/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((793/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((397/125 : ℚ) : ℝ)))
    (hx : (((191/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((209/200 : ℚ) : ℝ))) (hy : (((191/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((209/200 : ℚ) : ℝ))) (hz : (((19347/25000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((22247/25000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (875022603/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((793/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((397/125 : ℚ) : ℝ)))
    (hx : (((407/6250 : ℚ) : ℝ) ≤ x ∧ x ≤ ((3389/12500 : ℚ) : ℝ))) (hy : (((407/6250 : ℚ) : ℝ) ≤ y ∧ y ≤ ((3389/12500 : ℚ) : ℝ))) (hz : (((191/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((209/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(191/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(1834123/1250000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((793/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((397/125 : ℚ) : ℝ)))
    (hx : (((407/6250 : ℚ) : ℝ) ≤ x ∧ x ≤ ((3389/12500 : ℚ) : ℝ))) (hy : (((191/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((209/100 : ℚ) : ℝ))) (hz : (((407/6250 : ℚ) : ℝ) ≤ z ∧ z ≤ ((3389/12500 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(407/6250 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(145108097/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((793/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((397/125 : ℚ) : ℝ)))
    (hx : (((25503/25000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((32903/25000 : ℚ) : ℝ))) (hy : (((25503/25000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((32903/25000 : ℚ) : ℝ))) (hz : (((25503/25000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((32903/25000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (687295903/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((793/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((397/125 : ℚ) : ℝ)))
    (hx : (((56791/75000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((67991/75000 : ℚ) : ℝ))) (hy : (((47/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((53/50 : ℚ) : ℝ))) (hz : (((47/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((53/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (672722283/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((793/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((397/125 : ℚ) : ℝ)))
    (hx : (((47/50 : ℚ) : ℝ) ≤ x ∧ x ≤ ((53/50 : ℚ) : ℝ))) (hy : (((47/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((53/50 : ℚ) : ℝ))) (hz : (((56791/75000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((67991/75000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (416928233/2500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((793/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((397/125 : ℚ) : ℝ)))
    (hx : (((2509/75000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((22709/75000 : ℚ) : ℝ))) (hy : (((2509/75000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((22709/75000 : ℚ) : ℝ))) (hz : (((47/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((53/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(47/25 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(10309179/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((793/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((397/125 : ℚ) : ℝ)))
    (hx : (((2509/75000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((22709/75000 : ℚ) : ℝ))) (hy : (((47/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((53/25 : ℚ) : ℝ))) (hz : (((2509/75000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((22709/75000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(2509/75000 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(88075453/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((793/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((397/125 : ℚ) : ℝ)))
    (hx : (((73009/75000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((102209/75000 : ℚ) : ℝ))) (hy : (((73009/75000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((102209/75000 : ℚ) : ℝ))) (hz : (((73009/75000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((102209/75000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (386817/6250000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((793/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((397/125 : ℚ) : ℝ)))
    (hx : (((55541/75000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((69241/75000 : ℚ) : ℝ))) (hy : (((37/40 : ℚ) : ℝ) ≤ y ∧ y ≤ ((43/40 : ℚ) : ℝ))) (hz : (((37/40 : ℚ) : ℝ) ≤ z ∧ z ≤ ((43/40 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (634989977/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((793/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((397/125 : ℚ) : ℝ)))
    (hx : (((37/40 : ℚ) : ℝ) ≤ x ∧ x ≤ ((43/40 : ℚ) : ℝ))) (hy : (((37/40 : ℚ) : ℝ) ≤ y ∧ y ≤ ((43/40 : ℚ) : ℝ))) (hz : (((55541/75000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((69241/75000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1590398747/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((793/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((397/125 : ℚ) : ℝ)))
    (hx : (((67/37500 : ℚ) : ℝ) ≤ x ∧ x ≤ ((6271/18750 : ℚ) : ℝ))) (hy : (((67/37500 : ℚ) : ℝ) ≤ y ∧ y ≤ ((6271/18750 : ℚ) : ℝ))) (hz : (((37/20 : ℚ) : ℝ) ≤ z ∧ z ≤ ((43/20 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(37/20 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(5648331/2000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((793/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((397/125 : ℚ) : ℝ)))
    (hx : (((67/37500 : ℚ) : ℝ) ≤ x ∧ x ≤ ((6271/18750 : ℚ) : ℝ))) (hy : (((37/20 : ℚ) : ℝ) ≤ y ∧ y ≤ ((43/20 : ℚ) : ℝ))) (hz : (((67/37500 : ℚ) : ℝ) ≤ z ∧ z ≤ ((6271/18750 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(67/37500 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(5279837/250000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((793/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((397/125 : ℚ) : ℝ)))
    (hx : (((69509/75000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((105709/75000 : ℚ) : ℝ))) (hy : (((69509/75000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((105709/75000 : ℚ) : ℝ))) (hz : (((69509/75000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((105709/75000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (274896487/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((793/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((397/125 : ℚ) : ℝ)))
    (hx : (((18097/25000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((23497/25000 : ℚ) : ℝ))) (hy : (((91/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((109/100 : ℚ) : ℝ))) (hz : (((91/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((109/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (598079821/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((793/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((397/125 : ℚ) : ℝ)))
    (hx : (((91/100 : ℚ) : ℝ) ≤ x ∧ x ≤ ((109/100 : ℚ) : ℝ))) (hy : (((91/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((109/100 : ℚ) : ℝ))) (hz : (((18097/25000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((23497/25000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (758865301/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((793/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((397/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((9153/25000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((9153/25000 : ℚ) : ℝ))) (hz : (((91/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((109/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(91/50 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(37875829/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((793/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((397/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((9153/25000 : ℚ) : ℝ))) (hy : (((91/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((109/50 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((9153/25000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(125322863/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((793/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((397/125 : ℚ) : ℝ)))
    (hx : (((22003/25000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((36403/25000 : ℚ) : ℝ))) (hy : (((22003/25000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((36403/25000 : ℚ) : ℝ))) (hz : (((22003/25000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((36403/25000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (473237457/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((793/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((397/125 : ℚ) : ℝ)))
    (hx : (((53041/75000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((71741/75000 : ℚ) : ℝ))) (hy : (((179/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((221/200 : ℚ) : ℝ))) (hz : (((179/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((221/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1124333179/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((793/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((397/125 : ℚ) : ℝ)))
    (hx : (((179/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((221/200 : ℚ) : ℝ))) (hy : (((179/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((221/200 : ℚ) : ℝ))) (hz : (((53041/75000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((71741/75000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1449368703/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((793/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((397/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((14917/37500 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((14917/37500 : ℚ) : ℝ))) (hz : (((179/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((221/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(179/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(12474503/2500000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((793/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((397/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((14917/37500 : ℚ) : ℝ))) (hy : (((179/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((221/100 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((14917/37500 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(471907/16000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((793/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((397/125 : ℚ) : ℝ)))
    (hx : (((62509/75000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((112709/75000 : ℚ) : ℝ))) (hy : (((62509/75000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((112709/75000 : ℚ) : ℝ))) (hz : (((62509/75000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((112709/75000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (403937643/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((793/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((397/125 : ℚ) : ℝ)))
    (hx : (((51791/75000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((72991/75000 : ℚ) : ℝ))) (hy : (((22/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((28/25 : ℚ) : ℝ))) (hz : (((22/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((28/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (527391481/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((793/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((397/125 : ℚ) : ℝ)))
    (hx : (((22/25 : ℚ) : ℝ) ≤ x ∧ x ≤ ((28/25 : ℚ) : ℝ))) (hy : (((22/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((28/25 : ℚ) : ℝ))) (hz : (((51791/75000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((72991/75000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (55400093/400000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((793/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((397/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((32209/75000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((32209/75000 : ℚ) : ℝ))) (hz : (((44/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((56/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(44/25 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(64728849/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((793/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((397/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((32209/75000 : ℚ) : ℝ))) (hy : (((44/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((56/25 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((32209/75000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(68907069/2000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((793/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((397/125 : ℚ) : ℝ)))
    (hx : (((59009/75000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((116209/75000 : ℚ) : ℝ))) (hy : (((59009/75000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((116209/75000 : ℚ) : ℝ))) (hz : (((59009/75000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((116209/75000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (34225427/1000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((793/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((397/125 : ℚ) : ℝ)))
    (hx : (((16847/25000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((24747/25000 : ℚ) : ℝ))) (hy : (((173/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((227/200 : ℚ) : ℝ))) (hz : (((173/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((227/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1543327/15625000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((793/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((397/125 : ℚ) : ℝ)))
    (hx : (((173/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((227/200 : ℚ) : ℝ))) (hy : (((173/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((227/200 : ℚ) : ℝ))) (hz : (((16847/25000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((24747/25000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (662173491/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((793/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((397/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((1441/3125 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((1441/3125 : ℚ) : ℝ))) (hz : (((173/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((227/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(173/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(82828561/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((793/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((397/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((1441/3125 : ℚ) : ℝ))) (hy : (((173/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((227/100 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((1441/3125 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(3124141/78125000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((793/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((397/125 : ℚ) : ℝ)))
    (hx : (((18503/25000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((39903/25000 : ℚ) : ℝ))) (hy : (((18503/25000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((39903/25000 : ℚ) : ℝ))) (hz : (((18503/25000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((39903/25000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (288071489/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((793/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((397/125 : ℚ) : ℝ)))
    (hx : (((49291/75000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((75491/75000 : ℚ) : ℝ))) (hy : (((17/20 : ℚ) : ℝ) ≤ y ∧ y ≤ ((23/20 : ℚ) : ℝ))) (hz : (((17/20 : ℚ) : ℝ) ≤ z ∧ z ≤ ((23/20 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (923336009/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((793/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((397/125 : ℚ) : ℝ)))
    (hx : (((17/20 : ℚ) : ℝ) ≤ x ∧ x ≤ ((23/20 : ℚ) : ℝ))) (hy : (((17/20 : ℚ) : ℝ) ≤ y ∧ y ≤ ((23/20 : ℚ) : ℝ))) (hz : (((49291/75000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((75491/75000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1267128157/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((793/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((397/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((36959/75000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((36959/75000 : ℚ) : ℝ))) (hz : (((17/10 : ℚ) : ℝ) ≤ z ∧ z ≤ ((23/10 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(17/10 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(104688459/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((793/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((397/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((36959/75000 : ℚ) : ℝ))) (hy : (((17/10 : ℚ) : ℝ) ≤ y ∧ y ≤ ((23/10 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((36959/75000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(115366687/2500000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((793/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((397/125 : ℚ) : ℝ)))
    (hx : (((52009/75000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((123209/75000 : ℚ) : ℝ))) (hy : (((52009/75000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((123209/75000 : ℚ) : ℝ))) (hz : (((52009/75000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((123209/75000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (60241971/2500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((793/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((397/125 : ℚ) : ℝ)))
    (hx : (((48041/75000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((76741/75000 : ℚ) : ℝ))) (hy : (((167/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((233/200 : ℚ) : ℝ))) (hz : (((167/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((233/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (172343331/2000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((793/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((397/125 : ℚ) : ℝ)))
    (hx : (((167/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((233/200 : ℚ) : ℝ))) (hy : (((167/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((233/200 : ℚ) : ℝ))) (hz : (((48041/75000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((76741/75000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1213101113/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((793/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((397/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((19667/37500 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((19667/37500 : ℚ) : ℝ))) (hz : (((167/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((233/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(167/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(26163291/2000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((793/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((397/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((19667/37500 : ℚ) : ℝ))) (hy : (((167/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((233/100 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((19667/37500 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(529704237/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((793/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((397/125 : ℚ) : ℝ)))
    (hx : (((48509/75000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((126709/75000 : ℚ) : ℝ))) (hy : (((48509/75000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((126709/75000 : ℚ) : ℝ))) (hz : (((48509/75000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((126709/75000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (186052381/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((793/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((397/125 : ℚ) : ℝ)))
    (hx : (((15597/25000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((25997/25000 : ℚ) : ℝ))) (hy : (((41/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((59/50 : ℚ) : ℝ))) (hz : (((41/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((59/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (2509189/31250000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((793/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((397/125 : ℚ) : ℝ)))
    (hx : (((41/50 : ℚ) : ℝ) ≤ x ∧ x ≤ ((59/50 : ℚ) : ℝ))) (hy : (((41/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((59/50 : ℚ) : ℝ))) (hz : (((15597/25000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((25997/25000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1134832/9765625 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((793/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((397/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((13903/25000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((13903/25000 : ℚ) : ℝ))) (hz : (((41/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((59/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(41/25 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(32343021/2000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((793/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((397/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((13903/25000 : ℚ) : ℝ))) (hy : (((41/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((59/25 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((13903/25000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(604994231/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((793/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((397/125 : ℚ) : ℝ)))
    (hx : (((15003/25000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((43403/25000 : ℚ) : ℝ))) (hy : (((15003/25000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((43403/25000 : ℚ) : ℝ))) (hz : (((15003/25000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((43403/25000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (140471249/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) := by
  exact ⟨HlawkaSchatten.MiddlePrimal.minor310Cell18Weight0,
    HlawkaSchatten.MiddlePrimal.minor310Cell18Weight1,
    HlawkaSchatten.MiddlePrimal.minor310Cell18Weight2,
    HlawkaSchatten.MiddlePrimal.minor310Cell18Weight3,
    HlawkaSchatten.MiddlePrimal.minor310Cell18Weight4,
    HlawkaSchatten.MiddlePrimal.minor310Cell18Weight5,
    HlawkaSchatten.MiddlePrimal.minor310Cell18Weight6,
    HlawkaSchatten.MiddlePrimal.minor310Cell18Weight7,
    HlawkaSchatten.MiddlePrimal.minor310Cell18Weight8,
    HlawkaSchatten.MiddlePrimal.minor310Cell18Weight9,
    HlawkaSchatten.MiddlePrimal.minor310Cell18Weight10,
    HlawkaSchatten.MiddlePrimal.minor310Cell18Weight11,
    HlawkaSchatten.MiddlePrimal.minor310Cell18Weight12,
    HlawkaSchatten.MiddlePrimal.minor310Cell18Weight13,
    HlawkaSchatten.MiddlePrimal.minor310Cell18Weight14,
    HlawkaSchatten.MiddlePrimal.minor310Cell18Weight15,
    HlawkaSchatten.MiddlePrimal.minor310Cell18Weight16,
    HlawkaSchatten.MiddlePrimal.minor310Cell18Weight17,
    HlawkaSchatten.MiddlePrimal.minor310Cell18Weight18,
    HlawkaSchatten.MiddlePrimal.minor310Cell18Weight19,
    HlawkaSchatten.MiddlePrimal.minor310Cell18Weight20,
    HlawkaSchatten.MiddlePrimal.minor310Cell18Weight21,
    HlawkaSchatten.MiddlePrimal.minor310Cell18Weight22,
    HlawkaSchatten.MiddlePrimal.minor310Cell18Weight23,
    HlawkaSchatten.MiddlePrimal.minor310Cell18Weight24,
    HlawkaSchatten.MiddlePrimal.minor310Cell18Weight25,
    HlawkaSchatten.MiddlePrimal.minor310Cell18Weight26,
    HlawkaSchatten.MiddlePrimal.minor310Cell18Weight27,
    HlawkaSchatten.MiddlePrimal.minor310Cell18Weight28,
    HlawkaSchatten.MiddlePrimal.minor310Cell18Weight29,
    HlawkaSchatten.MiddlePrimal.minor310Cell18Weight30,
    HlawkaSchatten.MiddlePrimal.minor310Cell18Weight31,
    HlawkaSchatten.MiddlePrimal.minor310Cell18Weight32,
    HlawkaSchatten.MiddlePrimal.minor310Cell18Weight33,
    HlawkaSchatten.MiddlePrimal.minor310Cell18Weight34,
    HlawkaSchatten.MiddlePrimal.minor310Cell18Weight35,
    HlawkaSchatten.MiddlePrimal.minor310Cell18Weight36,
    HlawkaSchatten.MiddlePrimal.minor310Cell18Weight37,
    HlawkaSchatten.MiddlePrimal.minor310Cell18Weight38,
    HlawkaSchatten.MiddlePrimal.minor310Cell18Weight39,
    HlawkaSchatten.MiddlePrimal.minor310Cell18Weight40,
    HlawkaSchatten.MiddlePrimal.minor310Cell18Weight41,
    HlawkaSchatten.MiddlePrimal.minor310Cell18Weight42,
    HlawkaSchatten.MiddlePrimal.minor310Cell18Weight43,
    HlawkaSchatten.MiddlePrimal.minor310Cell18Weight44,
    HlawkaSchatten.MiddlePrimal.minor310Cell18Weight45,
    HlawkaSchatten.MiddlePrimal.minor310Cell18Weight46,
    HlawkaSchatten.MiddlePrimal.minor310Cell18Weight47,
    HlawkaSchatten.MiddlePrimal.minor310Cell18Weight48,
    HlawkaSchatten.MiddlePrimal.minor310Cell18Weight49,
    HlawkaSchatten.MiddlePrimal.minor310Cell18Weight50,
    HlawkaSchatten.MiddlePrimal.minor310Cell18Weight51,
    HlawkaSchatten.MiddlePrimal.minor310Cell18Weight52,
    HlawkaSchatten.MiddlePrimal.minor310Cell18Weight53,
    HlawkaSchatten.MiddlePrimal.minor310Cell18Weight54,
    HlawkaSchatten.MiddlePrimal.minor310Cell18Weight55,
    HlawkaSchatten.MiddlePrimal.minor310Cell18Weight56,
    HlawkaSchatten.MiddlePrimal.minor310Cell18Weight57,
    HlawkaSchatten.MiddlePrimal.minor310Cell18Weight58,
    HlawkaSchatten.MiddlePrimal.minor310Cell18Weight59⟩

#print axioms solution
