-- Prove2me | solution 1 for Hlawka310.movingContactCell9Minors
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T14:39:54.396159+00:00
-- url     : https://prove2.me/submissions/ed984339-e12c-4650-9d81-20f82381adfd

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

private def minor310Cell9Weight0Corner0 : MinorBoxPowers := ⟨⟨(5257218055805,5261525937444),(5257218055805,5261525937444)⟩,⟨(9536516483244,9537093026499),(9536516483244,9537093026499)⟩,⟨(10477978633161,10478602662000),(10477978633161,10478602662000)⟩,⟨(7782797304469,7789645607324),(7782797304469,7789645607324)⟩,⟨(47520194074567,47538093584770),(47537608326054,47555518605914)⟩⟩
private theorem minor310Cell9Weight0Corner0Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (1592510043/10000000000 : ℝ)≤minorWeight p (4889/6000 : ℝ) (197/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight0Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (4889/6000:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((1592510043/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight0Corner0.range
    (RatInterval.point (4889/6000:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight0Corner1 : MinorBoxPowers := ⟨⟨(5257218055805,5261525937444),(5257218055805,5261525937444)⟩,⟨(10477978633161,10478602662000),(10477978633161,10478602662000)⟩,⟨(10477978633161,10478602662000),(10477978633161,10478602662000)⟩,⟨(8053593502227,8059712790170),(8053593502227,8059712790170)⟩,⟨(50533892139951,50553677937863),(50551899552102,50571696754202)⟩⟩
private theorem minor310Cell9Weight0Corner1Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (1592510043/10000000000 : ℝ)≤minorWeight p (4889/6000 : ℝ) (203/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight0Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (4889/6000:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((1592510043/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight0Corner1.range
    (RatInterval.point (4889/6000:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight0Corner2 : MinorBoxPowers := ⟨⟨(6322898095693,6326591484136),(6322898095693,6326591484136)⟩,⟨(9536516483244,9537093026499),(9536516483244,9537093026499)⟩,⟨(10477978633161,10478602662000),(10477978633161,10478602662000)⟩,⟨(8322206054660,8327570721289),(8322206054660,8327570721289)⟩,⟨(50937116327896,50957157860335),(50953029210527,50973080851170)⟩⟩
private theorem minor310Cell9Weight0Corner2Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (1592510043/10000000000 : ℝ)≤minorWeight p (1037/1200 : ℝ) (197/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight0Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (1037/1200:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((1592510043/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight0Corner2.range
    (RatInterval.point (1037/1200:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight0Corner3 : MinorBoxPowers := ⟨⟨(6322898095693,6326591484136),(6322898095693,6326591484136)⟩,⟨(10477978633161,10478602662000),(10477978633161,10478602662000)⟩,⟨(10477978633161,10478602662000),(10477978633161,10478602662000)⟩,⟨(8611770547784,8616287779552),(8611770547784,8616287779552)⟩,⟨(54035243516657,54057275261394),(54051699777882,54073742210908)⟩⟩
private theorem minor310Cell9Weight0Corner3Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (1592510043/10000000000 : ℝ)≤minorWeight p (1037/1200 : ℝ) (203/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight0Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (1037/1200:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((1592510043/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight0Corner3.range
    (RatInterval.point (1037/1200:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell9Weight0 (p x y z : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(4889/6000:ℚ), (1037/1200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1592510043/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(392/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell9Weight0Corner0Sound p hp) (minor310Cell9Weight0Corner1Sound p hp) (minor310Cell9Weight0Corner2Sound p hp) (minor310Cell9Weight0Corner3Sound p hp)


private def minor310Cell9Weight1Corner0 : MinorBoxPowers := ⟨⟨(9536516483244,9537093026499),(9536516483244,9537093026499)⟩,⟨(9536516483244,9537093026499),(9536516483244,9537093026499)⟩,⟨(6322898095693,6326591484136),(6322898095693,6326591484136)⟩,⟨(9661278591044,9662446798192),(9661278591044,9662446798192)⟩,⟨(47913520406306,47931663540014),(47928893011945,47947045683227)⟩⟩
private theorem minor310Cell9Weight1Corner0Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (29889899/156250000 : ℝ)≤minorWeight p (197/200 : ℝ) (197/200 : ℝ) (1037/1200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight1Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (197/200:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (1037/1200:ℚ))
  have h0 : (((29889899/156250000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight1Corner0.range
    (RatInterval.point (197/200:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (1037/1200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight1Corner1 : MinorBoxPowers := ⟨⟨(9536516483244,9537093026499),(9536516483244,9537093026499)⟩,⟨(10477978633161,10478602662000),(10477978633161,10478602662000)⟩,⟨(6322898095693,6326591484136),(6322898095693,6326591484136)⟩,⟨(9997435040400,9997444039111),(9997435040400,9997444039111)⟩,⟨(50937116327896,50957157860335),(50953029210527,50973080851170)⟩⟩
private theorem minor310Cell9Weight1Corner1Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (29889899/156250000 : ℝ)≤minorWeight p (197/200 : ℝ) (203/200 : ℝ) (1037/1200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight1Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (197/200:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (1037/1200:ℚ))
  have h0 : (((29889899/156250000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight1Corner1.range
    (RatInterval.point (197/200:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (1037/1200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight1Corner2 : MinorBoxPowers := ⟨⟨(10477978633161,10478602662000),(10477978633161,10478602662000)⟩,⟨(9536516483244,9537093026499),(9536516483244,9537093026499)⟩,⟨(6322898095693,6326591484136),(6322898095693,6326591484136)⟩,⟨(9997435040400,9997444039111),(9997435040400,9997444039111)⟩,⟨(50937116327896,50957157860335),(50953029210527,50973080851170)⟩⟩
private theorem minor310Cell9Weight1Corner2Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (29889899/156250000 : ℝ)≤minorWeight p (203/200 : ℝ) (197/200 : ℝ) (1037/1200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight1Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (203/200:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (1037/1200:ℚ))
  have h0 : (((29889899/156250000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight1Corner2.range
    (RatInterval.point (203/200:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (1037/1200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight1Corner3 : MinorBoxPowers := ⟨⟨(10477978633161,10478602662000),(10477978633161,10478602662000)⟩,⟨(10477978633161,10478602662000),(10477978633161,10478602662000)⟩,⟨(6322898095693,6326591484136),(6322898095693,6326591484136)⟩,⟨(10344055641665,10345287784135),(10344055641665,10345287784135)⟩,⟨(54035243516657,54057275261394),(54051699777882,54073742210908)⟩⟩
private theorem minor310Cell9Weight1Corner3Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (29889899/156250000 : ℝ)≤minorWeight p (203/200 : ℝ) (203/200 : ℝ) (1037/1200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight1Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (203/200:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (1037/1200:ℚ))
  have h0 : (((29889899/156250000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight1Corner3.range
    (RatInterval.point (203/200:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (1037/1200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell9Weight1 (p x y z : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(4889/6000:ℚ), (1037/1200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (29889899/156250000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(392/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(4889/6000:ℚ), (1037/1200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell9Weight1Corner0Sound p hp) (minor310Cell9Weight1Corner1Sound p hp) (minor310Cell9Weight1Corner2Sound p hp) (minor310Cell9Weight1Corner3Sound p hp)


private theorem minor310Cell9Weight2First (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(29/240:ℚ), (1201/6000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(197/100 : ℝ)^p) (1201/6000 : ℝ) := by
  let v0 : ℝ := (197/100 : ℝ)
  have h0 : (⟨(197/100:ℚ), (197/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (197/100:ℚ)
  let v2 : ℝ := (1201/6000 : ℝ)
  have h2 : (⟨(1201/6000:ℚ), (1201/6000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1201/6000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(142/125:ℚ), (57/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(517/125:ℚ), (207/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(6562002911/5000000000000:ℚ), (64441338133/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (29/240:ℚ) (13124005822,13235418175)) (right:=powerIntervalFromScaled (1201/6000:ℚ) (64028026650,64441338133)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(41919499582357/5000000000000:ℚ), (84066690404241/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (83838999164714,84066690404241)) (right:=powerIntervalFromScaled (197/100:ℚ) (83838999164714,84066690404241)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(10481515396317/1250000000000:ℚ), (42065565871187/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(1488375186277/156250000000:ℚ), (95909490186307/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(1280560533/200000000000:ℚ), (64441338133/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1201/6000:ℚ) (64028026650,64441338133)) (right:=powerIntervalFromScaled (1201/6000:ℚ) (64028026650,64441338133)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(16551244889/625000000000:ℚ), (266787139871/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(94989224781857/10000000000000:ℚ), (95644670268083/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (94989224781857/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell9Weight2Second (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((1201/6000 : ℝ)^p+(197/100 : ℝ)^p) (1201/6000 : ℝ) := by
  let v0 : ℝ := (1201/6000 : ℝ)
  have h0 : (⟨(1201/6000:ℚ), (1201/6000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1201/6000:ℚ)
  let v2 : ℝ := (197/100 : ℝ)
  have h2 : (⟨(197/100:ℚ), (197/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (197/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(142/125:ℚ), (57/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(517/125:ℚ), (207/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(1280560533/200000000000:ℚ), (64441338133/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1201/6000:ℚ) (64028026650,64441338133)) (right:=powerIntervalFromScaled (1201/6000:ℚ) (64028026650,64441338133)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(41919499582357/5000000000000:ℚ), (84066690404241/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (83838999164714,84066690404241)) (right:=powerIntervalFromScaled (197/100:ℚ) (83838999164714,84066690404241)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(20975756797841/2500000000000:ℚ), (42065565871187/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(95313838889389/10000000000000:ℚ), (95909490186307/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(16551244889/625000000000:ℚ), (266787139871/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(47523525874759/5000000000000:ℚ), (95644670268083/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (47523525874759/5000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell9Weight2Data : MinorBoxPowers := ⟨⟨(64028026650,64441338133),(64028026650,64441338133)⟩,⟨(64028026650,64441338133),(64028026650,64441338133)⟩,⟨(83838999164714,84066690404241),(83838999164714,84066690404241)⟩,⟨(255371957801,258679535213),(255371957801,258679535213)⟩,⟨(357717555942225,358026885273353),(359355703631100,359666846596326)⟩⟩

private theorem minor310Cell9Weight2 (p x y z : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(29/240:ℚ), (1201/6000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(29/240:ℚ), (1201/6000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(197/100 : ℝ)^p) : minorWeight p x y z≤(7231391/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(392/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(29/240:ℚ), (1201/6000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(29/240:ℚ), (1201/6000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(197/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell9Weight2First p hp y hy)
  have boundY : minorWeight p (1201/6000 : ℝ) y (197/100 : ℝ)≤minorWeight p (1201/6000 : ℝ) (1201/6000 : ℝ) (197/100 : ℝ) := by
    rw [minorWeight_swap p (1201/6000 : ℝ) y,minorWeight_swap p (1201/6000 : ℝ) (1201/6000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(1201/6000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell9Weight2Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell9Weight2Data) (by decide +kernel) hp
    (RatInterval.point_contains (1201/6000:ℚ)) (RatInterval.point_contains (1201/6000:ℚ)) (RatInterval.point_contains (197/100:ℚ))
  have exactUpper : ((minor310Cell9Weight2Data.range (RatInterval.point (1201/6000:ℚ)) (RatInterval.point (1201/6000:ℚ)) (RatInterval.point (197/100:ℚ))).hi:ℝ)≤
      (((7231391/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell9Weight3First (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(29/240 : ℝ)^p) (1201/6000 : ℝ) := by
  let v0 : ℝ := (29/240 : ℝ)
  have h0 : (⟨(29/240:ℚ), (29/240:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (29/240:ℚ)
  let v2 : ℝ := (1201/6000 : ℝ)
  have h2 : (⟨(1201/6000:ℚ), (1201/6000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1201/6000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(142/125:ℚ), (57/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(517/125:ℚ), (207/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(41919499582357/5000000000000:ℚ), (2309285176099/250000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (83838999164714,84066690404241)) (right:=powerIntervalFromScaled (203/100:ℚ) (92110168101850,92371407043960)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(6562002911/5000000000000:ℚ), (529416727/400000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (29/240:ℚ) (13124005822,13235418175)) (right:=powerIntervalFromScaled (29/240:ℚ) (13124005822,13235418175)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(10481515396317/1250000000000:ℚ), (18476928492427/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(1488375186277/156250000000:ℚ), (52659246203417/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(1280560533/200000000000:ℚ), (64441338133/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1201/6000:ℚ) (64028026650,64441338133)) (right:=powerIntervalFromScaled (1201/6000:ℚ) (64028026650,64441338133)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(16551244889/625000000000:ℚ), (266787139871/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(94989224781857/10000000000000:ℚ), (10505367248861/1000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (94989224781857/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell9Weight3Second (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((1201/6000 : ℝ)^p+(29/240 : ℝ)^p) (197/100 : ℝ)≤0 := by
  let v0 : ℝ := (1201/6000 : ℝ)
  have h0 : (⟨(1201/6000:ℚ), (1201/6000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1201/6000:ℚ)
  let v2 : ℝ := (29/240 : ℝ)
  have h2 : (⟨(29/240:ℚ), (29/240:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (29/240:ℚ)
  let v4 : ℝ := (197/100 : ℝ)
  have h4 : (⟨(197/100:ℚ), (197/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (197/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(142/125:ℚ), (57/50:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(517/125:ℚ), (207/50:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(1280560533/200000000000:ℚ), (64441338133/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1201/6000:ℚ) (64028026650,64441338133)) (right:=powerIntervalFromScaled (1201/6000:ℚ) (64028026650,64441338133)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(6562002911/5000000000000:ℚ), (529416727/400000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (29/240:ℚ) (13124005822,13235418175)) (right:=powerIntervalFromScaled (29/240:ℚ) (13124005822,13235418175)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(9644004059/1250000000000:ℚ), (19419189077/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(10955588611/1250000000000:ℚ), (5534468887/625000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(41919499582357/5000000000000:ℚ), (84066690404241/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (83838999164714,84066690404241)) (right:=powerIntervalFromScaled (197/100:ℚ) (83838999164714,84066690404241)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(346758100545257/10000000000000:ℚ), (174018049136779/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-34794845356467/1000000000000:ℚ), (-69333909808613/2000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-69333909808613/2000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell9Weight3Data : MinorBoxPowers := ⟨⟨(64028026650,64441338133),(64028026650,64441338133)⟩,⟨(83838999164714,84066690404241),(83838999164714,84066690404241)⟩,⟨(13124005822,13235418175),(13124005822,13235418175)⟩,⟨(3461609713303,3474518823857),(3461609713303,3474518823857)⟩,⟨(357353059672653,357661985707402),(358988366492667,359299102612389)⟩⟩

private theorem minor310Cell9Weight3 (p x y z : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(29/240:ℚ), (1201/6000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(29/240:ℚ), (1201/6000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(29/240 : ℝ)^p) : minorWeight p x y z≤(48614651/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(392/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(29/240:ℚ), (1201/6000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(29/240 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell9Weight3First p hp y hy)
  have boundY : minorWeight p (1201/6000 : ℝ) y (29/240 : ℝ)≤minorWeight p (1201/6000 : ℝ) (197/100 : ℝ) (29/240 : ℝ) := by
    rw [minorWeight_swap p (1201/6000 : ℝ) y,minorWeight_swap p (1201/6000 : ℝ) (197/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(197/100 : ℝ)) (by norm_num : 0≤(1201/6000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell9Weight3Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell9Weight3Data) (by decide +kernel) hp
    (RatInterval.point_contains (1201/6000:ℚ)) (RatInterval.point_contains (197/100:ℚ)) (RatInterval.point_contains (29/240:ℚ))
  have exactUpper : ((minor310Cell9Weight3Data.range (RatInterval.point (1201/6000:ℚ)) (RatInterval.point (197/100:ℚ)) (RatInterval.point (29/240:ℚ))).hi:ℝ)≤
      (((48614651/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell9Weight4Corner0 : MinorBoxPowers := ⟨⟨(13709159412087,13714677043953),(13709159412087,13714677043953)⟩,⟨(13709159412087,13714677043953),(13709159412087,13714677043953)⟩,⟨(18425446416706,18439815111859),(18425446416706,18439815111859)⟩,⟨(12567906634687,12578025276533),(12567906634687,12578025276533)⟩,⟨(129328167405782,129408184539539),(129448669762217,129528790601302)⟩⟩
private theorem minor310Cell9Weight4Corner0Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (877247833/10000000000 : ℝ)≤minorWeight p (1327/1200 : ℝ) (1327/1200 : ℝ) (7291/6000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight4Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (1327/1200:ℚ))
    (RatInterval.point_contains (1327/1200:ℚ)) (RatInterval.point_contains (7291/6000:ℚ))
  have h0 : (((877247833/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight4Corner0.range
    (RatInterval.point (1327/1200:ℚ)) (RatInterval.point (1327/1200:ℚ))
    (RatInterval.point (7291/6000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight4Corner1 : MinorBoxPowers := ⟨⟨(13709159412087,13714677043953),(13709159412087,13714677043953)⟩,⟨(18425446416706,18439815111859),(18425446416706,18439815111859)⟩,⟨(18425446416706,18439815111859),(18425446416706,18439815111859)⟩,⟨(13988714158867,14005257499078),(13988714158867,14005257499078)⟩,⟨(152470776343527,152571180905224),(152644477570395,152745038540643)⟩⟩
private theorem minor310Cell9Weight4Corner1Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (877247833/10000000000 : ℝ)≤minorWeight p (1327/1200 : ℝ) (7291/6000 : ℝ) (7291/6000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight4Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (1327/1200:ℚ))
    (RatInterval.point_contains (7291/6000:ℚ)) (RatInterval.point_contains (7291/6000:ℚ))
  have h0 : (((877247833/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight4Corner1.range
    (RatInterval.point (1327/1200:ℚ)) (RatInterval.point (7291/6000:ℚ))
    (RatInterval.point (7291/6000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight4Corner2 : MinorBoxPowers := ⟨⟨(18425446416706,18439815111859),(18425446416706,18439815111859)⟩,⟨(13709159412087,13714677043953),(13709159412087,13714677043953)⟩,⟨(18425446416706,18439815111859),(18425446416706,18439815111859)⟩,⟨(13988714158867,14005257499078),(13988714158867,14005257499078)⟩,⟨(152470776343527,152571180905224),(152644477570395,152745038540643)⟩⟩
private theorem minor310Cell9Weight4Corner2Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (877247833/10000000000 : ℝ)≤minorWeight p (7291/6000 : ℝ) (1327/1200 : ℝ) (7291/6000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight4Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (7291/6000:ℚ))
    (RatInterval.point_contains (1327/1200:ℚ)) (RatInterval.point_contains (7291/6000:ℚ))
  have h0 : (((877247833/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight4Corner2.range
    (RatInterval.point (7291/6000:ℚ)) (RatInterval.point (1327/1200:ℚ))
    (RatInterval.point (7291/6000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight4Corner3 : MinorBoxPowers := ⟨⟨(18425446416706,18439815111859),(18425446416706,18439815111859)⟩,⟨(18425446416706,18439815111859),(18425446416706,18439815111859)⟩,⟨(18425446416706,18439815111859),(18425446416706,18439815111859)⟩,⟨(15570144615683,15594438181123),(15570144615683,15594438181123)⟩,⟨(177132985308555,177256051758347),(177365266163834,177488550197453)⟩⟩
private theorem minor310Cell9Weight4Corner3Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (877247833/10000000000 : ℝ)≤minorWeight p (7291/6000 : ℝ) (7291/6000 : ℝ) (7291/6000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight4Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (7291/6000:ℚ))
    (RatInterval.point_contains (7291/6000:ℚ)) (RatInterval.point_contains (7291/6000:ℚ))
  have h0 : (((877247833/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight4Corner3.range
    (RatInterval.point (7291/6000:ℚ)) (RatInterval.point (7291/6000:ℚ))
    (RatInterval.point (7291/6000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell9Weight4 (p x y z : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(1327/1200:ℚ), (7291/6000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(1327/1200:ℚ), (7291/6000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(1327/1200:ℚ), (7291/6000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (877247833/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(392/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(1327/1200:ℚ), (7291/6000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell9Weight4Corner0Sound p hp) (minor310Cell9Weight4Corner1Sound p hp) (minor310Cell9Weight4Corner2Sound p hp) (minor310Cell9Weight4Corner3Sound p hp)


private def minor310Cell9Weight5Corner0 : MinorBoxPowers := ⟨⟨(4926901299027,4931346142903),(4926901299027,4931346142903)⟩,⟨(9087893848355,9089001155989),(9087893848355,9089001155989)⟩,⟨(10971286006596,10972583275582),(10971286006596,10972583275582)⟩,⟨(7469756861041,7477406730674),(7469756861041,7477406730674)⟩,⟨(46620752755998,46638098127414),(46642239709975,46659598270738)⟩⟩
private theorem minor310Cell9Weight5Corner0Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (758557073/5000000000 : ℝ)≤minorWeight p (4789/6000 : ℝ) (97/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight5Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (4789/6000:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((758557073/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight5Corner0.range
    (RatInterval.point (4789/6000:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight5Corner1 : MinorBoxPowers := ⟨⟨(4926901299027,4931346142903),(4926901299027,4931346142903)⟩,⟨(10971286006596,10972583275582),(10971286006596,10972583275582)⟩,⟨(10971286006596,10972583275582),(10971286006596,10972583275582)⟩,⟨(7998731614963,8005001206469),(7998731614963,8005001206469)⟩,⟨(52678960862692,52700115906587),(52702164211205,52723334183365)⟩⟩
private theorem minor310Cell9Weight5Corner1Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (758557073/5000000000 : ℝ)≤minorWeight p (4789/6000 : ℝ) (103/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight5Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (4789/6000:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((758557073/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight5Corner1.range
    (RatInterval.point (4789/6000:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight5Corner2 : MinorBoxPowers := ⟨⟨(6713768275201,6717176695728),(6713768275201,6717176695728)⟩,⟨(9087893848355,9089001155989),(9087893848355,9089001155989)⟩,⟨(10971286006596,10972583275582),(10971286006596,10972583275582)⟩,⟨(8357928318279,8363190322295),(8357928318279,8363190322295)⟩,⟨(52361210416967,52382161279848),(52380324129477,52401287261353)⟩⟩
private theorem minor310Cell9Weight5Corner2Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (758557073/5000000000 : ℝ)≤minorWeight p (1057/1200 : ℝ) (97/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight5Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (1057/1200:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((758557073/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight5Corner2.range
    (RatInterval.point (1057/1200:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight5Corner3 : MinorBoxPowers := ⟨⟨(6713768275201,6717176695728),(6713768275201,6717176695728)⟩,⟨(10971286006596,10972583275582),(10971286006596,10972583275582)⟩,⟨(10971286006596,10972583275582),(10971286006596,10972583275582)⟩,⟨(8949799400258,8953284344593),(8949799400258,8953284344593)⟩,⟨(58700800819914,58725910014404),(58721474556106,58746597592220)⟩⟩
private theorem minor310Cell9Weight5Corner3Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (758557073/5000000000 : ℝ)≤minorWeight p (1057/1200 : ℝ) (103/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight5Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (1057/1200:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((758557073/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight5Corner3.range
    (RatInterval.point (1057/1200:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell9Weight5 (p x y z : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(4789/6000:ℚ), (1057/1200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (758557073/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(392/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell9Weight5Corner0Sound p hp) (minor310Cell9Weight5Corner1Sound p hp) (minor310Cell9Weight5Corner2Sound p hp) (minor310Cell9Weight5Corner3Sound p hp)


private def minor310Cell9Weight6Corner0 : MinorBoxPowers := ⟨⟨(9087893848355,9089001155989),(9087893848355,9089001155989)⟩,⟨(9087893848355,9089001155989),(9087893848355,9089001155989)⟩,⟨(6713768275201,6717176695728),(6713768275201,6717176695728)⟩,⟨(9329095827513,9331369359428),(9329095827513,9331369359428)⟩,⟨(46318375497683,46335535515174),(46335968492643,46353139281399)⟩⟩
private theorem minor310Cell9Weight6Corner0Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (1820469703/10000000000 : ℝ)≤minorWeight p (97/100 : ℝ) (97/100 : ℝ) (1057/1200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight6Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (97/100:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (1057/1200:ℚ))
  have h0 : (((1820469703/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight6Corner0.range
    (RatInterval.point (97/100:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (1057/1200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight6Corner1 : MinorBoxPowers := ⟨⟨(9087893848355,9089001155989),(9087893848355,9089001155989)⟩,⟨(10971286006596,10972583275582),(10971286006596,10972583275582)⟩,⟨(6713768275201,6717176695728),(6713768275201,6717176695728)⟩,⟨(9989740646545,9989776625873),(9989740646545,9989776625873)⟩,⟨(52361210416967,52382161279848),(52380324129477,52401287261353)⟩⟩
private theorem minor310Cell9Weight6Corner1Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (1820469703/10000000000 : ℝ)≤minorWeight p (97/100 : ℝ) (103/100 : ℝ) (1057/1200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight6Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (97/100:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (1057/1200:ℚ))
  have h0 : (((1820469703/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight6Corner1.range
    (RatInterval.point (97/100:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (1057/1200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight6Corner2 : MinorBoxPowers := ⟨⟨(10971286006596,10972583275582),(10971286006596,10972583275582)⟩,⟨(9087893848355,9089001155989),(9087893848355,9089001155989)⟩,⟨(6713768275201,6717176695728),(6713768275201,6717176695728)⟩,⟨(9989740646545,9989776625873),(9989740646545,9989776625873)⟩,⟨(52361210416967,52382161279848),(52380324129477,52401287261353)⟩⟩
private theorem minor310Cell9Weight6Corner2Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (1820469703/10000000000 : ℝ)≤minorWeight p (103/100 : ℝ) (97/100 : ℝ) (1057/1200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight6Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (103/100:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (1057/1200:ℚ))
  have h0 : (((1820469703/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight6Corner2.range
    (RatInterval.point (103/100:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (1057/1200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight6Corner3 : MinorBoxPowers := ⟨⟨(10971286006596,10972583275582),(10971286006596,10972583275582)⟩,⟨(10971286006596,10972583275582),(10971286006596,10972583275582)⟩,⟨(6713768275201,6717176695728),(6713768275201,6717176695728)⟩,⟨(10694640110239,10697169375295),(10694640110239,10697169375295)⟩,⟨(58700800819914,58725910014404),(58721474556106,58746597592220)⟩⟩
private theorem minor310Cell9Weight6Corner3Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (1820469703/10000000000 : ℝ)≤minorWeight p (103/100 : ℝ) (103/100 : ℝ) (1057/1200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight6Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (103/100:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (1057/1200:ℚ))
  have h0 : (((1820469703/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight6Corner3.range
    (RatInterval.point (103/100:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (1057/1200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell9Weight6 (p x y z : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(4789/6000:ℚ), (1057/1200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1820469703/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(392/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(4789/6000:ℚ), (1057/1200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell9Weight6Corner0Sound p hp) (minor310Cell9Weight6Corner1Sound p hp) (minor310Cell9Weight6Corner2Sound p hp) (minor310Cell9Weight6Corner3Sound p hp)


private theorem minor310Cell9Weight7First (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(107/1200:ℚ), (1391/6000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(97/50 : ℝ)^p) (1391/6000 : ℝ) := by
  let v0 : ℝ := (97/50 : ℝ)
  have h0 : (⟨(97/50:ℚ), (97/50:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97/50:ℚ)
  let v2 : ℝ := (1391/6000 : ℝ)
  have h2 : (⟨(1391/6000:ℚ), (1391/6000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1391/6000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(142/125:ℚ), (57/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(517/125:ℚ), (207/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(5054008281/10000000000000:ℚ), (102138989867/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (107/1200:ℚ) (5054008281,5103112461)) (right:=powerIntervalFromScaled (1391/6000:ℚ) (101543531186,102138989867)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(39949949015273/5000000000000:ℚ), (40055986896191/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (79899898030546,80111973792382)) (right:=powerIntervalFromScaled (97/50:ℚ) (79899898030546,80111973792382)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(79904952038827/10000000000000:ℚ), (80214112782249/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(90772025516107/10000000000000:ℚ), (22861022142941/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(50771765593/5000000000000:ℚ), (102138989867/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1391/6000:ℚ) (101543531186,102138989867)) (right:=powerIntervalFromScaled (1391/6000:ℚ) (101543531186,102138989867)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(83996808997/2000000000000:ℚ), (8457108361/200000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(90349170098057/10000000000000:ℚ), (91024104526779/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (90349170098057/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell9Weight7Second (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((1391/6000 : ℝ)^p+(97/50 : ℝ)^p) (1391/6000 : ℝ) := by
  let v0 : ℝ := (1391/6000 : ℝ)
  have h0 : (⟨(1391/6000:ℚ), (1391/6000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1391/6000:ℚ)
  let v2 : ℝ := (97/50 : ℝ)
  have h2 : (⟨(97/50:ℚ), (97/50:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97/50:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(142/125:ℚ), (57/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(517/125:ℚ), (207/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(50771765593/5000000000000:ℚ), (102138989867/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1391/6000:ℚ) (101543531186,102138989867)) (right:=powerIntervalFromScaled (1391/6000:ℚ) (101543531186,102138989867)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(39949949015273/5000000000000:ℚ), (40055986896191/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (79899898030546,80111973792382)) (right:=powerIntervalFromScaled (97/50:ℚ) (79899898030546,80111973792382)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(20000360390433/2500000000000:ℚ), (80214112782249/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(90881637614127/10000000000000:ℚ), (22861022142941/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(83996808997/2000000000000:ℚ), (8457108361/200000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(90458782196077/10000000000000:ℚ), (91024104526779/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (90458782196077/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell9Weight7Data : MinorBoxPowers := ⟨⟨(101543531186,102138989867),(101543531186,102138989867)⟩,⟨(101543531186,102138989867),(101543531186,102138989867)⟩,⟨(79899898030546,80111973792382),(79899898030546,80111973792382)⟩,⟨(356944755618,361143330199),(356944755618,361143330199)⟩,⟨(330479189365095,330758634963367),(331959699076978,332240755402613)⟩⟩

private theorem minor310Cell9Weight7 (p x y z : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(107/1200:ℚ), (1391/6000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(107/1200:ℚ), (1391/6000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(97/50 : ℝ)^p) : minorWeight p x y z≤(1092787/1000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(392/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(107/1200:ℚ), (1391/6000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(107/1200:ℚ), (1391/6000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(97/50 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell9Weight7First p hp y hy)
  have boundY : minorWeight p (1391/6000 : ℝ) y (97/50 : ℝ)≤minorWeight p (1391/6000 : ℝ) (1391/6000 : ℝ) (97/50 : ℝ) := by
    rw [minorWeight_swap p (1391/6000 : ℝ) y,minorWeight_swap p (1391/6000 : ℝ) (1391/6000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(1391/6000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell9Weight7Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell9Weight7Data) (by decide +kernel) hp
    (RatInterval.point_contains (1391/6000:ℚ)) (RatInterval.point_contains (1391/6000:ℚ)) (RatInterval.point_contains (97/50:ℚ))
  have exactUpper : ((minor310Cell9Weight7Data.range (RatInterval.point (1391/6000:ℚ)) (RatInterval.point (1391/6000:ℚ)) (RatInterval.point (97/50:ℚ))).hi:ℝ)≤
      (((1092787/1000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell9Weight8First (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(107/1200 : ℝ)^p) (1391/6000 : ℝ) := by
  let v0 : ℝ := (107/1200 : ℝ)
  have h0 : (⟨(107/1200:ℚ), (107/1200:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (107/1200:ℚ)
  let v2 : ℝ := (1391/6000 : ℝ)
  have h2 : (⟨(1391/6000:ℚ), (1391/6000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1391/6000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(142/125:ℚ), (57/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(517/125:ℚ), (207/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(39949949015273/5000000000000:ℚ), (48362982582979/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (79899898030546,80111973792382)) (right:=powerIntervalFromScaled (103/50:ℚ) (96446751204731,96725965165958)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(5054008281/10000000000000:ℚ), (5103112461/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (107/1200:ℚ) (5054008281,5103112461)) (right:=powerIntervalFromScaled (107/1200:ℚ) (5054008281,5103112461)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(79904952038827/10000000000000:ℚ), (96731068278419/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(90772025516107/10000000000000:ℚ), (55136708918699/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(50771765593/5000000000000:ℚ), (102138989867/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1391/6000:ℚ) (101543531186,102138989867)) (right:=powerIntervalFromScaled (1391/6000:ℚ) (101543531186,102138989867)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(83996808997/2000000000000:ℚ), (8457108361/200000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(90349170098057/10000000000000:ℚ), (109853433792413/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (90349170098057/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell9Weight8Second (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((1391/6000 : ℝ)^p+(107/1200 : ℝ)^p) (97/50 : ℝ)≤0 := by
  let v0 : ℝ := (1391/6000 : ℝ)
  have h0 : (⟨(1391/6000:ℚ), (1391/6000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1391/6000:ℚ)
  let v2 : ℝ := (107/1200 : ℝ)
  have h2 : (⟨(107/1200:ℚ), (107/1200:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (107/1200:ℚ)
  let v4 : ℝ := (97/50 : ℝ)
  have h4 : (⟨(97/50:ℚ), (97/50:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97/50:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(142/125:ℚ), (57/50:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(517/125:ℚ), (207/50:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(50771765593/5000000000000:ℚ), (102138989867/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1391/6000:ℚ) (101543531186,102138989867)) (right:=powerIntervalFromScaled (1391/6000:ℚ) (101543531186,102138989867)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(5054008281/10000000000000:ℚ), (5103112461/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (107/1200:ℚ) (5054008281,5103112461)) (right:=powerIntervalFromScaled (107/1200:ℚ) (5054008281,5103112461)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(106597539467/10000000000000:ℚ), (13405262791/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(60547402417/5000000000000:ℚ), (61127998327/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(39949949015273/5000000000000:ℚ), (40055986896191/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (79899898030546,80111973792382)) (right:=powerIntervalFromScaled (97/50:ℚ) (79899898030546,80111973792382)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(165232989127169/5000000000000:ℚ), (165831785750231/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-82885619173907/2500000000000:ℚ), (-82585930564421/2500000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-82585930564421/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell9Weight8Data : MinorBoxPowers := ⟨⟨(101543531186,102138989867),(101543531186,102138989867)⟩,⟨(79899898030546,80111973792382),(79899898030546,80111973792382)⟩,⟨(5054008281,5103112461),(5054008281,5103112461)⟩,⟨(4021559280446,4034433528770),(4021559280446,4034433528770)⟩,⟨(329810234675056,330088953006797),(331285737928980,331566060816998)⟩⟩

private theorem minor310Cell9Weight8 (p x y z : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(107/1200:ℚ), (1391/6000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(107/1200:ℚ), (1391/6000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(107/1200 : ℝ)^p) : minorWeight p x y z≤(24465181/2000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(392/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(107/1200:ℚ), (1391/6000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(107/1200 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell9Weight8First p hp y hy)
  have boundY : minorWeight p (1391/6000 : ℝ) y (107/1200 : ℝ)≤minorWeight p (1391/6000 : ℝ) (97/50 : ℝ) (107/1200 : ℝ) := by
    rw [minorWeight_swap p (1391/6000 : ℝ) y,minorWeight_swap p (1391/6000 : ℝ) (97/50 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(97/50 : ℝ)) (by norm_num : 0≤(1391/6000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell9Weight8Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell9Weight8Data) (by decide +kernel) hp
    (RatInterval.point_contains (1391/6000:ℚ)) (RatInterval.point_contains (97/50:ℚ)) (RatInterval.point_contains (107/1200:ℚ))
  have exactUpper : ((minor310Cell9Weight8Data.range (RatInterval.point (1391/6000:ℚ)) (RatInterval.point (97/50:ℚ)) (RatInterval.point (107/1200:ℚ))).hi:ℝ)≤
      (((24465181/2000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell9Weight9Corner0 : MinorBoxPowers := ⟨⟨(11975345689150,11978099493872),(11975345689150,11978099493872)⟩,⟨(11975345689150,11978099493872),(11975345689150,11978099493872)⟩,⟨(20736824818360,20756124489735),(20736824818360,20756124489735)⟩,⟨(11395119916545,11400361275557),(11395119916545,11400361275557)⟩,⟨(123891823361208,123967190572340),(124007465743964,124082931276897)⟩⟩
private theorem minor310Cell9Weight9Corner0Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (195809131/2500000000 : ℝ)≤minorWeight p (1271/1200 : ℝ) (1271/1200 : ℝ) (7571/6000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight9Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (1271/1200:ℚ))
    (RatInterval.point_contains (1271/1200:ℚ)) (RatInterval.point_contains (7571/6000:ℚ))
  have h0 : (((195809131/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight9Corner0.range
    (RatInterval.point (1271/1200:ℚ)) (RatInterval.point (1271/1200:ℚ))
    (RatInterval.point (7571/6000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight9Corner1 : MinorBoxPowers := ⟨⟨(11975345689150,11978099493872),(11975345689150,11978099493872)⟩,⟨(20736824818360,20756124489735),(20736824818360,20756124489735)⟩,⟨(20736824818360,20756124489735),(20736824818360,20756124489735)⟩,⟨(13902654085911,13918793201362),(13902654085911,13918793201362)⟩,⟨(167400022753390,167514039504598),(167617812932465,167732030716569)⟩⟩
private theorem minor310Cell9Weight9Corner1Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (195809131/2500000000 : ℝ)≤minorWeight p (1271/1200 : ℝ) (7571/6000 : ℝ) (7571/6000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight9Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (1271/1200:ℚ))
    (RatInterval.point_contains (7571/6000:ℚ)) (RatInterval.point_contains (7571/6000:ℚ))
  have h0 : (((195809131/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight9Corner1.range
    (RatInterval.point (1271/1200:ℚ)) (RatInterval.point (7571/6000:ℚ))
    (RatInterval.point (7571/6000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight9Corner2 : MinorBoxPowers := ⟨⟨(20736824818360,20756124489735),(20736824818360,20756124489735)⟩,⟨(11975345689150,11978099493872),(11975345689150,11978099493872)⟩,⟨(20736824818360,20756124489735),(20736824818360,20756124489735)⟩,⟨(13902654085911,13918793201362),(13902654085911,13918793201362)⟩,⟨(167400022753390,167514039504598),(167617812932465,167732030716569)⟩⟩
private theorem minor310Cell9Weight9Corner2Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (195809131/2500000000 : ℝ)≤minorWeight p (7571/6000 : ℝ) (1271/1200 : ℝ) (7571/6000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight9Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (7571/6000:ℚ))
    (RatInterval.point_contains (1271/1200:ℚ)) (RatInterval.point_contains (7571/6000:ℚ))
  have h0 : (((195809131/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight9Corner2.range
    (RatInterval.point (7571/6000:ℚ)) (RatInterval.point (1271/1200:ℚ))
    (RatInterval.point (7571/6000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight9Corner3 : MinorBoxPowers := ⟨⟨(20736824818360,20756124489735),(20736824818360,20756124489735)⟩,⟨(20736824818360,20756124489735),(20736824818360,20756124489735)⟩,⟨(20736824818360,20756124489735),(20736824818360,20756124489735)⟩,⟨(16961979518255,16993567089636),(16961979518255,16993567089636)⟩,⟨(216063682650142,216224176665601),(216401845889428,216562672931355)⟩⟩
private theorem minor310Cell9Weight9Corner3Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (195809131/2500000000 : ℝ)≤minorWeight p (7571/6000 : ℝ) (7571/6000 : ℝ) (7571/6000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight9Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (7571/6000:ℚ))
    (RatInterval.point_contains (7571/6000:ℚ)) (RatInterval.point_contains (7571/6000:ℚ))
  have h0 : (((195809131/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight9Corner3.range
    (RatInterval.point (7571/6000:ℚ)) (RatInterval.point (7571/6000:ℚ))
    (RatInterval.point (7571/6000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell9Weight9 (p x y z : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(1271/1200:ℚ), (7571/6000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(1271/1200:ℚ), (7571/6000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(1271/1200:ℚ), (7571/6000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (195809131/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(392/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(1271/1200:ℚ), (7571/6000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell9Weight9Corner0Sound p hp) (minor310Cell9Weight9Corner1Sound p hp) (minor310Cell9Weight9Corner2Sound p hp) (minor310Cell9Weight9Corner3Sound p hp)


private def minor310Cell9Weight10Corner0 : MinorBoxPowers := ⟨⟨(4611019985641,4615569434369),(4611019985641,4615569434369)⟩,⟨(8653874382016,8655468362640),(8653874382016,8655468362640)⟩,⟨(11480179718161,11482201183136),(11480179718161,11482201183136)⟩,⟨(7163790611564,7172179563544),(7163790611564,7172179563544)⟩,⟨(45867258731344,45884143107361),(45892704333967,45909604229312)⟩⟩
private theorem minor310Cell9Weight10Corner0Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (1441652129/10000000000 : ℝ)≤minorWeight p (1563/2000 : ℝ) (191/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight10Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (1563/2000:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((1441652129/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight10Corner0.range
    (RatInterval.point (1563/2000:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight10Corner1 : MinorBoxPowers := ⟨⟨(4611019985641,4615569434369),(4611019985641,4615569434369)⟩,⟨(11480179718161,11482201183136),(11480179718161,11482201183136)⟩,⟨(11480179718161,11482201183136),(11480179718161,11482201183136)⟩,⟨(7938375006412,7944808433725),(7938375006412,7944808433725)⟩,⟨(55012915722611,55035584552056),(55041740437078,55064428113821)⟩⟩
private theorem minor310Cell9Weight10Corner1Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (1441652129/10000000000 : ℝ)≤minorWeight p (1563/2000 : ℝ) (209/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight10Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (1563/2000:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((1441652129/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight10Corner1.range
    (RatInterval.point (1563/2000:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight10Corner2 : MinorBoxPowers := ⟨⟨(7120790289125,7123871185962),(7120790289125,7123871185962)⟩,⟨(8653874382016,8655468362640),(8653874382016,8655468362640)⟩,⟨(11480179718161,11482201183136),(11480179718161,11482201183136)⟩,⟨(8388090836124,8393265739713),(8388090836124,8393265739713)⟩,⟨(53955309828047,53977289673356),(53977597454616,53999591767981)⟩⟩
private theorem minor310Cell9Weight10Corner2Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (1441652129/10000000000 : ℝ)≤minorWeight p (359/400 : ℝ) (191/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight10Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (359/400:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((1441652129/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight10Corner2.range
    (RatInterval.point (359/400:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight10Corner3 : MinorBoxPowers := ⟨⟨(7120790289125,7123871185962),(7120790289125,7123871185962)⟩,⟨(11480179718161,11482201183136),(11480179718161,11482201183136)⟩,⟨(11480179718161,11482201183136),(11480179718161,11482201183136)⟩,⟨(9295052613280,9297437110236),(9295052613280,9297437110236)⟩,⟨(63690037663577,63718536948066),(63715396235796,63743912998859)⟩⟩
private theorem minor310Cell9Weight10Corner3Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (1441652129/10000000000 : ℝ)≤minorWeight p (359/400 : ℝ) (209/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight10Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (359/400:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((1441652129/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight10Corner3.range
    (RatInterval.point (359/400:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell9Weight10 (p x y z : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(1563/2000:ℚ), (359/400:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1441652129/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(392/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell9Weight10Corner0Sound p hp) (minor310Cell9Weight10Corner1Sound p hp) (minor310Cell9Weight10Corner2Sound p hp) (minor310Cell9Weight10Corner3Sound p hp)


private def minor310Cell9Weight11Corner0 : MinorBoxPowers := ⟨⟨(8653874382016,8655468362640),(8653874382016,8655468362640)⟩,⟨(8653874382016,8655468362640),(8653874382016,8655468362640)⟩,⟨(7120790289125,7123871185962),(7120790289125,7123871185962)⟩,⟨(9003423673902,9006740709472),(9003423673902,9006740709472)⟩,⟨(44885202248732,44901490292444),(44904567869814,44920867623034)⟩⟩
private theorem minor310Cell9Weight11Corner0Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (1733778017/10000000000 : ℝ)≤minorWeight p (191/200 : ℝ) (191/200 : ℝ) (359/400 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight11Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (191/200:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (359/400:ℚ))
  have h0 : (((1733778017/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight11Corner0.range
    (RatInterval.point (191/200:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (359/400:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight11Corner1 : MinorBoxPowers := ⟨⟨(8653874382016,8655468362640),(8653874382016,8655468362640)⟩,⟨(11480179718161,11482201183136),(11480179718161,11482201183136)⟩,⟨(7120790289125,7123871185962),(7120790289125,7123871185962)⟩,⟨(9976918274199,9976999169501),(9976918274199,9976999169501)⟩,⟨(53955309828047,53977289673356),(53977597454616,53999591767981)⟩⟩
private theorem minor310Cell9Weight11Corner1Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (1733778017/10000000000 : ℝ)≤minorWeight p (191/200 : ℝ) (209/200 : ℝ) (359/400 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight11Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (191/200:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (359/400:ℚ))
  have h0 : (((1733778017/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight11Corner1.range
    (RatInterval.point (191/200:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (359/400:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight11Corner2 : MinorBoxPowers := ⟨⟨(11480179718161,11482201183136),(11480179718161,11482201183136)⟩,⟨(8653874382016,8655468362640),(8653874382016,8655468362640)⟩,⟨(7120790289125,7123871185962),(7120790289125,7123871185962)⟩,⟨(9976918274199,9976999169501),(9976918274199,9976999169501)⟩,⟨(53955309828047,53977289673356),(53977597454616,53999591767981)⟩⟩
private theorem minor310Cell9Weight11Corner2Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (1733778017/10000000000 : ℝ)≤minorWeight p (209/200 : ℝ) (191/200 : ℝ) (359/400 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight11Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (209/200:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (359/400:ℚ))
  have h0 : (((1733778017/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight11Corner2.range
    (RatInterval.point (209/200:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (359/400:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight11Corner3 : MinorBoxPowers := ⟨⟨(11480179718161,11482201183136),(11480179718161,11482201183136)⟩,⟨(11480179718161,11482201183136),(11480179718161,11482201183136)⟩,⟨(7120790289125,7123871185962),(7120790289125,7123871185962)⟩,⟨(11051779510375,11055671914963),(11051779510375,11055671914963)⟩,⟨(63690037663577,63718536948066),(63715396235796,63743912998859)⟩⟩
private theorem minor310Cell9Weight11Corner3Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (1733778017/10000000000 : ℝ)≤minorWeight p (209/200 : ℝ) (209/200 : ℝ) (359/400 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight11Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (209/200:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (359/400:ℚ))
  have h0 : (((1733778017/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight11Corner3.range
    (RatInterval.point (209/200:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (359/400:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell9Weight11 (p x y z : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(1563/2000:ℚ), (359/400:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1733778017/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(392/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(1563/2000:ℚ), (359/400:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell9Weight11Corner0Sound p hp) (minor310Cell9Weight11Corner1Sound p hp) (minor310Cell9Weight11Corner2Sound p hp) (minor310Cell9Weight11Corner3Sound p hp)


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private theorem minor310Cell9Weight12First (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(23/400:ℚ), (527/2000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(191/100 : ℝ)^p) (527/2000 : ℝ) := by
  let v0 : ℝ := (191/100 : ℝ)
  have h0 : (⟨(191/100:ℚ), (191/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (191/100:ℚ)
  let v2 : ℝ := (527/2000 : ℝ)
  have h2 : (⟨(527/2000:ℚ), (527/2000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (527/2000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(142/125:ℚ), (57/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(517/125:ℚ), (207/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(1274550453/10000000000000:ℚ), (76302369933/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (23/400:ℚ) (1274550453,1289194255)) (right:=powerIntervalFromScaled (527/2000:ℚ) (151792790652,152604739866)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(19022195830777/2500000000000:ℚ), (7628598762959/1000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (76088783323108,76285987629590)) (right:=powerIntervalFromScaled (191/100:ℚ) (76088783323108,76285987629590)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(76090057873561/10000000000000:ℚ), (4777412023091/625000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(17287661148873/2000000000000:ℚ), (4356999765059/500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(37948197663/2500000000000:ℚ), (76302369933/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (527/2000:ℚ) (151792790652,152604739866)) (right:=powerIntervalFromScaled (527/2000:ℚ) (151792790652,152604739866)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(78476872767/1250000000000:ℚ), (315891811523/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(85806522121319/10000000000000:ℚ), (21628045079761/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (85806522121319/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell9Weight12Second (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((527/2000 : ℝ)^p+(191/100 : ℝ)^p) (527/2000 : ℝ) := by
  let v0 : ℝ := (527/2000 : ℝ)
  have h0 : (⟨(527/2000:ℚ), (527/2000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (527/2000:ℚ)
  let v2 : ℝ := (191/100 : ℝ)
  have h2 : (⟨(191/100:ℚ), (191/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (191/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(142/125:ℚ), (57/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(517/125:ℚ), (207/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(37948197663/2500000000000:ℚ), (76302369933/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (527/2000:ℚ) (151792790652,152604739866)) (right:=powerIntervalFromScaled (527/2000:ℚ) (151792790652,152604739866)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(19022195830777/2500000000000:ℚ), (7628598762959/1000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (76088783323108,76285987629590)) (right:=powerIntervalFromScaled (191/100:ℚ) (76088783323108,76285987629590)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(476503600711/62500000000:ℚ), (4777412023091/625000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(86609294465231/10000000000000:ℚ), (4356999765059/500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(78476872767/1250000000000:ℚ), (315891811523/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(17195502168437/2000000000000:ℚ), (21628045079761/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (17195502168437/2000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell9Weight12Data : MinorBoxPowers := ⟨⟨(151792790652,152604739866),(151792790652,152604739866)⟩,⟨(151792790652,152604739866),(151792790652,152604739866)⟩,⟨(76088783323108,76285987629590),(76088783323108,76285987629590)⟩,⟨(477947079917,483073893317),(477947079917,483073893317)⟩,⟨(305151241264612,305403385920797),(306487612682561,306741185458583)⟩⟩

private theorem minor310Cell9Weight12 (p x y z : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(23/400:ℚ), (527/2000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(23/400:ℚ), (527/2000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(191/100 : ℝ)^p) : minorWeight p x y z≤(15830639/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(392/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(23/400:ℚ), (527/2000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(23/400:ℚ), (527/2000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(191/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell9Weight12First p hp y hy)
  have boundY : minorWeight p (527/2000 : ℝ) y (191/100 : ℝ)≤minorWeight p (527/2000 : ℝ) (527/2000 : ℝ) (191/100 : ℝ) := by
    rw [minorWeight_swap p (527/2000 : ℝ) y,minorWeight_swap p (527/2000 : ℝ) (527/2000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(527/2000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell9Weight12Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell9Weight12Data) (by decide +kernel) hp
    (RatInterval.point_contains (527/2000:ℚ)) (RatInterval.point_contains (527/2000:ℚ)) (RatInterval.point_contains (191/100:ℚ))
  have exactUpper : ((minor310Cell9Weight12Data.range (RatInterval.point (527/2000:ℚ)) (RatInterval.point (527/2000:ℚ)) (RatInterval.point (191/100:ℚ))).hi:ℝ)≤
      (((15830639/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell9Weight13First (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(23/400 : ℝ)^p) (527/2000 : ℝ) := by
  let v0 : ℝ := (23/400 : ℝ)
  have h0 : (⟨(23/400:ℚ), (23/400:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (23/400:ℚ)
  let v2 : ℝ := (527/2000 : ℝ)
  have h2 : (⟨(527/2000:ℚ), (527/2000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (527/2000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(142/125:ℚ), (57/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(517/125:ℚ), (207/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(19022195830777/2500000000000:ℚ), (12652296225221/1250000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (76088783323108,76285987629590)) (right:=powerIntervalFromScaled (209/100:ℚ) (100920351214742,101218369801768)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(1274550453/10000000000000:ℚ), (257838851/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (23/400:ℚ) (1274550453,1289194255)) (right:=powerIntervalFromScaled (23/400:ℚ) (1274550453,1289194255)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(76090057873561/10000000000000:ℚ), (101219658996023/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(17287661148873/2000000000000:ℚ), (115390411255467/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(37948197663/2500000000000:ℚ), (76302369933/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (527/2000:ℚ) (151792790652,152604739866)) (right:=powerIntervalFromScaled (527/2000:ℚ) (151792790652,152604739866)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(78476872767/1250000000000:ℚ), (315891811523/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(85806522121319/10000000000000:ℚ), (114762596273331/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (85806522121319/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell9Weight13Second (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((527/2000 : ℝ)^p+(23/400 : ℝ)^p) (191/100 : ℝ)≤0 := by
  let v0 : ℝ := (527/2000 : ℝ)
  have h0 : (⟨(527/2000:ℚ), (527/2000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (527/2000:ℚ)
  let v2 : ℝ := (23/400 : ℝ)
  have h2 : (⟨(23/400:ℚ), (23/400:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (23/400:ℚ)
  let v4 : ℝ := (191/100 : ℝ)
  have h4 : (⟨(191/100:ℚ), (191/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (191/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(142/125:ℚ), (57/50:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(517/125:ℚ), (207/50:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(37948197663/2500000000000:ℚ), (76302369933/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (527/2000:ℚ) (151792790652,152604739866)) (right:=powerIntervalFromScaled (527/2000:ℚ) (151792790652,152604739866)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(1274550453/10000000000000:ℚ), (257838851/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (23/400:ℚ) (1274550453,1289194255)) (right:=powerIntervalFromScaled (23/400:ℚ) (1274550453,1289194255)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(30613468221/2000000000000:ℚ), (153893934121/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(34776899899/2000000000000:ℚ), (87719542449/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(19022195830777/2500000000000:ℚ), (7628598762959/1000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (76088783323108,76285987629590)) (right:=powerIntervalFromScaled (191/100:ℚ) (76088783323108,76285987629590)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(157351603912187/5000000000000:ℚ), (315823988786503/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-9864065758969/312500000000:ℚ), (-78631942184869/2500000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-78631942184869/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell9Weight13Data : MinorBoxPowers := ⟨⟨(151792790652,152604739866),(151792790652,152604739866)⟩,⟨(76088783323108,76285987629590),(76088783323108,76285987629590)⟩,⟨(1274550453,1289194255),(1274550453,1289194255)⟩,⟨(4571597062100,4584169728784),(4571597062100,4584169728784)⟩,⟨(304141146629450,304392212782139),(305470369935443,305722855501605)⟩⟩

private theorem minor310Cell9Weight13 (p x y z : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(23/400:ℚ), (527/2000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(23/400:ℚ), (527/2000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(23/400 : ℝ)^p) : minorWeight p x y z≤(37681269/2500000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(392/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(23/400:ℚ), (527/2000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(23/400 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell9Weight13First p hp y hy)
  have boundY : minorWeight p (527/2000 : ℝ) y (23/400 : ℝ)≤minorWeight p (527/2000 : ℝ) (191/100 : ℝ) (23/400 : ℝ) := by
    rw [minorWeight_swap p (527/2000 : ℝ) y,minorWeight_swap p (527/2000 : ℝ) (191/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(191/100 : ℝ)) (by norm_num : 0≤(527/2000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell9Weight13Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell9Weight13Data) (by decide +kernel) hp
    (RatInterval.point_contains (527/2000:ℚ)) (RatInterval.point_contains (191/100:ℚ)) (RatInterval.point_contains (23/400:ℚ))
  have exactUpper : ((minor310Cell9Weight13Data.range (RatInterval.point (527/2000:ℚ)) (RatInterval.point (191/100:ℚ)) (RatInterval.point (23/400:ℚ))).hi:ℝ)≤
      (((37681269/2500000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell9Weight14Corner0 : MinorBoxPowers := ⟨⟨(10397257980983,10397774634403),(10397257980983,10397774634403)⟩,⟨(10397257980983,10397774634403),(10397257980983,10397774634403)⟩,⟨(23238195861004,23263202584827),(23238195861004,23263202584827)⟩,⟨(10286260353042,10287282654042),(10286260353042,10287282654042)⟩,⟨(120855197519909,120927992339114),(120975373643519,121048269918882)⟩⟩
private theorem minor310Cell9Weight14Corner0Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (351092513/5000000000 : ℝ)≤minorWeight p (81/80 : ℝ) (81/80 : ℝ) (2617/2000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight14Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (81/80:ℚ))
    (RatInterval.point_contains (81/80:ℚ)) (RatInterval.point_contains (2617/2000:ℚ))
  have h0 : (((351092513/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight14Corner0.range
    (RatInterval.point (81/80:ℚ)) (RatInterval.point (81/80:ℚ))
    (RatInterval.point (2617/2000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight14Corner1 : MinorBoxPowers := ⟨⟨(10397257980983,10397774634403),(10397257980983,10397774634403)⟩,⟨(23238195861004,23263202584827),(23238195861004,23263202584827)⟩,⟨(23238195861004,23263202584827),(23238195861004,23263202584827)⟩,⟨(13765237535737,13780735116648),(13765237535737,13780735116648)⟩,⟨(185822370114977,185953625496901),(186100001005124,186231519673361)⟩⟩
private theorem minor310Cell9Weight14Corner1Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (351092513/5000000000 : ℝ)≤minorWeight p (81/80 : ℝ) (2617/2000 : ℝ) (2617/2000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight14Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (81/80:ℚ))
    (RatInterval.point_contains (2617/2000:ℚ)) (RatInterval.point_contains (2617/2000:ℚ))
  have h0 : (((351092513/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight14Corner1.range
    (RatInterval.point (81/80:ℚ)) (RatInterval.point (2617/2000:ℚ))
    (RatInterval.point (2617/2000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight14Corner2 : MinorBoxPowers := ⟨⟨(23238195861004,23263202584827),(23238195861004,23263202584827)⟩,⟨(10397257980983,10397774634403),(10397257980983,10397774634403)⟩,⟨(23238195861004,23263202584827),(23238195861004,23263202584827)⟩,⟨(13765237535737,13780735116648),(13765237535737,13780735116648)⟩,⟨(185822370114977,185953625496901),(186100001005124,186231519673361)⟩⟩
private theorem minor310Cell9Weight14Corner2Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (351092513/5000000000 : ℝ)≤minorWeight p (2617/2000 : ℝ) (81/80 : ℝ) (2617/2000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight14Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (2617/2000:ℚ))
    (RatInterval.point_contains (81/80:ℚ)) (RatInterval.point_contains (2617/2000:ℚ))
  have h0 : (((351092513/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight14Corner2.range
    (RatInterval.point (2617/2000:ℚ)) (RatInterval.point (81/80:ℚ))
    (RatInterval.point (2617/2000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight14Corner3 : MinorBoxPowers := ⟨⟨(23238195861004,23263202584827),(23238195861004,23263202584827)⟩,⟨(23238195861004,23263202584827),(23238195861004,23263202584827)⟩,⟨(23238195861004,23263202584827),(23238195861004,23263202584827)⟩,⟨(18420860245796,18460527113114),(18420860245796,18460527113114)⟩,⟨(261655784835020,261862259086770),(262129310138367,262336272664823)⟩⟩
private theorem minor310Cell9Weight14Corner3Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (351092513/5000000000 : ℝ)≤minorWeight p (2617/2000 : ℝ) (2617/2000 : ℝ) (2617/2000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight14Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (2617/2000:ℚ))
    (RatInterval.point_contains (2617/2000:ℚ)) (RatInterval.point_contains (2617/2000:ℚ))
  have h0 : (((351092513/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight14Corner3.range
    (RatInterval.point (2617/2000:ℚ)) (RatInterval.point (2617/2000:ℚ))
    (RatInterval.point (2617/2000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell9Weight14 (p x y z : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(81/80:ℚ), (2617/2000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(81/80:ℚ), (2617/2000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(81/80:ℚ), (2617/2000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (351092513/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(392/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(81/80:ℚ), (2617/2000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell9Weight14Corner0Sound p hp) (minor310Cell9Weight14Corner1Sound p hp) (minor310Cell9Weight14Corner2Sound p hp) (minor310Cell9Weight14Corner3Sound p hp)


private def minor310Cell9Weight15Corner0 : MinorBoxPowers := ⟨⟨(4309230995220,4313854647320),(4309230995220,4313854647320)⟩,⟨(8234200928284,8236239158536),(8234200928284,8236239158536)⟩,⟨(12004917876447,12007716256381),(12004917876447,12007716256381)⟩,⟨(6864863614302,6873930467976),(6864863614302,6873930467976)⟩,⟨(45255904507854,45272417048074),(45285227782175,45301758111921)⟩⟩
private theorem minor310Cell9Weight15Corner0Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (273336507/2000000000 : ℝ)≤minorWeight p (4589/6000 : ℝ) (47/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight15Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (4589/6000:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((273336507/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight15Corner0.range
    (RatInterval.point (4589/6000:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight15Corner1 : MinorBoxPowers := ⟨⟨(4309230995220,4313854647320),(4309230995220,4313854647320)⟩,⟨(12004917876447,12007716256381),(12004917876447,12007716256381)⟩,⟨(12004917876447,12007716256381),(12004917876447,12007716256381)⟩,⟨(7872539470552,7879149774479),(7872539470552,7879149774479)⟩,⟨(57544000346847,57568337855819),(57578917773995,57603278494159)⟩⟩
private theorem minor310Cell9Weight15Corner1Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (273336507/2000000000 : ℝ)≤minorWeight p (4589/6000 : ℝ) (53/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight15Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (4589/6000:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((273336507/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight15Corner1.range
    (RatInterval.point (4589/6000:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight15Corner2 : MinorBoxPowers := ⟨⟨(7544312996416,7547021660833),(7544312996416,7547021660833)⟩,⟨(8234200928284,8236239158536),(8234200928284,8236239158536)⟩,⟨(12004917876447,12007716256381),(12004917876447,12007716256381)⟩,⟨(8412686168274,8417789766890),(8412686168274,8417789766890)⟩,⟨(55726070485193,55749206684960),(55751514585143,55774667500796)⟩⟩
private theorem minor310Cell9Weight15Corner2Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (273336507/2000000000 : ℝ)≤minorWeight p (1097/1200 : ℝ) (47/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight15Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (1097/1200:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((273336507/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight15Corner2.range
    (RatInterval.point (1097/1200:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight15Corner3 : MinorBoxPowers := ⟨⟨(7544312996416,7547021660833),(7544312996416,7547021660833)⟩,⟨(12004917876447,12007716256381),(12004917876447,12007716256381)⟩,⟨(12004917876447,12007716256381),(12004917876447,12007716256381)⟩,⟨(9647562957423,9648777602915),(9647562957423,9648777602915)⟩,⟨(69020012326500,69052237559432),(69050555816692,69082802695659)⟩⟩
private theorem minor310Cell9Weight15Corner3Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (273336507/2000000000 : ℝ)≤minorWeight p (1097/1200 : ℝ) (53/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight15Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (1097/1200:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((273336507/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight15Corner3.range
    (RatInterval.point (1097/1200:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell9Weight15 (p x y z : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(4589/6000:ℚ), (1097/1200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (273336507/2000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(392/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell9Weight15Corner0Sound p hp) (minor310Cell9Weight15Corner1Sound p hp) (minor310Cell9Weight15Corner2Sound p hp) (minor310Cell9Weight15Corner3Sound p hp)


private def minor310Cell9Weight16Corner0 : MinorBoxPowers := ⟨⟨(8234200928284,8236239158536),(8234200928284,8236239158536)⟩,⟨(8234200928284,8236239158536),(8234200928284,8236239158536)⟩,⟨(7544312996416,7547021660833),(7544312996416,7547021660833)⟩,⟨(8684233780774,8688533568663),(8684233780774,8688533568663)⟩,⟨(43608218891093,43623739301997),(43628935853105,43644468646151)⟩⟩
private theorem minor310Cell9Weight16Corner0Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (413109313/2500000000 : ℝ)≤minorWeight p (47/50 : ℝ) (47/50 : ℝ) (1097/1200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight16Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (47/50:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (1097/1200:ℚ))
  have h0 : (((413109313/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight16Corner0.range
    (RatInterval.point (47/50:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (1097/1200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight16Corner1 : MinorBoxPowers := ⟨⟨(8234200928284,8236239158536),(8234200928284,8236239158536)⟩,⟨(12004917876447,12007716256381),(12004917876447,12007716256381)⟩,⟨(7544312996416,7547021660833),(7544312996416,7547021660833)⟩,⟨(9958970352769,9959114021740),(9958970352769,9959114021740)⟩,⟨(55726070485193,55749206684960),(55751514585143,55774667500796)⟩⟩
private theorem minor310Cell9Weight16Corner1Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (413109313/2500000000 : ℝ)≤minorWeight p (47/50 : ℝ) (53/50 : ℝ) (1097/1200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight16Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (47/50:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (1097/1200:ℚ))
  have h0 : (((413109313/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight16Corner1.range
    (RatInterval.point (47/50:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (1097/1200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight16Corner2 : MinorBoxPowers := ⟨⟨(12004917876447,12007716256381),(12004917876447,12007716256381)⟩,⟨(8234200928284,8236239158536),(8234200928284,8236239158536)⟩,⟨(7544312996416,7547021660833),(7544312996416,7547021660833)⟩,⟨(9958970352769,9959114021740),(9958970352769,9959114021740)⟩,⟨(55726070485193,55749206684960),(55751514585143,55774667500796)⟩⟩
private theorem minor310Cell9Weight16Corner2Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (413109313/2500000000 : ℝ)≤minorWeight p (53/50 : ℝ) (47/50 : ℝ) (1097/1200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight16Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (53/50:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (1097/1200:ℚ))
  have h0 : (((413109313/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight16Corner2.range
    (RatInterval.point (53/50:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (1097/1200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight16Corner3 : MinorBoxPowers := ⟨⟨(12004917876447,12007716256381),(12004917876447,12007716256381)⟩,⟨(12004917876447,12007716256381),(12004917876447,12007716256381)⟩,⟨(7544312996416,7547021660833),(7544312996416,7547021660833)⟩,⟨(11415499671396,11420822261481),(11415499671396,11420822261481)⟩,⟨(69020012326500,69052237559432),(69050555816692,69082802695659)⟩⟩
private theorem minor310Cell9Weight16Corner3Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (413109313/2500000000 : ℝ)≤minorWeight p (53/50 : ℝ) (53/50 : ℝ) (1097/1200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight16Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (53/50:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (1097/1200:ℚ))
  have h0 : (((413109313/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight16Corner3.range
    (RatInterval.point (53/50:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (1097/1200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell9Weight16 (p x y z : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(4589/6000:ℚ), (1097/1200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (413109313/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(392/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(4589/6000:ℚ), (1097/1200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell9Weight16Corner0Sound p hp) (minor310Cell9Weight16Corner1Sound p hp) (minor310Cell9Weight16Corner2Sound p hp) (minor310Cell9Weight16Corner3Sound p hp)


private theorem minor310Cell9Weight17First (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(31/1200:ℚ), (1771/6000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(47/25 : ℝ)^p) (1771/6000 : ℝ) := by
  let v0 : ℝ := (47/25 : ℝ)
  have h0 : (⟨(47/25:ℚ), (47/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47/25:ℚ)
  let v2 : ℝ := (1771/6000 : ℝ)
  have h2 : (⟨(1771/6000:ℚ), (1771/6000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1771/6000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(142/125:ℚ), (57/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(517/125:ℚ), (207/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(103334799/10000000000000:ℚ), (21783671877/1000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (31/1200:ℚ) (103334799,104857112)) (right:=powerIntervalFromScaled (1771/6000:ℚ) (216776078667,217836718770)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(72403409090617/10000000000000:ℚ), (18146616256067/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (72403409090617,72586465024268)) (right:=powerIntervalFromScaled (47/25:ℚ) (72403409090617,72586465024268)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(9050439053177/1250000000000:ℚ), (36402150871519/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(10281298764409/1250000000000:ℚ), (10374612998383/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(216776078667/10000000000000:ℚ), (21783671877/1000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1771/6000:ℚ) (216776078667,217836718770)) (right:=powerIntervalFromScaled (1771/6000:ℚ) (216776078667,217836718770)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(448292930683/5000000000000:ℚ), (225461003927/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(20337136524891/2500000000000:ℚ), (41050159062849/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (20337136524891/2500000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell9Weight17Second (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((1771/6000 : ℝ)^p+(47/25 : ℝ)^p) (1771/6000 : ℝ) := by
  let v0 : ℝ := (1771/6000 : ℝ)
  have h0 : (⟨(1771/6000:ℚ), (1771/6000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1771/6000:ℚ)
  let v2 : ℝ := (47/25 : ℝ)
  have h2 : (⟨(47/25:ℚ), (47/25:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47/25:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(142/125:ℚ), (57/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(517/125:ℚ), (207/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(216776078667/10000000000000:ℚ), (21783671877/1000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1771/6000:ℚ) (216776078667,217836718770)) (right:=powerIntervalFromScaled (1771/6000:ℚ) (216776078667,217836718770)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(72403409090617/10000000000000:ℚ), (18146616256067/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (72403409090617,72586465024268)) (right:=powerIntervalFromScaled (47/25:ℚ) (72403409090617,72586465024268)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(18155046292321/2500000000000:ℚ), (36402150871519/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(41248265176153/5000000000000:ℚ), (10374612998383/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(448292930683/5000000000000:ℚ), (225461003927/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(40797343168299/5000000000000:ℚ), (41050159062849/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (40797343168299/5000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell9Weight17Data : MinorBoxPowers := ⟨⟨(216776078667,217836718770),(216776078667,217836718770)⟩,⟨(216776078667,217836718770),(216776078667,217836718770)⟩,⟨(72403409090617,72586465024268),(72403409090617,72586465024268)⟩,⟨(619089543288,625162515720),(619089543288,625162515720)⟩,⟨(281655996232048,281883269640036),(282860837502400,283089375104889)⟩⟩

private theorem minor310Cell9Weight17 (p x y z : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(31/1200:ℚ), (1771/6000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(31/1200:ℚ), (1771/6000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(47/25 : ℝ)^p) : minorWeight p x y z≤(554899/250000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(392/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(31/1200:ℚ), (1771/6000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(31/1200:ℚ), (1771/6000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(47/25 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell9Weight17First p hp y hy)
  have boundY : minorWeight p (1771/6000 : ℝ) y (47/25 : ℝ)≤minorWeight p (1771/6000 : ℝ) (1771/6000 : ℝ) (47/25 : ℝ) := by
    rw [minorWeight_swap p (1771/6000 : ℝ) y,minorWeight_swap p (1771/6000 : ℝ) (1771/6000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(1771/6000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell9Weight17Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell9Weight17Data) (by decide +kernel) hp
    (RatInterval.point_contains (1771/6000:ℚ)) (RatInterval.point_contains (1771/6000:ℚ)) (RatInterval.point_contains (47/25:ℚ))
  have exactUpper : ((minor310Cell9Weight17Data.range (RatInterval.point (1771/6000:ℚ)) (RatInterval.point (1771/6000:ℚ)) (RatInterval.point (47/25:ℚ))).hi:ℝ)≤
      (((554899/250000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell9Weight18First (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(31/1200 : ℝ)^p) (1771/6000 : ℝ) := by
  let v0 : ℝ := (31/1200 : ℝ)
  have h0 : (⟨(31/1200:ℚ), (31/1200:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (31/1200:ℚ)
  let v2 : ℝ := (1771/6000 : ℝ)
  have h2 : (⟨(1771/6000:ℚ), (1771/6000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1771/6000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(142/125:ℚ), (57/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(517/125:ℚ), (207/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(72403409090617/10000000000000:ℚ), (105850911783199/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (72403409090617,72586465024268)) (right:=powerIntervalFromScaled (53/25:ℚ) (105533237121593,105850911783199)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(103334799/10000000000000:ℚ), (13107139/1250000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (31/1200:ℚ) (103334799,104857112)) (right:=powerIntervalFromScaled (31/1200:ℚ) (103334799,104857112)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(9050439053177/1250000000000:ℚ), (105851016640311/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(10281298764409/1250000000000:ℚ), (24134031793991/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(216776078667/10000000000000:ℚ), (21783671877/1000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1771/6000:ℚ) (216776078667,217836718770)) (right:=powerIntervalFromScaled (1771/6000:ℚ) (216776078667,217836718770)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(448292930683/5000000000000:ℚ), (225461003927/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(20337136524891/2500000000000:ℚ), (119773573108589/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (20337136524891/2500000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell9Weight18Second (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((1771/6000 : ℝ)^p+(31/1200 : ℝ)^p) (47/25 : ℝ)≤0 := by
  let v0 : ℝ := (1771/6000 : ℝ)
  have h0 : (⟨(1771/6000:ℚ), (1771/6000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1771/6000:ℚ)
  let v2 : ℝ := (31/1200 : ℝ)
  have h2 : (⟨(31/1200:ℚ), (31/1200:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (31/1200:ℚ)
  let v4 : ℝ := (47/25 : ℝ)
  have h4 : (⟨(47/25:ℚ), (47/25:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47/25:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(142/125:ℚ), (57/50:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(517/125:ℚ), (207/50:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(216776078667/10000000000000:ℚ), (21783671877/1000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1771/6000:ℚ) (216776078667,217836718770)) (right:=powerIntervalFromScaled (1771/6000:ℚ) (216776078667,217836718770)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(103334799/10000000000000:ℚ), (13107139/1250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (31/1200:ℚ) (103334799,104857112)) (right:=powerIntervalFromScaled (31/1200:ℚ) (103334799,104857112)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(108439706733/5000000000000:ℚ), (108970787941/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(246375013697/10000000000000:ℚ), (124226698253/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(72403409090617/10000000000000:ℚ), (18146616256067/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (72403409090617,72586465024268)) (right:=powerIntervalFromScaled (47/25:ℚ) (72403409090617,72586465024268)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(299460499998791/10000000000000:ℚ), (30050796520047/1000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-300261590186773/10000000000000:ℚ), (-59842409320457/2000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-59842409320457/2000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell9Weight18Data : MinorBoxPowers := ⟨⟨(216776078667,217836718770),(216776078667,217836718770)⟩,⟨(72403409090617,72586465024268),(72403409090617,72586465024268)⟩,⟨(103334799,104857112),(103334799,104857112)⟩,⟨(5109950374428,5122002449668),(5109950374428,5122002449668)⟩,⟨(280248878383314,280474676934188),(281444397326379,281671448840164)⟩⟩

private theorem minor310Cell9Weight18 (p x y z : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(31/1200:ℚ), (1771/6000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(31/1200:ℚ), (1771/6000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(31/1200 : ℝ)^p) : minorWeight p x y z≤(182766207/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(392/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(31/1200:ℚ), (1771/6000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(31/1200 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell9Weight18First p hp y hy)
  have boundY : minorWeight p (1771/6000 : ℝ) y (31/1200 : ℝ)≤minorWeight p (1771/6000 : ℝ) (47/25 : ℝ) (31/1200 : ℝ) := by
    rw [minorWeight_swap p (1771/6000 : ℝ) y,minorWeight_swap p (1771/6000 : ℝ) (47/25 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(47/25 : ℝ)) (by norm_num : 0≤(1771/6000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell9Weight18Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell9Weight18Data) (by decide +kernel) hp
    (RatInterval.point_contains (1771/6000:ℚ)) (RatInterval.point_contains (47/25:ℚ)) (RatInterval.point_contains (31/1200:ℚ))
  have exactUpper : ((minor310Cell9Weight18Data.range (RatInterval.point (1771/6000:ℚ)) (RatInterval.point (47/25:ℚ)) (RatInterval.point (31/1200:ℚ))).hi:ℝ)≤
      (((182766207/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell9Weight19Corner0 : MinorBoxPowers := ⟨⟨(8965879058536,8967125904235),(8965879058536,8967125904235)⟩,⟨(8965879058536,8967125904235),(8965879058536,8967125904235)⟩,⟨(25937561314343,25969112724970),(25937561314343,25969112724970)⟩,⟨(9237979475317,9240549025004),(9237979475317,9240549025004)⟩,⟨(120102237902229,120174397710087),(120258970361318,120331262256243)⟩⟩
private theorem minor310Cell9Weight19Corner0Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (78991957/1250000000 : ℝ)≤minorWeight p (1159/1200 : ℝ) (1159/1200 : ℝ) (8131/6000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight19Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (1159/1200:ℚ))
    (RatInterval.point_contains (1159/1200:ℚ)) (RatInterval.point_contains (8131/6000:ℚ))
  have h0 : (((78991957/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight19Corner0.range
    (RatInterval.point (1159/1200:ℚ)) (RatInterval.point (1159/1200:ℚ))
    (RatInterval.point (8131/6000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight19Corner1 : MinorBoxPowers := ⟨⟨(8965879058536,8967125904235),(8965879058536,8967125904235)⟩,⟨(25937561314343,25969112724970),(25937561314343,25969112724970)⟩,⟨(25937561314343,25969112724970),(25937561314343,25969112724970)⟩,⟨(13576649526399,13591274586651),(13576649526399,13591274586651)⟩,⟨(208127802087043,208280517960647),(208498001547106,208651078655657)⟩⟩
private theorem minor310Cell9Weight19Corner1Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (78991957/1250000000 : ℝ)≤minorWeight p (1159/1200 : ℝ) (8131/6000 : ℝ) (8131/6000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight19Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (1159/1200:ℚ))
    (RatInterval.point_contains (8131/6000:ℚ)) (RatInterval.point_contains (8131/6000:ℚ))
  have h0 : (((78991957/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight19Corner1.range
    (RatInterval.point (1159/1200:ℚ)) (RatInterval.point (8131/6000:ℚ))
    (RatInterval.point (8131/6000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight19Corner2 : MinorBoxPowers := ⟨⟨(25937561314343,25969112724970),(25937561314343,25969112724970)⟩,⟨(8965879058536,8967125904235),(8965879058536,8967125904235)⟩,⟨(25937561314343,25969112724970),(25937561314343,25969112724970)⟩,⟨(13576649526399,13591274586651),(13576649526399,13591274586651)⟩,⟨(208127802087043,208280517960647),(208498001547106,208651078655657)⟩⟩
private theorem minor310Cell9Weight19Corner2Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (78991957/1250000000 : ℝ)≤minorWeight p (8131/6000 : ℝ) (1159/1200 : ℝ) (8131/6000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight19Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (8131/6000:ℚ))
    (RatInterval.point_contains (1159/1200:ℚ)) (RatInterval.point_contains (8131/6000:ℚ))
  have h0 : (((78991957/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight19Corner2.range
    (RatInterval.point (8131/6000:ℚ)) (RatInterval.point (1159/1200:ℚ))
    (RatInterval.point (8131/6000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight19Corner3 : MinorBoxPowers := ⟨⟨(25937561314343,25969112724970),(25937561314343,25969112724970)⟩,⟨(25937561314343,25969112724970),(25937561314343,25969112724970)⟩,⟨(25937561314343,25969112724970),(25937561314343,25969112724970)⟩,⟨(19947452458069,19996011615228),(19947452458069,19996011615228)⟩,⟨(314749336230051,315011768996745),(315393258826899,315656384366988)⟩⟩
private theorem minor310Cell9Weight19Corner3Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (78991957/1250000000 : ℝ)≤minorWeight p (8131/6000 : ℝ) (8131/6000 : ℝ) (8131/6000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight19Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (8131/6000:ℚ))
    (RatInterval.point_contains (8131/6000:ℚ)) (RatInterval.point_contains (8131/6000:ℚ))
  have h0 : (((78991957/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight19Corner3.range
    (RatInterval.point (8131/6000:ℚ)) (RatInterval.point (8131/6000:ℚ))
    (RatInterval.point (8131/6000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell9Weight19 (p x y z : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(1159/1200:ℚ), (8131/6000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(1159/1200:ℚ), (8131/6000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(1159/1200:ℚ), (8131/6000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (78991957/1250000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(392/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(1159/1200:ℚ), (8131/6000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell9Weight19Corner0Sound p hp) (minor310Cell9Weight19Corner1Sound p hp) (minor310Cell9Weight19Corner2Sound p hp) (minor310Cell9Weight19Corner3Sound p hp)


private def minor310Cell9Weight20Corner0 : MinorBoxPowers := ⟨⟨(4021192230405,4025861605447),(4021192230405,4025861605447)⟩,⟨(7828616896109,7831058600974),(7828616896109,7831058600974)⟩,⟨(12545759094436,12549388889823),(12545759094436,12549388889823)⟩,⟨(6572940486281,6582625376662),(6572940486281,6582625376662)⟩,⟨(44783405185248,44799631710160),(44816557229062,44832803782541)⟩⟩
private theorem minor310Cell9Weight20Corner0Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (1292695809/10000000000 : ℝ)≤minorWeight p (4489/6000 : ℝ) (37/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight20Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (4489/6000:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((1292695809/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight20Corner0.range
    (RatInterval.point (4489/6000:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight20Corner1 : MinorBoxPowers := ⟨⟨(4021192230405,4025861605447),(4021192230405,4025861605447)⟩,⟨(12545759094436,12549388889823),(12545759094436,12549388889823)⟩,⟨(12545759094436,12549388889823),(12545759094436,12549388889823)⟩,⟨(7801242426396,7808042106529),(7801242426396,7808042106529)⟩,⟨(60280902417248,60307074561685),(60322432217588,60348632435762)⟩⟩
private theorem minor310Cell9Weight20Corner1Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (1292695809/10000000000 : ℝ)≤minorWeight p (4489/6000 : ℝ) (43/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight20Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (4489/6000:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((1292695809/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight20Corner1.range
    (RatInterval.point (4489/6000:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight20Corner2 : MinorBoxPowers := ⟨⟨(7984686164264,7986975703153),(7984686164264,7986975703153)⟩,⟨(7828616896109,7831058600974),(7828616896109,7831058600974)⟩,⟨(12545759094436,12549388889823),(12545759094436,12549388889823)⟩,⟨(8431708275331,8436756553895),(8431708275331,8436756553895)⟩,⟨(57680691177526,57705119580270),(57709282997329,57733730422366)⟩⟩
private theorem minor310Cell9Weight20Corner2Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (1292695809/10000000000 : ℝ)≤minorWeight p (1117/1200 : ℝ) (37/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight20Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (1117/1200:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((1292695809/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight20Corner2.range
    (RatInterval.point (1117/1200:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight20Corner3 : MinorBoxPowers := ⟨⟨(7984686164264,7986975703153),(7984686164264,7986975703153)⟩,⟨(12545759094436,12549388889823),(12545759094436,12549388889823)⟩,⟨(12545759094436,12549388889823),(12545759094436,12549388889823)⟩,⟨(10007336988807,10007362832786),(10007336988807,10007362832786)⟩,⟨(74708402419192,74744713869678),(74744665075817,74781002920106)⟩⟩
private theorem minor310Cell9Weight20Corner3Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (1292695809/10000000000 : ℝ)≤minorWeight p (1117/1200 : ℝ) (43/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight20Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (1117/1200:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((1292695809/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight20Corner3.range
    (RatInterval.point (1117/1200:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell9Weight20 (p x y z : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(4489/6000:ℚ), (1117/1200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1292695809/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(392/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell9Weight20Corner0Sound p hp) (minor310Cell9Weight20Corner1Sound p hp) (minor310Cell9Weight20Corner2Sound p hp) (minor310Cell9Weight20Corner3Sound p hp)


private def minor310Cell9Weight21Corner0 : MinorBoxPowers := ⟨⟨(7828616896109,7831058600974),(7828616896109,7831058600974)⟩,⟨(7828616896109,7831058600974),(7828616896109,7831058600974)⟩,⟨(7984686164264,7986975703153),(7984686164264,7986975703153)⟩,⟨(8371497476231,8376720343578),(8371497476231,8376720343578)⟩,⟨(42482146025821,42496997014496),(42503816361689,42518680165341)⟩⟩
private theorem minor310Cell9Weight21Corner0Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (788022739/5000000000 : ℝ)≤minorWeight p (37/40 : ℝ) (37/40 : ℝ) (1117/1200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight21Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (37/40:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (1117/1200:ℚ))
  have h0 : (((788022739/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight21Corner0.range
    (RatInterval.point (37/40:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (1117/1200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight21Corner1 : MinorBoxPowers := ⟨⟨(7828616896109,7831058600974),(7828616896109,7831058600974)⟩,⟨(12545759094436,12549388889823),(12545759094436,12549388889823)⟩,⟨(7984686164264,7986975703153),(7984686164264,7986975703153)⟩,⟨(9935900290038,9936124481451),(9935900290038,9936124481451)⟩,⟨(57680691177526,57705119580270),(57709282997329,57733730422366)⟩⟩
private theorem minor310Cell9Weight21Corner1Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (788022739/5000000000 : ℝ)≤minorWeight p (37/40 : ℝ) (43/40 : ℝ) (1117/1200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight21Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (37/40:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (1117/1200:ℚ))
  have h0 : (((788022739/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight21Corner1.range
    (RatInterval.point (37/40:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (1117/1200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight21Corner2 : MinorBoxPowers := ⟨⟨(12545759094436,12549388889823),(12545759094436,12549388889823)⟩,⟨(7828616896109,7831058600974),(7828616896109,7831058600974)⟩,⟨(7984686164264,7986975703153),(7984686164264,7986975703153)⟩,⟨(9935900290038,9936124481451),(9935900290038,9936124481451)⟩,⟨(57680691177526,57705119580270),(57709282997329,57733730422366)⟩⟩
private theorem minor310Cell9Weight21Corner2Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (788022739/5000000000 : ℝ)≤minorWeight p (43/40 : ℝ) (37/40 : ℝ) (1117/1200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight21Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (43/40:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (1117/1200:ℚ))
  have h0 : (((788022739/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight21Corner2.range
    (RatInterval.point (43/40:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (1117/1200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight21Corner3 : MinorBoxPowers := ⟨⟨(12545759094436,12549388889823),(12545759094436,12549388889823)⟩,⟨(12545759094436,12549388889823),(12545759094436,12549388889823)⟩,⟨(7984686164264,7986975703153),(7984686164264,7986975703153)⟩,⟨(11785826154094,11792646997016),(11785826154094,11792646997016)⟩,⟨(74708402419192,74744713869678),(74744665075817,74781002920106)⟩⟩
private theorem minor310Cell9Weight21Corner3Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (788022739/5000000000 : ℝ)≤minorWeight p (43/40 : ℝ) (43/40 : ℝ) (1117/1200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight21Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (43/40:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (1117/1200:ℚ))
  have h0 : (((788022739/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight21Corner3.range
    (RatInterval.point (43/40:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (1117/1200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell9Weight21 (p x y z : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(4489/6000:ℚ), (1117/1200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (788022739/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(392/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(4489/6000:ℚ), (1117/1200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell9Weight21Corner0Sound p hp) (minor310Cell9Weight21Corner1Sound p hp) (minor310Cell9Weight21Corner2Sound p hp) (minor310Cell9Weight21Corner3Sound p hp)


private theorem minor310Cell9Weight22First (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (1961/6000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(37/20 : ℝ)^p) (1961/6000 : ℝ) := by
  let v0 : ℝ := (37/20 : ℝ)
  have h0 : (⟨(37/20:ℚ), (37/20:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37/20:ℚ)
  let v2 : ℝ := (1961/6000 : ℝ)
  have h2 : (⟨(1961/6000:ℚ), (1961/6000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1961/6000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(142/125:ℚ), (57/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(517/125:ℚ), (207/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (59973225689/2000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (1961/6000:ℚ) (298527757019,299866128445)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(68841534174159/10000000000000:ℚ), (34505572032251/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (68841534174159,69011144064502)) (right:=powerIntervalFromScaled (37/20:ℚ) (68841534174159,69011144064502)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(68841534174159/10000000000000:ℚ), (69311010192947/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(19550995705461/2500000000000:ℚ), (1975363790499/250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(298527757019/10000000000000:ℚ), (59973225689/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1961/6000:ℚ) (298527757019,299866128445)) (right:=powerIntervalFromScaled (1961/6000:ℚ) (298527757019,299866128445)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(123471080303/1000000000000:ℚ), (1241445771763/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(76962537050081/10000000000000:ℚ), (7777984081693/1000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (76962537050081/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell9Weight22Second (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((1961/6000 : ℝ)^p+(37/20 : ℝ)^p) (1961/6000 : ℝ) := by
  let v0 : ℝ := (1961/6000 : ℝ)
  have h0 : (⟨(1961/6000:ℚ), (1961/6000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1961/6000:ℚ)
  let v2 : ℝ := (37/20 : ℝ)
  have h2 : (⟨(37/20:ℚ), (37/20:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37/20:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(142/125:ℚ), (57/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(517/125:ℚ), (207/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(298527757019/10000000000000:ℚ), (59973225689/2000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1961/6000:ℚ) (298527757019,299866128445)) (right:=powerIntervalFromScaled (1961/6000:ℚ) (298527757019,299866128445)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(68841534174159/10000000000000:ℚ), (34505572032251/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (68841534174159,69011144064502)) (right:=powerIntervalFromScaled (37/20:ℚ) (68841534174159,69011144064502)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(34570030965589/5000000000000:ℚ), (69311010192947/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(39271555176909/5000000000000:ℚ), (1975363790499/250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(123471080303/1000000000000:ℚ), (1241445771763/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(15460332916411/2000000000000:ℚ), (7777984081693/1000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (15460332916411/2000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell9Weight22Data : MinorBoxPowers := ⟨⟨(298527757019,299866128445),(298527757019,299866128445)⟩,⟨(298527757019,299866128445),(298527757019,299866128445)⟩,⟨(68841534174159,69011144064502),(68841534174159,69011144064502)⟩,⟨(781023430307,788042158580),(781023430307,788042158580)⟩,⟨(259916680625165,260121363384427),(261001733520686,261207533689640)⟩⟩

private theorem minor310Cell9Weight22 (p x y z : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (1961/6000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (1961/6000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(37/20 : ℝ)^p) : minorWeight p x y z≤(3031903/1000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(392/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (1961/6000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (1961/6000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(37/20 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell9Weight22First p hp y hy)
  have boundY : minorWeight p (1961/6000 : ℝ) y (37/20 : ℝ)≤minorWeight p (1961/6000 : ℝ) (1961/6000 : ℝ) (37/20 : ℝ) := by
    rw [minorWeight_swap p (1961/6000 : ℝ) y,minorWeight_swap p (1961/6000 : ℝ) (1961/6000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(1961/6000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell9Weight22Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell9Weight22Data) (by decide +kernel) hp
    (RatInterval.point_contains (1961/6000:ℚ)) (RatInterval.point_contains (1961/6000:ℚ)) (RatInterval.point_contains (37/20:ℚ))
  have exactUpper : ((minor310Cell9Weight22Data.range (RatInterval.point (1961/6000:ℚ)) (RatInterval.point (1961/6000:ℚ)) (RatInterval.point (37/20:ℚ))).hi:ℝ)≤
      (((3031903/1000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell9Weight23First (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (1961/6000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (1961/6000 : ℝ)
  have h2 : (⟨(1961/6000:ℚ), (1961/6000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1961/6000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(142/125:ℚ), (57/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(517/125:ℚ), (207/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(68841534174159/10000000000000:ℚ), (110625886550557/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (68841534174159,69011144064502)) (right:=powerIntervalFromScaled (43/20:ℚ) (110287682349008,110625886550557)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(68841534174159/10000000000000:ℚ), (110625886550559/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(19550995705461/2500000000000:ℚ), (63056755333819/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(298527757019/10000000000000:ℚ), (59973225689/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1961/6000:ℚ) (298527757019,299866128445)) (right:=powerIntervalFromScaled (1961/6000:ℚ) (298527757019,299866128445)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(123471080303/1000000000000:ℚ), (1241445771763/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(76962537050081/10000000000000:ℚ), (3902462495769/312500000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (76962537050081/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell9Weight23Second (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((1961/6000 : ℝ)^p+(0 : ℝ)^p) (37/20 : ℝ)≤0 := by
  let v0 : ℝ := (1961/6000 : ℝ)
  have h0 : (⟨(1961/6000:ℚ), (1961/6000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1961/6000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (37/20 : ℝ)
  have h4 : (⟨(37/20:ℚ), (37/20:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37/20:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(142/125:ℚ), (57/50:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(517/125:ℚ), (207/50:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(298527757019/10000000000000:ℚ), (59973225689/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1961/6000:ℚ) (298527757019,299866128445)) (right:=powerIntervalFromScaled (1961/6000:ℚ) (298527757019,299866128445)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(298527757019/10000000000000:ℚ), (299866128447/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(339127531973/10000000000000:ℚ), (34184738643/1000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(68841534174159/10000000000000:ℚ), (34505572032251/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (68841534174159,69011144064502)) (right:=powerIntervalFromScaled (37/20:ℚ) (68841534174159,69011144064502)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(284728585344321/10000000000000:ℚ), (285706136427039/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-142683504447533/5000000000000:ℚ), (-284386737957891/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-284386737957891/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell9Weight23Data : MinorBoxPowers := ⟨⟨(298527757019,299866128445),(298527757019,299866128445)⟩,⟨(68841534174159,69011144064502),(68841534174159,69011144064502)⟩,⟨(0,2),(0,2)⟩,⟨(5635180114209,5646532204405),(5635180114209,5646532204405)⟩,⟨(258040905787263,258243659422051),(259114371732928,259318228962395)⟩⟩

private theorem minor310Cell9Weight23 (p x y z : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (1961/6000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (1961/6000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(27352893/1250000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(392/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (1961/6000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell9Weight23First p hp y hy)
  have boundY : minorWeight p (1961/6000 : ℝ) y (0 : ℝ)≤minorWeight p (1961/6000 : ℝ) (37/20 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (1961/6000 : ℝ) y,minorWeight_swap p (1961/6000 : ℝ) (37/20 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(37/20 : ℝ)) (by norm_num : 0≤(1961/6000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell9Weight23Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell9Weight23Data) (by decide +kernel) hp
    (RatInterval.point_contains (1961/6000:ℚ)) (RatInterval.point_contains (37/20:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell9Weight23Data.range (RatInterval.point (1961/6000:ℚ)) (RatInterval.point (37/20:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((27352893/1250000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private def minor310Cell9Weight24Corner0 : MinorBoxPowers := ⟨⟨(7674639710491,7677227661230),(7674639710491,7677227661230)⟩,⟨(7674639710491,7677227661230),(7674639710491,7677227661230)⟩,⟨(28842961868507,28881958614197),(28842961868507,28881958614197)⟩,⟨(8251614443495,8257180404372),(8251614443495,8257180404372)⟩,⟨(121592194105715,121665611572504),(121796584385649,121870174722086)⟩⟩
private theorem minor310Cell9Weight24Corner0Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (17702571/312500000 : ℝ)≤minorWeight p (1103/1200 : ℝ) (1103/1200 : ℝ) (8411/6000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight24Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (1103/1200:ℚ))
    (RatInterval.point_contains (1103/1200:ℚ)) (RatInterval.point_contains (8411/6000:ℚ))
  have h0 : (((17702571/312500000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight24Corner0.range
    (RatInterval.point (1103/1200:ℚ)) (RatInterval.point (1103/1200:ℚ))
    (RatInterval.point (8411/6000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight24Corner1 : MinorBoxPowers := ⟨⟨(7674639710491,7677227661230),(7674639710491,7677227661230)⟩,⟨(28842961868507,28881958614197),(28842961868507,28881958614197)⟩,⟨(28842961868507,28881958614197),(28842961868507,28881958614197)⟩,⟨(13337148207523,13350678565567),(13337148207523,13350678565567)⟩,⟨(234771661355343,234950766107772),(235258456854040,235438050814696)⟩⟩
private theorem minor310Cell9Weight24Corner1Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (17702571/312500000 : ℝ)≤minorWeight p (1103/1200 : ℝ) (8411/6000 : ℝ) (8411/6000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight24Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (1103/1200:ℚ))
    (RatInterval.point_contains (8411/6000:ℚ)) (RatInterval.point_contains (8411/6000:ℚ))
  have h0 : (((17702571/312500000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight24Corner1.range
    (RatInterval.point (1103/1200:ℚ)) (RatInterval.point (8411/6000:ℚ))
    (RatInterval.point (8411/6000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight24Corner2 : MinorBoxPowers := ⟨⟨(28842961868507,28881958614197),(28842961868507,28881958614197)⟩,⟨(7674639710491,7677227661230),(7674639710491,7677227661230)⟩,⟨(28842961868507,28881958614197),(28842961868507,28881958614197)⟩,⟨(13337148207523,13350678565567),(13337148207523,13350678565567)⟩,⟨(234771661355343,234950766107772),(235258456854040,235438050814696)⟩⟩
private theorem minor310Cell9Weight24Corner2Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (17702571/312500000 : ℝ)≤minorWeight p (8411/6000 : ℝ) (1103/1200 : ℝ) (8411/6000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight24Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (8411/6000:ℚ))
    (RatInterval.point_contains (1103/1200:ℚ)) (RatInterval.point_contains (8411/6000:ℚ))
  have h0 : (((17702571/312500000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight24Corner2.range
    (RatInterval.point (8411/6000:ℚ)) (RatInterval.point (1103/1200:ℚ))
    (RatInterval.point (8411/6000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight24Corner3 : MinorBoxPowers := ⟨⟨(28842961868507,28881958614197),(28842961868507,28881958614197)⟩,⟨(28842961868507,28881958614197),(28842961868507,28881958614197)⟩,⟨(28842961868507,28881958614197),(28842961868507,28881958614197)⟩,⟨(21542404743310,21600696370582),(21542404743310,21600696370582)⟩,⟨(376255261034251,376585217904196),(377110860167651,377441774511657)⟩⟩
private theorem minor310Cell9Weight24Corner3Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (17702571/312500000 : ℝ)≤minorWeight p (8411/6000 : ℝ) (8411/6000 : ℝ) (8411/6000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight24Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (8411/6000:ℚ))
    (RatInterval.point_contains (8411/6000:ℚ)) (RatInterval.point_contains (8411/6000:ℚ))
  have h0 : (((17702571/312500000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight24Corner3.range
    (RatInterval.point (8411/6000:ℚ)) (RatInterval.point (8411/6000:ℚ))
    (RatInterval.point (8411/6000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell9Weight24 (p x y z : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(1103/1200:ℚ), (8411/6000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(1103/1200:ℚ), (8411/6000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(1103/1200:ℚ), (8411/6000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (17702571/312500000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(392/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(1103/1200:ℚ), (8411/6000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell9Weight24Corner0Sound p hp) (minor310Cell9Weight24Corner1Sound p hp) (minor310Cell9Weight24Corner2Sound p hp) (minor310Cell9Weight24Corner3Sound p hp)


private def minor310Cell9Weight25Corner0 : MinorBoxPowers := ⟨⟨(3746562636056,3751251139244),(3746562636056,3751251139244)⟩,⟨(7436866267083,7439672299973),(7436866267083,7439672299973)⟩,⟨(13102962483327,13107479994386),(13102962483327,13107479994386)⟩,⟨(6287985390193,6298229780141),(6287985390193,6298229780141)⟩,⟨(44446991782820,44463015402392),(44483954926614,44500000810222)⟩⟩
private theorem minor310Cell9Weight25Corner0Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (1220114117/10000000000 : ℝ)≤minorWeight p (1463/2000 : ℝ) (91/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight25Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (1463/2000:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((1220114117/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight25Corner0.range
    (RatInterval.point (1463/2000:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight25Corner1 : MinorBoxPowers := ⟨⟨(3746562636056,3751251139244),(3746562636056,3751251139244)⟩,⟨(13102962483327,13107479994386),(13102962483327,13107479994386)⟩,⟨(13102962483327,13107479994386),(13102962483327,13107479994386)⟩,⟨(7724502967936,7731503931544),(7724502967936,7731503931544)⟩,⟨(63232745483203,63260929995769),(63281458153175,63309676158606)⟩⟩
private theorem minor310Cell9Weight25Corner1Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (1220114117/10000000000 : ℝ)≤minorWeight p (1463/2000 : ℝ) (109/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight25Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (1463/2000:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((1220114117/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight25Corner1.range
    (RatInterval.point (1463/2000:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight25Corner2 : MinorBoxPowers := ⟨⟨(8442260453844,8444081758717),(8442260453844,8444081758717)⟩,⟨(7436866267083,7439672299973),(7436866267083,7439672299973)⟩,⟨(13102962483327,13107479994386),(13102962483327,13107479994386)⟩,⟨(8445152503110,8450161592625),(8445152503110,8450161592625)⟩,⟨(59826912988806,59852778693042),(59858651711731,59884538812410)⟩⟩
private theorem minor310Cell9Weight25Corner2Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (1220114117/10000000000 : ℝ)≤minorWeight p (379/400 : ℝ) (91/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight25Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (379/400:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((1220114117/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight25Corner2.range
    (RatInterval.point (379/400:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight25Corner3 : MinorBoxPowers := ⟨⟨(8442260453844,8444081758717),(8442260453844,8444081758717)⟩,⟨(13102962483327,13107479994386),(13102962483327,13107479994386)⟩,⟨(13102962483327,13107479994386),(13102962483327,13107479994386)⟩,⟨(10373146083293,10374484278655),(10373146083293,10374484278655)⟩,⟨(80773517384393,80814300961286),(80816069102710,80856884454277)⟩⟩
private theorem minor310Cell9Weight25Corner3Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (1220114117/10000000000 : ℝ)≤minorWeight p (379/400 : ℝ) (109/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight25Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (379/400:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((1220114117/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight25Corner3.range
    (RatInterval.point (379/400:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell9Weight25 (p x y z : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(1463/2000:ℚ), (379/400:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1220114117/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(392/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell9Weight25Corner0Sound p hp) (minor310Cell9Weight25Corner1Sound p hp) (minor310Cell9Weight25Corner2Sound p hp) (minor310Cell9Weight25Corner3Sound p hp)


private def minor310Cell9Weight26Corner0 : MinorBoxPowers := ⟨⟨(7436866267083,7439672299973),(7436866267083,7439672299973)⟩,⟨(7436866267083,7439672299973),(7436866267083,7439672299973)⟩,⟨(8442260453844,8444081758717),(8442260453844,8444081758717)⟩,⟨(8065185757012,8071273118329),(8065185757012,8071273118329)⟩,⟨(41502212687460,41516486996698),(41524458569040,41538745908160)⟩⟩
private theorem minor310Cell9Weight26Corner0Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (60169443/400000000 : ℝ)≤minorWeight p (91/100 : ℝ) (91/100 : ℝ) (379/400 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight26Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (91/100:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (379/400:ℚ))
  have h0 : (((60169443/400000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight26Corner0.range
    (RatInterval.point (91/100:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (379/400:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight26Corner1 : MinorBoxPowers := ⟨⟨(7436866267083,7439672299973),(7436866267083,7439672299973)⟩,⟨(13102962483327,13107479994386),(13102962483327,13107479994386)⟩,⟨(8442260453844,8444081758717),(8442260453844,8444081758717)⟩,⟨(9907712478811,9908034801095),(9907712478811,9908034801095)⟩,⟨(59826912988806,59852778693042),(59858651711731,59884538812410)⟩⟩
private theorem minor310Cell9Weight26Corner1Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (60169443/400000000 : ℝ)≤minorWeight p (91/100 : ℝ) (109/100 : ℝ) (379/400 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight26Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (91/100:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (379/400:ℚ))
  have h0 : (((60169443/400000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight26Corner1.range
    (RatInterval.point (91/100:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (379/400:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight26Corner2 : MinorBoxPowers := ⟨⟨(13102962483327,13107479994386),(13102962483327,13107479994386)⟩,⟨(7436866267083,7439672299973),(7436866267083,7439672299973)⟩,⟨(8442260453844,8444081758717),(8442260453844,8444081758717)⟩,⟨(9907712478811,9908034801095),(9907712478811,9908034801095)⟩,⟨(59826912988806,59852778693042),(59858651711731,59884538812410)⟩⟩
private theorem minor310Cell9Weight26Corner2Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (60169443/400000000 : ℝ)≤minorWeight p (109/100 : ℝ) (91/100 : ℝ) (379/400 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight26Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (109/100:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (379/400:ℚ))
  have h0 : (((60169443/400000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight26Corner2.range
    (RatInterval.point (109/100:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (379/400:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight26Corner3 : MinorBoxPowers := ⟨⟨(13102962483327,13107479994386),(13102962483327,13107479994386)⟩,⟨(13102962483327,13107479994386),(13102962483327,13107479994386)⟩,⟨(8442260453844,8444081758717),(8442260453844,8444081758717)⟩,⟨(12162784257262,12171172434246),(12162784257262,12171172434246)⟩,⟨(80773517384393,80814300961286),(80816069102710,80856884454277)⟩⟩
private theorem minor310Cell9Weight26Corner3Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (60169443/400000000 : ℝ)≤minorWeight p (109/100 : ℝ) (109/100 : ℝ) (379/400 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight26Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (109/100:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (379/400:ℚ))
  have h0 : (((60169443/400000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight26Corner3.range
    (RatInterval.point (109/100:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (379/400:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell9Weight26 (p x y z : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(1463/2000:ℚ), (379/400:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (60169443/400000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(392/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(1463/2000:ℚ), (379/400:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell9Weight26Corner0Sound p hp) (minor310Cell9Weight26Corner1Sound p hp) (minor310Cell9Weight26Corner2Sound p hp) (minor310Cell9Weight26Corner3Sound p hp)


private theorem minor310Cell9Weight27First (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (717/2000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(91/50 : ℝ)^p) (717/2000 : ℝ) := by
  let v0 : ℝ := (91/50 : ℝ)
  have h0 : (⟨(91/50:ℚ), (91/50:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (91/50:ℚ)
  let v2 : ℝ := (717/2000 : ℝ)
  have h2 : (⟨(717/2000:ℚ), (717/2000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (717/2000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(142/125:ℚ), (57/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(517/125:ℚ), (207/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (50094266143/1250000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (717/2000:ℚ) (399113081291,400754129144)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(65400922273709/10000000000000:ℚ), (65557767886323/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (65400922273709,65557767886323)) (right:=powerIntervalFromScaled (91/50:ℚ) (65400922273709,65557767886323)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(65400922273709/10000000000000:ℚ), (65958522015467/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(74295447702933/10000000000000:ℚ), (75192715097633/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(399113081291/10000000000000:ℚ), (50094266143/1250000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (717/2000:ℚ) (399113081291,400754129144)) (right:=powerIntervalFromScaled (717/2000:ℚ) (399113081291,400754129144)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1650731704219/10000000000000:ℚ), (1659122094657/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(18159081402069/2500000000000:ℚ), (36770991696707/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (18159081402069/2500000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell9Weight27Second (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((717/2000 : ℝ)^p+(91/50 : ℝ)^p) (717/2000 : ℝ) := by
  let v0 : ℝ := (717/2000 : ℝ)
  have h0 : (⟨(717/2000:ℚ), (717/2000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (717/2000:ℚ)
  let v2 : ℝ := (91/50 : ℝ)
  have h2 : (⟨(91/50:ℚ), (91/50:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (91/50:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(142/125:ℚ), (57/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(517/125:ℚ), (207/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(399113081291/10000000000000:ℚ), (50094266143/1250000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (717/2000:ℚ) (399113081291,400754129144)) (right:=powerIntervalFromScaled (717/2000:ℚ) (399113081291,400754129144)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(65400922273709/10000000000000:ℚ), (65557767886323/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (65400922273709,65557767886323)) (right:=powerIntervalFromScaled (91/50:ℚ) (65400922273709,65557767886323)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(13160007071/2000000000:ℚ), (65958522015467/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(934360502041/125000000000:ℚ), (75192715097633/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(1650731704219/10000000000000:ℚ), (1659122094657/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(73089718068623/10000000000000:ℚ), (36770991696707/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (73089718068623/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell9Weight27Data : MinorBoxPowers := ⟨⟨(399113081291,400754129144),(399113081291,400754129144)⟩,⟨(399113081291,400754129144),(399113081291,400754129144)⟩,⟨(65400922273709,65557767886323),(65400922273709,65557767886323)⟩,⟨(964351332279,972297953238),(964351332279,972297953238)⟩,⟨(239857554655604,240041782463629),(240833722184156,241018936293426)⟩⟩

private theorem minor310Cell9Weight27 (p x y z : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (717/2000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (717/2000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(91/50 : ℝ)^p) : minorWeight p x y z≤(1621459/400000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(392/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (717/2000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (717/2000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(91/50 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell9Weight27First p hp y hy)
  have boundY : minorWeight p (717/2000 : ℝ) y (91/50 : ℝ)≤minorWeight p (717/2000 : ℝ) (717/2000 : ℝ) (91/50 : ℝ) := by
    rw [minorWeight_swap p (717/2000 : ℝ) y,minorWeight_swap p (717/2000 : ℝ) (717/2000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(717/2000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell9Weight27Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell9Weight27Data) (by decide +kernel) hp
    (RatInterval.point_contains (717/2000:ℚ)) (RatInterval.point_contains (717/2000:ℚ)) (RatInterval.point_contains (91/50:ℚ))
  have exactUpper : ((minor310Cell9Weight27Data.range (RatInterval.point (717/2000:ℚ)) (RatInterval.point (717/2000:ℚ)) (RatInterval.point (91/50:ℚ))).hi:ℝ)≤
      (((1621459/400000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell9Weight28First (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (717/2000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (717/2000 : ℝ)
  have h2 : (⟨(717/2000:ℚ), (717/2000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (717/2000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(142/125:ℚ), (57/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(517/125:ℚ), (207/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(65400922273709/10000000000000:ℚ), (57772797048249/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (65400922273709,65557767886323)) (right:=powerIntervalFromScaled (109/50:ℚ) (115185964700455,115545594096498)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(65400922273709/10000000000000:ℚ), (231091188193/20000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(74295447702933/10000000000000:ℚ), (13172197727001/1000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(399113081291/10000000000000:ℚ), (50094266143/1250000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (717/2000:ℚ) (399113081291,400754129144)) (right:=powerIntervalFromScaled (717/2000:ℚ) (399113081291,400754129144)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1650731704219/10000000000000:ℚ), (1659122094657/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(18159081402069/2500000000000:ℚ), (130071245565791/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (18159081402069/2500000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell9Weight28Second (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((717/2000 : ℝ)^p+(0 : ℝ)^p) (91/50 : ℝ)≤0 := by
  let v0 : ℝ := (717/2000 : ℝ)
  have h0 : (⟨(717/2000:ℚ), (717/2000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (717/2000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (91/50 : ℝ)
  have h4 : (⟨(91/50:ℚ), (91/50:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (91/50:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(142/125:ℚ), (57/50:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(517/125:ℚ), (207/50:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(399113081291/10000000000000:ℚ), (50094266143/1250000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (717/2000:ℚ) (399113081291,400754129144)) (right:=powerIntervalFromScaled (717/2000:ℚ) (399113081291,400754129144)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(399113081291/10000000000000:ℚ), (200377064573/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(226696230173/5000000000000:ℚ), (456859707227/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(65400922273709/10000000000000:ℚ), (65557767886323/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (65400922273709,65557767886323)) (right:=powerIntervalFromScaled (91/50:ℚ) (65400922273709,65557767886323)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(13524910726203/500000000000:ℚ), (135704579524689/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-33869470823629/1250000000000:ℚ), (-270041354816833/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-270041354816833/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell9Weight28Data : MinorBoxPowers := ⟨⟨(399113081291,400754129144),(399113081291,400754129144)⟩,⟨(65400922273709,65557767886323),(65400922273709,65557767886323)⟩,⟨(0,2),(0,2)⟩,⟨(6146091544935,6156597795927),(6146091544935,6156597795927)⟩,⟨(237431485873063,237613266597183),(238393674570431,238576425103877)⟩⟩

private theorem minor310Cell9Weight28 (p x y z : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (717/2000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (717/2000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(129649987/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(392/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (717/2000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell9Weight28First p hp y hy)
  have boundY : minorWeight p (717/2000 : ℝ) y (0 : ℝ)≤minorWeight p (717/2000 : ℝ) (91/50 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (717/2000 : ℝ) y,minorWeight_swap p (717/2000 : ℝ) (91/50 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(91/50 : ℝ)) (by norm_num : 0≤(717/2000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell9Weight28Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell9Weight28Data) (by decide +kernel) hp
    (RatInterval.point_contains (717/2000:ℚ)) (RatInterval.point_contains (91/50:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell9Weight28Data.range (RatInterval.point (717/2000:ℚ)) (RatInterval.point (91/50:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((129649987/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell9Weight29Corner0 : MinorBoxPowers := ⟨⟨(6516335973951,6519892064588),(6516335973951,6519892064588)⟩,⟨(6516335973951,6519892064588),(6516335973951,6519892064588)⟩,⟨(31962475972436,32009883133174),(31962475972436,32009883133174)⟩,⟨(7327320585474,7335320088882),(7327320585474,7335320088882)⟩,⟨(125328976808376,125405567766210),(125584373292541,125661182140734)⟩⟩
private theorem minor310Cell9Weight29Corner0Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (488481309/10000000000 : ℝ)≤minorWeight p (349/400 : ℝ) (349/400 : ℝ) (2897/2000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight29Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (349/400:ℚ))
    (RatInterval.point_contains (349/400:ℚ)) (RatInterval.point_contains (2897/2000:ℚ))
  have h0 : (((488481309/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight29Corner0.range
    (RatInterval.point (349/400:ℚ)) (RatInterval.point (349/400:ℚ))
    (RatInterval.point (2897/2000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight29Corner1 : MinorBoxPowers := ⟨⟨(6516335973951,6519892064588),(6516335973951,6519892064588)⟩,⟨(31962475972436,32009883133174),(31962475972436,32009883133174)⟩,⟨(31962475972436,32009883133174),(31962475972436,32009883133174)⟩,⟨(13047068734958,13059293608049),(13047068734958,13059293608049)⟩,⟨(266257277144341,266468504939426),(266882657886049,267094533219089)⟩⟩
private theorem minor310Cell9Weight29Corner1Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (488481309/10000000000 : ℝ)≤minorWeight p (349/400 : ℝ) (2897/2000 : ℝ) (2897/2000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight29Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (349/400:ℚ))
    (RatInterval.point_contains (2897/2000:ℚ)) (RatInterval.point_contains (2897/2000:ℚ))
  have h0 : (((488481309/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight29Corner1.range
    (RatInterval.point (349/400:ℚ)) (RatInterval.point (2897/2000:ℚ))
    (RatInterval.point (2897/2000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight29Corner2 : MinorBoxPowers := ⟨⟨(31962475972436,32009883133174),(31962475972436,32009883133174)⟩,⟨(6516335973951,6519892064588),(6516335973951,6519892064588)⟩,⟨(31962475972436,32009883133174),(31962475972436,32009883133174)⟩,⟨(13047068734958,13059293608049),(13047068734958,13059293608049)⟩,⟨(266257277144341,266468504939426),(266882657886049,267094533219089)⟩⟩
private theorem minor310Cell9Weight29Corner2Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (488481309/10000000000 : ℝ)≤minorWeight p (2897/2000 : ℝ) (349/400 : ℝ) (2897/2000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight29Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (2897/2000:ℚ))
    (RatInterval.point_contains (349/400:ℚ)) (RatInterval.point_contains (2897/2000:ℚ))
  have h0 : (((488481309/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight29Corner2.range
    (RatInterval.point (2897/2000:ℚ)) (RatInterval.point (349/400:ℚ))
    (RatInterval.point (2897/2000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight29Corner3 : MinorBoxPowers := ⟨⟨(31962475972436,32009883133174),(31962475972436,32009883133174)⟩,⟨(31962475972436,32009883133174),(31962475972436,32009883133174)⟩,⟨(31962475972436,32009883133174),(31962475972436,32009883133174)⟩,⟨(23206349622396,23275240594666),(23206349622396,23275240594666)⟩,⟨(447158593831924,447569400088604),(448274130225891,448686231463558)⟩⟩
private theorem minor310Cell9Weight29Corner3Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (488481309/10000000000 : ℝ)≤minorWeight p (2897/2000 : ℝ) (2897/2000 : ℝ) (2897/2000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight29Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (2897/2000:ℚ))
    (RatInterval.point_contains (2897/2000:ℚ)) (RatInterval.point_contains (2897/2000:ℚ))
  have h0 : (((488481309/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight29Corner3.range
    (RatInterval.point (2897/2000:ℚ)) (RatInterval.point (2897/2000:ℚ))
    (RatInterval.point (2897/2000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell9Weight29 (p x y z : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(349/400:ℚ), (2897/2000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(349/400:ℚ), (2897/2000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(349/400:ℚ), (2897/2000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (488481309/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(392/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(349/400:ℚ), (2897/2000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell9Weight29Corner0Sound p hp) (minor310Cell9Weight29Corner1Sound p hp) (minor310Cell9Weight29Corner2Sound p hp) (minor310Cell9Weight29Corner3Sound p hp)


private def minor310Cell9Weight30Corner0 : MinorBoxPowers := ⟨⟨(3485002219193,3489685105357),(3485002219193,3489685105357)⟩,⟨(7058693603411,7061826426012),(7058693603411,7061826426012)⟩,⟨(13676787646523,13682250991207),(13676787646523,13682250991207)⟩,⟨(6009962020706,6020708713432),(6009962020706,6020708713432)⟩,⟨(44244403352704,44260305079211),(44285190476268,44301116725504)⟩⟩
private theorem minor310Cell9Weight30Corner0Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (114929301/1000000000 : ℝ)≤minorWeight p (4289/6000 : ℝ) (179/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight30Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (4289/6000:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((114929301/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight30Corner0.range
    (RatInterval.point (4289/6000:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight30Corner1 : MinorBoxPowers := ⟨⟨(3485002219193,3489685105357),(3485002219193,3489685105357)⟩,⟨(13676787646523,13682250991207),(13676787646523,13682250991207)⟩,⟨(13676787646523,13682250991207),(13676787646523,13682250991207)⟩,⟨(7642341920085,7649555429541),(7642341920085,7649555429541)⟩,⟨(66409080939175,66439468051033),(66465600454364,66496027097122)⟩⟩
private theorem minor310Cell9Weight30Corner1Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (114929301/1000000000 : ℝ)≤minorWeight p (4289/6000 : ℝ) (221/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight30Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (4289/6000:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((114929301/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight30Corner1.range
    (RatInterval.point (4289/6000:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight30Corner2 : MinorBoxPowers := ⟨⟨(8917387406520,8918689122932),(8917387406520,8918689122932)⟩,⟨(7058693603411,7061826426012),(7058693603411,7061826426012)⟩,⟨(13676787646523,13682250991207),(13676787646523,13682250991207)⟩,⟨(8453015570921,8458001705394),(8453015570921,8458001705394)⟩,⟨(62173018118901,62200476263671),(62207910153528,62235392145179)⟩⟩
private theorem minor310Cell9Weight30Corner2Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (114929301/1000000000 : ℝ)≤minorWeight p (1157/1200 : ℝ) (179/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight30Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (1157/1200:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((114929301/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight30Corner2.range
    (RatInterval.point (1157/1200:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight30Corner3 : MinorBoxPowers := ⟨⟨(8917387406520,8918689122932),(8917387406520,8918689122932)⟩,⟨(13676787646523,13682250991207),(13676787646523,13682250991207)⟩,⟨(13676787646523,13682250991207),(13676787646523,13682250991207)⟩,⟨(10746235360000,10748958982806),(10746235360000,10748958982806)⟩,⟨(87234311051602,87279979569577),(87283758888914,87329465251438)⟩⟩
private theorem minor310Cell9Weight30Corner3Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (114929301/1000000000 : ℝ)≤minorWeight p (1157/1200 : ℝ) (221/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight30Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (1157/1200:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((114929301/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight30Corner3.range
    (RatInterval.point (1157/1200:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell9Weight30 (p x y z : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(4289/6000:ℚ), (1157/1200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (114929301/1000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(392/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell9Weight30Corner0Sound p hp) (minor310Cell9Weight30Corner1Sound p hp) (minor310Cell9Weight30Corner2Sound p hp) (minor310Cell9Weight30Corner3Sound p hp)


private def minor310Cell9Weight31Corner0 : MinorBoxPowers := ⟨⟨(7058693603411,7061826426012),(7058693603411,7061826426012)⟩,⟨(7058693603411,7061826426012),(7058693603411,7061826426012)⟩,⟨(8917387406520,8918689122932),(8917387406520,8918689122932)⟩,⟨(7765269279188,7772163645474),(7765269279188,7772163645474)⟩,⟨(40664161583125,40677947142093),(40686622127358,40700420731206)⟩⟩
private theorem minor310Cell9Weight31Corner0Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (1436674207/10000000000 : ℝ)≤minorWeight p (179/200 : ℝ) (179/200 : ℝ) (1157/1200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight31Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (179/200:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (1157/1200:ℚ))
  have h0 : (((1436674207/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight31Corner0.range
    (RatInterval.point (179/200:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (1157/1200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight31Corner1 : MinorBoxPowers := ⟨⟨(7058693603411,7061826426012),(7058693603411,7061826426012)⟩,⟨(13676787646523,13682250991207),(13676787646523,13682250991207)⟩,⟨(8917387406520,8918689122932),(8917387406520,8918689122932)⟩,⟨(9874412305539,9874850195107),(9874412305539,9874850195107)⟩,⟨(62173018118901,62200476263671),(62207910153528,62235392145179)⟩⟩
private theorem minor310Cell9Weight31Corner1Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (1436674207/10000000000 : ℝ)≤minorWeight p (179/200 : ℝ) (221/200 : ℝ) (1157/1200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight31Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (179/200:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (1157/1200:ℚ))
  have h0 : (((1436674207/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight31Corner1.range
    (RatInterval.point (179/200:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (1157/1200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight31Corner2 : MinorBoxPowers := ⟨⟨(13676787646523,13682250991207),(13676787646523,13682250991207)⟩,⟨(7058693603411,7061826426012),(7058693603411,7061826426012)⟩,⟨(8917387406520,8918689122932),(8917387406520,8918689122932)⟩,⟨(9874412305539,9874850195107),(9874412305539,9874850195107)⟩,⟨(62173018118901,62200476263671),(62207910153528,62235392145179)⟩⟩
private theorem minor310Cell9Weight31Corner2Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (1436674207/10000000000 : ℝ)≤minorWeight p (221/200 : ℝ) (179/200 : ℝ) (1157/1200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight31Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (221/200:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (1157/1200:ℚ))
  have h0 : (((1436674207/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight31Corner2.range
    (RatInterval.point (221/200:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (1157/1200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight31Corner3 : MinorBoxPowers := ⟨⟨(13676787646523,13682250991207),(13676787646523,13682250991207)⟩,⟨(13676787646523,13682250991207),(13676787646523,13682250991207)⟩,⟨(8917387406520,8918689122932),(8917387406520,8918689122932)⟩,⟨(12546399023978,12556424622791),(12546399023978,12556424622791)⟩,⟨(87234311051602,87279979569577),(87283758888914,87329465251438)⟩⟩
private theorem minor310Cell9Weight31Corner3Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (1436674207/10000000000 : ℝ)≤minorWeight p (221/200 : ℝ) (221/200 : ℝ) (1157/1200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight31Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (221/200:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (1157/1200:ℚ))
  have h0 : (((1436674207/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight31Corner3.range
    (RatInterval.point (221/200:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (1157/1200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell9Weight31 (p x y z : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(4289/6000:ℚ), (1157/1200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1436674207/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(392/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(4289/6000:ℚ), (1157/1200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell9Weight31Corner0Sound p hp) (minor310Cell9Weight31Corner1Sound p hp) (minor310Cell9Weight31Corner2Sound p hp) (minor310Cell9Weight31Corner3Sound p hp)


private theorem minor310Cell9Weight32First (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (2341/6000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(179/100 : ℝ)^p) (2341/6000 : ℝ) := by
  let v0 : ℝ := (179/100 : ℝ)
  have h0 : (⟨(179/100:ℚ), (179/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (179/100:ℚ)
  let v2 : ℝ := (2341/6000 : ℝ)
  have h2 : (⟨(2341/6000:ℚ), (2341/6000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2341/6000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(142/125:ℚ), (57/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(517/125:ℚ), (207/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (261294649299/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (2341/6000:ℚ) (520625592260,522589298598)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(3103967100807/500000000000:ℚ), (31112042372023/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (62079342016140,62224084744046)) (right:=powerIntervalFromScaled (179/100:ℚ) (62079342016140,62224084744046)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(3103967100807/500000000000:ℚ), (15686668510661/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(14104426506067/2000000000000:ℚ), (14306241681723/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(26031279613/500000000000:ℚ), (261294649299/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2341/6000:ℚ) (520625592260,522589298598)) (right:=powerIntervalFromScaled (2341/6000:ℚ) (520625592260,522589298598)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(2153307449587/10000000000000:ℚ), (540879924049/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(68358612834139/10000000000000:ℚ), (17344475239757/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (68358612834139/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell9Weight32Second (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((2341/6000 : ℝ)^p+(179/100 : ℝ)^p) (2341/6000 : ℝ) := by
  let v0 : ℝ := (2341/6000 : ℝ)
  have h0 : (⟨(2341/6000:ℚ), (2341/6000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2341/6000:ℚ)
  let v2 : ℝ := (179/100 : ℝ)
  have h2 : (⟨(179/100:ℚ), (179/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (179/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(142/125:ℚ), (57/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(517/125:ℚ), (207/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(26031279613/500000000000:ℚ), (261294649299/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2341/6000:ℚ) (520625592260,522589298598)) (right:=powerIntervalFromScaled (2341/6000:ℚ) (520625592260,522589298598)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(3103967100807/500000000000:ℚ), (31112042372023/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (62079342016140,62224084744046)) (right:=powerIntervalFromScaled (179/100:ℚ) (62079342016140,62224084744046)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(156499919021/25000000000:ℚ), (15686668510661/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(35556781601571/5000000000000:ℚ), (14306241681723/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(2153307449587/10000000000000:ℚ), (540879924049/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(34475021753473/5000000000000:ℚ), (17344475239757/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (34475021753473/5000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell9Weight32Data : MinorBoxPowers := ⟨⟨(520625592260,522589298598),(520625592260,522589298598)⟩,⟨(520625592260,522589298598),(520625592260,522589298598)⟩,⟨(62079342016140,62224084744046),(62079342016140,62224084744046)⟩,⟨(1169635045179,1178474992268),(1169635045179,1178474992268)⟩,⟨(221404045276272,221569813355865),(222281421206802,222448058770123)⟩⟩

private theorem minor310Cell9Weight32 (p x y z : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (2341/6000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (2341/6000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(179/100 : ℝ)^p) : minorWeight p x y z≤(53227347/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(392/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (2341/6000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (2341/6000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(179/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell9Weight32First p hp y hy)
  have boundY : minorWeight p (2341/6000 : ℝ) y (179/100 : ℝ)≤minorWeight p (2341/6000 : ℝ) (2341/6000 : ℝ) (179/100 : ℝ) := by
    rw [minorWeight_swap p (2341/6000 : ℝ) y,minorWeight_swap p (2341/6000 : ℝ) (2341/6000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(2341/6000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell9Weight32Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell9Weight32Data) (by decide +kernel) hp
    (RatInterval.point_contains (2341/6000:ℚ)) (RatInterval.point_contains (2341/6000:ℚ)) (RatInterval.point_contains (179/100:ℚ))
  have exactUpper : ((minor310Cell9Weight32Data.range (RatInterval.point (2341/6000:ℚ)) (RatInterval.point (2341/6000:ℚ)) (RatInterval.point (179/100:ℚ))).hi:ℝ)≤
      (((53227347/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell9Weight33First (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (2341/6000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (2341/6000 : ℝ)
  have h2 : (⟨(2341/6000:ℚ), (2341/6000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2341/6000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(142/125:ℚ), (57/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(517/125:ℚ), (207/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(3103967100807/500000000000:ℚ), (60306169455671/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (62079342016140,62224084744046)) (right:=powerIntervalFromScaled (221/100:ℚ) (120230366306289,120612338911342)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(3103967100807/500000000000:ℚ), (7538271181959/625000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(14104426506067/2000000000000:ℚ), (137498066358933/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(26031279613/500000000000:ℚ), (261294649299/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2341/6000:ℚ) (520625592260,522589298598)) (right:=powerIntervalFromScaled (2341/6000:ℚ) (520625592260,522589298598)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(2153307449587/10000000000000:ℚ), (540879924049/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(68358612834139/10000000000000:ℚ), (67672379454673/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (68358612834139/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell9Weight33Second (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((2341/6000 : ℝ)^p+(0 : ℝ)^p) (179/100 : ℝ)≤0 := by
  let v0 : ℝ := (2341/6000 : ℝ)
  have h0 : (⟨(2341/6000:ℚ), (2341/6000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2341/6000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (179/100 : ℝ)
  have h4 : (⟨(179/100:ℚ), (179/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (179/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(142/125:ℚ), (57/50:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(517/125:ℚ), (207/50:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(26031279613/500000000000:ℚ), (261294649299/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2341/6000:ℚ) (520625592260,522589298598)) (right:=powerIntervalFromScaled (2341/6000:ℚ) (520625592260,522589298598)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(26031279613/500000000000:ℚ), (2612946493/50000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(591430672807/10000000000000:ℚ), (148937950101/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(3103967100807/500000000000:ℚ), (31112042372023/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (62079342016140,62224084744046)) (right:=powerIntervalFromScaled (179/100:ℚ) (62079342016140,62224084744046)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(51352031715751/2000000000000:ℚ), (257607710840351/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-32127035020943/1250000000000:ℚ), (-256164406778351/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-256164406778351/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell9Weight33Data : MinorBoxPowers := ⟨⟨(520625592260,522589298598),(520625592260,522589298598)⟩,⟨(62079342016140,62224084744046),(62079342016140,62224084744046)⟩,⟨(0,2),(0,2)⟩,⟨(6641675324734,6651218708080),(6641675324734,6651218708080)⟩,⟨(218342669644413,218505410494333),(219203582936113,219367174053837)⟩⟩

private theorem minor310Cell9Weight33 (p x y z : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (2341/6000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (2341/6000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(152311473/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(392/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (2341/6000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell9Weight33First p hp y hy)
  have boundY : minorWeight p (2341/6000 : ℝ) y (0 : ℝ)≤minorWeight p (2341/6000 : ℝ) (179/100 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (2341/6000 : ℝ) y,minorWeight_swap p (2341/6000 : ℝ) (179/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(179/100 : ℝ)) (by norm_num : 0≤(2341/6000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell9Weight33Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell9Weight33Data) (by decide +kernel) hp
    (RatInterval.point_contains (2341/6000:ℚ)) (RatInterval.point_contains (179/100:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell9Weight33Data.range (RatInterval.point (2341/6000:ℚ)) (RatInterval.point (179/100:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((152311473/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell9Weight34Corner0 : MinorBoxPowers := ⟨⟨(5483301957295,5487500753204),(5483301957295,5487500753204)⟩,⟨(5483301957295,5487500753204),(5483301957295,5487500753204)⟩,⟨(35304218744597,35361067214171),(35304218744597,35361067214171)⟩,⟨(6464198606076,6474102216234),(6464198606076,6474102216234)⟩,⟨(131359928887680,131441698183014),(131671471751839,131753510392191)⟩⟩
private theorem minor310Cell9Weight34Corner0Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (417745971/10000000000 : ℝ)≤minorWeight p (991/1200 : ℝ) (991/1200 : ℝ) (8971/6000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight34Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (991/1200:ℚ))
    (RatInterval.point_contains (991/1200:ℚ)) (RatInterval.point_contains (8971/6000:ℚ))
  have h0 : (((417745971/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight34Corner0.range
    (RatInterval.point (991/1200:ℚ)) (RatInterval.point (991/1200:ℚ))
    (RatInterval.point (8971/6000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight34Corner1 : MinorBoxPowers := ⟨⟨(5483301957295,5487500753204),(5483301957295,5487500753204)⟩,⟨(35304218744597,35361067214171),(35304218744597,35361067214171)⟩,⟨(35304218744597,35361067214171),(35304218744597,35361067214171)⟩,⟨(12706828508925,12717551259879),(12706828508925,12717551259879)⟩,⟨(303135135278573,303385128094137),(303925131964271,304175967577891)⟩⟩
private theorem minor310Cell9Weight34Corner1Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (417745971/10000000000 : ℝ)≤minorWeight p (991/1200 : ℝ) (8971/6000 : ℝ) (8971/6000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight34Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (991/1200:ℚ))
    (RatInterval.point_contains (8971/6000:ℚ)) (RatInterval.point_contains (8971/6000:ℚ))
  have h0 : (((417745971/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight34Corner1.range
    (RatInterval.point (991/1200:ℚ)) (RatInterval.point (8971/6000:ℚ))
    (RatInterval.point (8971/6000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight34Corner2 : MinorBoxPowers := ⟨⟨(35304218744597,35361067214171),(35304218744597,35361067214171)⟩,⟨(5483301957295,5487500753204),(5483301957295,5487500753204)⟩,⟨(35304218744597,35361067214171),(35304218744597,35361067214171)⟩,⟨(12706828508925,12717551259879),(12706828508925,12717551259879)⟩,⟨(303135135278573,303385128094137),(303925131964271,304175967577891)⟩⟩
private theorem minor310Cell9Weight34Corner2Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (417745971/10000000000 : ℝ)≤minorWeight p (8971/6000 : ℝ) (991/1200 : ℝ) (8971/6000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight34Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (8971/6000:ℚ))
    (RatInterval.point_contains (991/1200:ℚ)) (RatInterval.point_contains (8971/6000:ℚ))
  have h0 : (((417745971/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight34Corner2.range
    (RatInterval.point (8971/6000:ℚ)) (RatInterval.point (991/1200:ℚ))
    (RatInterval.point (8971/6000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight34Corner3 : MinorBoxPowers := ⟨⟨(35304218744597,35361067214171),(35304218744597,35361067214171)⟩,⟨(35304218744597,35361067214171),(35304218744597,35361067214171)⟩,⟨(35304218744597,35361067214171),(35304218744597,35361067214171)⟩,⟨(24939904462805,25020287881558),(24939904462805,25020287881558)⟩,⟨(528521740561480,529028664497121),(529953244119669,530461887758910)⟩⟩
private theorem minor310Cell9Weight34Corner3Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (417745971/10000000000 : ℝ)≤minorWeight p (8971/6000 : ℝ) (8971/6000 : ℝ) (8971/6000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight34Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (8971/6000:ℚ))
    (RatInterval.point_contains (8971/6000:ℚ)) (RatInterval.point_contains (8971/6000:ℚ))
  have h0 : (((417745971/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight34Corner3.range
    (RatInterval.point (8971/6000:ℚ)) (RatInterval.point (8971/6000:ℚ))
    (RatInterval.point (8971/6000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell9Weight34 (p x y z : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(991/1200:ℚ), (8971/6000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(991/1200:ℚ), (8971/6000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(991/1200:ℚ), (8971/6000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (417745971/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(392/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(991/1200:ℚ), (8971/6000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell9Weight34Corner0Sound p hp) (minor310Cell9Weight34Corner1Sound p hp) (minor310Cell9Weight34Corner2Sound p hp) (minor310Cell9Weight34Corner3Sound p hp)


private def minor310Cell9Weight35Corner0 : MinorBoxPowers := ⟨⟨(3236172069785,3240826406765),(3236172069785,3240826406765)⟩,⟨(6693844056141,6697267718002),(6693844056141,6697267718002)⟩,⟨(14267494673772,14273963805596),(14267494673772,14273963805596)⟩,⟨(5738833590158,5750026742041),(5738833590158,5750026742041)⟩,⟨(44173877876876,44189737222310),(44218531882595,44234418058928)⟩⟩
private theorem minor310Cell9Weight35Corner0Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (54026227/500000000 : ℝ)≤minorWeight p (4189/6000 : ℝ) (22/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight35Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (4189/6000:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((54026227/500000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight35Corner0.range
    (RatInterval.point (4189/6000:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight35Corner1 : MinorBoxPowers := ⟨⟨(3236172069785,3240826406765),(3236172069785,3240826406765)⟩,⟨(14267494673772,14273963805596),(14267494673772,14273963805596)⟩,⟨(14267494673772,14273963805596),(14267494673772,14273963805596)⟩,⟨(7554781901171,7562218519725),(7554781901171,7562218519725)⟩,⟨(69819880234439,69852673403803),(69884886809578,69917726233767)⟩⟩
private theorem minor310Cell9Weight35Corner1Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (54026227/500000000 : ℝ)≤minorWeight p (4189/6000 : ℝ) (28/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight35Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (4189/6000:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((54026227/500000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight35Corner1.range
    (RatInterval.point (4189/6000:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight35Corner2 : MinorBoxPowers := ⟨⟨(9410419430521,9411147927890),(9410419430521,9411147927890)⟩,⟨(6693844056141,6697267718002),(6693844056141,6697267718002)⟩,⟨(14267494673772,14273963805596),(14267494673772,14273963805596)⟩,⟨(8455295563338,8460275036929),(8455295563338,8460275036929)⟩,⟨(64727828200512,64757044772872),(64765886508669,64795129462597)⟩⟩
private theorem minor310Cell9Weight35Corner2Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (54026227/500000000 : ℝ)≤minorWeight p (1177/1200 : ℝ) (22/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight35Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (1177/1200:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((54026227/500000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight35Corner2.range
    (RatInterval.point (1177/1200:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight35Corner3 : MinorBoxPowers := ⟨⟨(9410419430521,9411147927890),(9410419430521,9411147927890)⟩,⟨(14267494673772,14273963805596),(14267494673772,14273963805596)⟩,⟨(14267494673772,14273963805596),(14267494673772,14273963805596)⟩,⟨(11126634959530,11130818290413),(11126634959530,11130818290413)⟩,⟨(94110394245059,94161388728107),(94167383971183,94218423116768)⟩⟩
private theorem minor310Cell9Weight35Corner3Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (54026227/500000000 : ℝ)≤minorWeight p (1177/1200 : ℝ) (28/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight35Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (1177/1200:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((54026227/500000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight35Corner3.range
    (RatInterval.point (1177/1200:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell9Weight35 (p x y z : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(4189/6000:ℚ), (1177/1200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (54026227/500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(392/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell9Weight35Corner0Sound p hp) (minor310Cell9Weight35Corner1Sound p hp) (minor310Cell9Weight35Corner2Sound p hp) (minor310Cell9Weight35Corner3Sound p hp)


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private def minor310Cell9Weight36Corner0 : MinorBoxPowers := ⟨⟨(6693844056141,6697267718002),(6693844056141,6697267718002)⟩,⟨(6693844056141,6697267718002),(6693844056141,6697267718002)⟩,⟨(9410419430521,9411147927890),(9410419430521,9411147927890)⟩,⟨(7471718348454,7479363336508),(7471718348454,7479363336508)⟩,⟨(39964253373353,39977633943380),(39986581439355,39999974883614)⟩⟩
private theorem minor310Cell9Weight36Corner0Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (686526839/5000000000 : ℝ)≤minorWeight p (22/25 : ℝ) (22/25 : ℝ) (1177/1200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight36Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (22/25:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (1177/1200:ℚ))
  have h0 : (((686526839/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight36Corner0.range
    (RatInterval.point (22/25:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (1177/1200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight36Corner1 : MinorBoxPowers := ⟨⟨(6693844056141,6697267718002),(6693844056141,6697267718002)⟩,⟨(14267494673772,14273963805596),(14267494673772,14273963805596)⟩,⟨(9410419430521,9411147927890),(9410419430521,9411147927890)⟩,⟨(9836006160964,9836576850254),(9836006160964,9836576850254)⟩,⟨(64727828200512,64757044772872),(64765886508669,64795129462597)⟩⟩
private theorem minor310Cell9Weight36Corner1Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (686526839/5000000000 : ℝ)≤minorWeight p (22/25 : ℝ) (28/25 : ℝ) (1177/1200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight36Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (22/25:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (1177/1200:ℚ))
  have h0 : (((686526839/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight36Corner1.range
    (RatInterval.point (22/25:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (1177/1200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight36Corner2 : MinorBoxPowers := ⟨⟨(14267494673772,14273963805596),(14267494673772,14273963805596)⟩,⟨(6693844056141,6697267718002),(6693844056141,6697267718002)⟩,⟨(9410419430521,9411147927890),(9410419430521,9411147927890)⟩,⟨(9836006160964,9836576850254),(9836006160964,9836576850254)⟩,⟨(64727828200512,64757044772872),(64765886508669,64795129462597)⟩⟩
private theorem minor310Cell9Weight36Corner2Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (686526839/5000000000 : ℝ)≤minorWeight p (28/25 : ℝ) (22/25 : ℝ) (1177/1200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight36Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (28/25:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (1177/1200:ℚ))
  have h0 : (((686526839/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight36Corner2.range
    (RatInterval.point (28/25:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (1177/1200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight36Corner3 : MinorBoxPowers := ⟨⟨(14267494673772,14273963805596),(14267494673772,14273963805596)⟩,⟨(14267494673772,14273963805596),(14267494673772,14273963805596)⟩,⟨(9410419430521,9411147927890),(9410419430521,9411147927890)⟩,⟨(12936695247660,12948429355420),(12936695247660,12948429355420)⟩,⟨(94110394245059,94161388728107),(94167383971183,94218423116768)⟩⟩
private theorem minor310Cell9Weight36Corner3Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (686526839/5000000000 : ℝ)≤minorWeight p (28/25 : ℝ) (28/25 : ℝ) (1177/1200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight36Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (28/25:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (1177/1200:ℚ))
  have h0 : (((686526839/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight36Corner3.range
    (RatInterval.point (28/25:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (1177/1200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell9Weight36 (p x y z : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(4189/6000:ℚ), (1177/1200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (686526839/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(392/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(4189/6000:ℚ), (1177/1200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell9Weight36Corner0Sound p hp) (minor310Cell9Weight36Corner1Sound p hp) (minor310Cell9Weight36Corner2Sound p hp) (minor310Cell9Weight36Corner3Sound p hp)


private theorem minor310Cell9Weight37First (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (2531/6000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(44/25 : ℝ)^p) (2531/6000 : ℝ) := by
  let v0 : ℝ := (44/25 : ℝ)
  have h0 : (⟨(44/25:ℚ), (44/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44/25:ℚ)
  let v2 : ℝ := (2531/6000 : ℝ)
  have h2 : (⟨(2531/6000:ℚ), (2531/6000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2531/6000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(142/125:ℚ), (57/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(517/125:ℚ), (207/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (133497103133/2000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (2531/6000:ℚ) (665184942295,667485515665)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(5887456702533/1000000000000:ℚ), (236031392331/40000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (58874567025330,59007848082750)) (right:=powerIntervalFromScaled (44/25:ℚ) (58874567025330,59007848082750)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(5887456702533/1000000000000:ℚ), (11935066719683/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(33440754070387/5000000000000:ℚ), (34014940151097/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(133036988459/2000000000000:ℚ), (133497103133/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2531/6000:ℚ) (665184942295,667485515665)) (right:=powerIntervalFromScaled (2531/6000:ℚ) (665184942295,667485515665)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(687801230333/2500000000000:ℚ), (1381695017427/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(200369119081/31250000000:ℚ), (32639337690431/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (200369119081/31250000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell9Weight37Second (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((2531/6000 : ℝ)^p+(44/25 : ℝ)^p) (2531/6000 : ℝ) := by
  let v0 : ℝ := (2531/6000 : ℝ)
  have h0 : (⟨(2531/6000:ℚ), (2531/6000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2531/6000:ℚ)
  let v2 : ℝ := (44/25 : ℝ)
  have h2 : (⟨(44/25:ℚ), (44/25:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44/25:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(142/125:ℚ), (57/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(517/125:ℚ), (207/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(133036988459/2000000000000:ℚ), (133497103133/2000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2531/6000:ℚ) (665184942295,667485515665)) (right:=powerIntervalFromScaled (2531/6000:ℚ) (665184942295,667485515665)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(5887456702533/1000000000000:ℚ), (236031392331/40000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (58874567025330,59007848082750)) (right:=powerIntervalFromScaled (44/25:ℚ) (58874567025330,59007848082750)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(476318015741/80000000000:ℚ), (11935066719683/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(33818579117611/5000000000000:ℚ), (34014940151097/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(687801230333/2500000000000:ℚ), (1381695017427/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(4054610512523/625000000000:ℚ), (32639337690431/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (4054610512523/625000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell9Weight37Data : MinorBoxPowers := ⟨⟨(665184942295,667485515665),(665184942295,667485515665)⟩,⟨(665184942295,667485515665),(665184942295,667485515665)⟩,⟨(58874567025330,59007848082750),(58874567025330,59007848082750)⟩,⟨(1397401612573,1407084285888),(1397401612573,1407084285888)⟩,⟨(204482918349990,204632086150500),(205270818187966,205420751639399)⟩⟩

private theorem minor310Cell9Weight37 (p x y z : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (2531/6000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (2531/6000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(44/25 : ℝ)^p) : minorWeight p x y z≤(34405913/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(392/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (2531/6000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (2531/6000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(44/25 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell9Weight37First p hp y hy)
  have boundY : minorWeight p (2531/6000 : ℝ) y (44/25 : ℝ)≤minorWeight p (2531/6000 : ℝ) (2531/6000 : ℝ) (44/25 : ℝ) := by
    rw [minorWeight_swap p (2531/6000 : ℝ) y,minorWeight_swap p (2531/6000 : ℝ) (2531/6000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(2531/6000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell9Weight37Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell9Weight37Data) (by decide +kernel) hp
    (RatInterval.point_contains (2531/6000:ℚ)) (RatInterval.point_contains (2531/6000:ℚ)) (RatInterval.point_contains (44/25:ℚ))
  have exactUpper : ((minor310Cell9Weight37Data.range (RatInterval.point (2531/6000:ℚ)) (RatInterval.point (2531/6000:ℚ)) (RatInterval.point (44/25:ℚ))).hi:ℝ)≤
      (((34405913/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell9Weight38First (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (2531/6000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (2531/6000 : ℝ)
  have h2 : (⟨(2531/6000:ℚ), (2531/6000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2531/6000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(142/125:ℚ), (57/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(517/125:ℚ), (207/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(5887456702533/1000000000000:ℚ), (62914214964891/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (58874567025330,59007848082750)) (right:=powerIntervalFromScaled (56/25:ℚ) (125423173572249,125828429929782)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(5887456702533/1000000000000:ℚ), (15728553741223/1250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(33440754070387/5000000000000:ℚ), (71722205059977/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(133036988459/2000000000000:ℚ), (133497103133/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2531/6000:ℚ) (665184942295,667485515665)) (right:=powerIntervalFromScaled (2531/6000:ℚ) (665184942295,667485515665)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(687801230333/2500000000000:ℚ), (1381695017427/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(200369119081/31250000000:ℚ), (70346602599311/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (200369119081/31250000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell9Weight38Second (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((2531/6000 : ℝ)^p+(0 : ℝ)^p) (44/25 : ℝ)≤0 := by
  let v0 : ℝ := (2531/6000 : ℝ)
  have h0 : (⟨(2531/6000:ℚ), (2531/6000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2531/6000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (44/25 : ℝ)
  have h4 : (⟨(44/25:ℚ), (44/25:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44/25:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(142/125:ℚ), (57/50:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(517/125:ℚ), (207/50:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(133036988459/2000000000000:ℚ), (133497103133/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2531/6000:ℚ) (665184942295,667485515665)) (right:=powerIntervalFromScaled (2531/6000:ℚ) (665184942295,667485515665)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(133036988459/2000000000000:ℚ), (667485515667/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(755650094447/10000000000000:ℚ), (760933487861/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(5887456702533/1000000000000:ℚ), (236031392331/40000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (58874567025330,59007848082750)) (right:=powerIntervalFromScaled (44/25:ℚ) (58874567025330,59007848082750)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(60876302304191/2500000000000:ℚ), (48858498212517/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-121768420484069/5000000000000:ℚ), (-242744275728903/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-242744275728903/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell9Weight38Data : MinorBoxPowers := ⟨⟨(665184942295,667485515665),(665184942295,667485515665)⟩,⟨(58874567025330,59007848082750),(58874567025330,59007848082750)⟩,⟨(0,2),(0,2)⟩,⟨(7121066826432,7129555384649),(7121066826432,7129555384649)⟩,⟨(200699123963462,200844625098204),(201468033497049,201614278353096)⟩⟩

private theorem minor310Cell9Weight38 (p x y z : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (2531/6000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (2531/6000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(88809/2500000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(392/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (2531/6000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell9Weight38First p hp y hy)
  have boundY : minorWeight p (2531/6000 : ℝ) y (0 : ℝ)≤minorWeight p (2531/6000 : ℝ) (44/25 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (2531/6000 : ℝ) y,minorWeight_swap p (2531/6000 : ℝ) (44/25 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(44/25 : ℝ)) (by norm_num : 0≤(2531/6000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell9Weight38Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell9Weight38Data) (by decide +kernel) hp
    (RatInterval.point_contains (2531/6000:ℚ)) (RatInterval.point_contains (44/25:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell9Weight38Data.range (RatInterval.point (2531/6000:ℚ)) (RatInterval.point (44/25:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((88809/2500000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell9Weight39Corner0 : MinorBoxPowers := ⟨⟨(4567929005927,4572490628977),(4567929005927,4572490628977)⟩,⟨(4567929005927,4572490628977),(4567929005927,4572490628977)⟩,⟨(38876340949321,38943728783670),(38876340949321,38943728783670)⟩,⟨(5661313849716,5672626492392),(5661313849716,5672626492392)⟩,⟨(139776919702122,139866027377956),(140151584718103,140241021952792)⟩⟩
private theorem minor310Cell9Weight39Corner0Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (177330589/5000000000 : ℝ)≤minorWeight p (187/240 : ℝ) (187/240 : ℝ) (9251/6000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight39Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (187/240:ℚ))
    (RatInterval.point_contains (187/240:ℚ)) (RatInterval.point_contains (9251/6000:ℚ))
  have h0 : (((177330589/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight39Corner0.range
    (RatInterval.point (187/240:ℚ)) (RatInterval.point (187/240:ℚ))
    (RatInterval.point (9251/6000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight39Corner1 : MinorBoxPowers := ⟨⟨(4567929005927,4572490628977),(4567929005927,4572490628977)⟩,⟨(38876340949321,38943728783670),(38876340949321,38943728783670)⟩,⟨(38876340949321,38943728783670),(38876340949321,38943728783670)⟩,⟨(12316934036807,12325975119478),(12316934036807,12325975119478)⟩,⟨(346004728534638,346301143681316),(346989851377197,347287349038695)⟩⟩
private theorem minor310Cell9Weight39Corner1Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (177330589/5000000000 : ℝ)≤minorWeight p (187/240 : ℝ) (9251/6000 : ℝ) (9251/6000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight39Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (187/240:ℚ))
    (RatInterval.point_contains (9251/6000:ℚ)) (RatInterval.point_contains (9251/6000:ℚ))
  have h0 : (((177330589/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight39Corner1.range
    (RatInterval.point (187/240:ℚ)) (RatInterval.point (9251/6000:ℚ))
    (RatInterval.point (9251/6000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight39Corner2 : MinorBoxPowers := ⟨⟨(38876340949321,38943728783670),(38876340949321,38943728783670)⟩,⟨(4567929005927,4572490628977),(4567929005927,4572490628977)⟩,⟨(38876340949321,38943728783670),(38876340949321,38943728783670)⟩,⟨(12316934036807,12325975119478),(12316934036807,12325975119478)⟩,⟨(346004728534638,346301143681316),(346989851377197,347287349038695)⟩⟩
private theorem minor310Cell9Weight39Corner2Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (177330589/5000000000 : ℝ)≤minorWeight p (9251/6000 : ℝ) (187/240 : ℝ) (9251/6000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight39Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (9251/6000:ℚ))
    (RatInterval.point_contains (187/240:ℚ)) (RatInterval.point_contains (9251/6000:ℚ))
  have h0 : (((177330589/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight39Corner2.range
    (RatInterval.point (9251/6000:ℚ)) (RatInterval.point (187/240:ℚ))
    (RatInterval.point (9251/6000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight39Corner3 : MinorBoxPowers := ⟨⟨(38876340949321,38943728783670),(38876340949321,38943728783670)⟩,⟨(38876340949321,38943728783670),(38876340949321,38943728783670)⟩,⟨(38876340949321,38943728783670),(38876340949321,38943728783670)⟩,⟨(26743672313100,26836467060300),(26743672313100,26836467060300)⟩,⟨(621487769158392,622108216555080),(623299878099593,623922573511406)⟩⟩
private theorem minor310Cell9Weight39Corner3Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (177330589/5000000000 : ℝ)≤minorWeight p (9251/6000 : ℝ) (9251/6000 : ℝ) (9251/6000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight39Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (9251/6000:ℚ))
    (RatInterval.point_contains (9251/6000:ℚ)) (RatInterval.point_contains (9251/6000:ℚ))
  have h0 : (((177330589/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight39Corner3.range
    (RatInterval.point (9251/6000:ℚ)) (RatInterval.point (9251/6000:ℚ))
    (RatInterval.point (9251/6000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell9Weight39 (p x y z : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(187/240:ℚ), (9251/6000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(187/240:ℚ), (9251/6000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(187/240:ℚ), (9251/6000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (177330589/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(392/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(187/240:ℚ), (9251/6000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell9Weight39Corner0Sound p hp) (minor310Cell9Weight39Corner1Sound p hp) (minor310Cell9Weight39Corner2Sound p hp) (minor310Cell9Weight39Corner3Sound p hp)


private def minor310Cell9Weight40Corner0 : MinorBoxPowers := ⟨⟨(2999734382431,3004339013826),(2999734382431,3004339013826)⟩,⟨(6342063373639,6345743491511),(6342063373639,6345743491511)⟩,⟨(14875344135459,14882880861138),(14875344135459,14882880861138)⟩,⟨(5474562813576,5486147947331),(5474562813576,5486147947331)⟩,⟨(44234141966649,44250037525062),(44282735406950,44298660179851)⟩⟩
private theorem minor310Cell9Weight40Corner0Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (126755181/1250000000 : ℝ)≤minorWeight p (1363/2000 : ℝ) (173/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight40Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (1363/2000:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((126755181/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight40Corner0.range
    (RatInterval.point (1363/2000:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight40Corner1 : MinorBoxPowers := ⟨⟨(2999734382431,3004339013826),(2999734382431,3004339013826)⟩,⟨(14875344135459,14882880861138),(14875344135459,14882880861138)⟩,⟨(14875344135459,14882880861138),(14875344135459,14882880861138)⟩,⟨(7461847392579,7469516928310),(7461847392579,7469516928310)⟩,⟨(73475527371042,73510944018293),(73549760332424,73585230716211)⟩⟩
private theorem minor310Cell9Weight40Corner1Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (126755181/1250000000 : ℝ)≤minorWeight p (1363/2000 : ℝ) (227/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight40Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (1363/2000:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((126755181/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight40Corner1.range
    (RatInterval.point (1363/2000:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight40Corner2 : MinorBoxPowers := ⟨⟨(9921709788028,9921809129855),(9921709788028,9921809129855)⟩,⟨(6342063373639,6345743491511),(6342063373639,6345743491511)⟩,⟨(14875344135459,14882880861138),(14875344135459,14882880861138)⟩,⟨(8451991925420,8456981049722),(8451991925420,8456981049722)⟩,⟨(67500702211392,67531854870736),(67541945675782,67573127343045)⟩⟩
private theorem minor310Cell9Weight40Corner2Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (126755181/1250000000 : ℝ)≤minorWeight p (399/400 : ℝ) (173/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight40Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (399/400:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((126755181/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight40Corner2.range
    (RatInterval.point (399/400:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight40Corner3 : MinorBoxPowers := ⟨⟨(9921709788028,9921809129855),(9921709788028,9921809129855)⟩,⟨(14875344135459,14882880861138),(14875344135459,14882880861138)⟩,⟨(14875344135459,14882880861138),(14875344135459,14882880861138)⟩,⟨(11514374697826,11520093212635),(11514374697826,11520093212635)⟩,⟨(101422047444480,101478838467214),(101487265127645,101544108441449)⟩⟩
private theorem minor310Cell9Weight40Corner3Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (126755181/1250000000 : ℝ)≤minorWeight p (399/400 : ℝ) (227/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight40Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (399/400:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((126755181/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight40Corner3.range
    (RatInterval.point (399/400:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell9Weight40 (p x y z : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(1363/2000:ℚ), (399/400:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (126755181/1250000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(392/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell9Weight40Corner0Sound p hp) (minor310Cell9Weight40Corner1Sound p hp) (minor310Cell9Weight40Corner2Sound p hp) (minor310Cell9Weight40Corner3Sound p hp)


private def minor310Cell9Weight41Corner0 : MinorBoxPowers := ⟨⟨(6342063373639,6345743491511),(6342063373639,6345743491511)⟩,⟨(6342063373639,6345743491511),(6342063373639,6345743491511)⟩,⟨(9921709788028,9921809129855),(9921709788028,9921809129855)⟩,⟨(7184502909954,7192843251930),(7184502909954,7192843251930)⟩,⟨(39399269868686,39412325680804),(39421128852800,39434197193424)⟩⟩
private theorem minor310Cell9Weight41Corner0Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (26261883/200000000 : ℝ)≤minorWeight p (173/200 : ℝ) (173/200 : ℝ) (399/400 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight41Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (173/200:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (399/400:ℚ))
  have h0 : (((26261883/200000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight41Corner0.range
    (RatInterval.point (173/200:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (399/400:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight41Corner1 : MinorBoxPowers := ⟨⟨(6342063373639,6345743491511),(6342063373639,6345743491511)⟩,⟨(14875344135459,14882880861138),(14875344135459,14882880861138)⟩,⟨(9921709788028,9921809129855),(9921709788028,9921809129855)⟩,⟨(9792501452843,9793221938010),(9792501452843,9793221938010)⟩,⟨(67500702211392,67531854870736),(67541945675782,67573127343045)⟩⟩
private theorem minor310Cell9Weight41Corner1Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (26261883/200000000 : ℝ)≤minorWeight p (173/200 : ℝ) (227/200 : ℝ) (399/400 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight41Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (173/200:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (399/400:ℚ))
  have h0 : (((26261883/200000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight41Corner1.range
    (RatInterval.point (173/200:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (399/400:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight41Corner2 : MinorBoxPowers := ⟨⟨(14875344135459,14882880861138),(14875344135459,14882880861138)⟩,⟨(6342063373639,6345743491511),(6342063373639,6345743491511)⟩,⟨(9921709788028,9921809129855),(9921709788028,9921809129855)⟩,⟨(9792501452843,9793221938010),(9792501452843,9793221938010)⟩,⟨(67500702211392,67531854870736),(67541945675782,67573127343045)⟩⟩
private theorem minor310Cell9Weight41Corner2Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (26261883/200000000 : ℝ)≤minorWeight p (227/200 : ℝ) (173/200 : ℝ) (399/400 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight41Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (227/200:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (399/400:ℚ))
  have h0 : (((26261883/200000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight41Corner2.range
    (RatInterval.point (227/200:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (399/400:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight41Corner3 : MinorBoxPowers := ⟨⟨(14875344135459,14882880861138),(14875344135459,14882880861138)⟩,⟨(14875344135459,14882880861138),(14875344135459,14882880861138)⟩,⟨(9921709788028,9921809129855),(9921709788028,9921809129855)⟩,⟨(13333697477889,13347212174010),(13333697477889,13347212174010)⟩,⟨(101422047444480,101478838467214),(101487265127645,101544108441449)⟩⟩
private theorem minor310Cell9Weight41Corner3Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (26261883/200000000 : ℝ)≤minorWeight p (227/200 : ℝ) (227/200 : ℝ) (399/400 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight41Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (227/200:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (399/400:ℚ))
  have h0 : (((26261883/200000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight41Corner3.range
    (RatInterval.point (227/200:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (399/400:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell9Weight41 (p x y z : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(1363/2000:ℚ), (399/400:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (26261883/200000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(392/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(1363/2000:ℚ), (399/400:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell9Weight41Corner0Sound p hp) (minor310Cell9Weight41Corner1Sound p hp) (minor310Cell9Weight41Corner2Sound p hp) (minor310Cell9Weight41Corner3Sound p hp)


private theorem minor310Cell9Weight42First (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (907/2000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(173/100 : ℝ)^p) (907/2000 : ℝ) := by
  let v0 : ℝ := (173/100 : ℝ)
  have h0 : (⟨(173/100:ℚ), (173/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (173/100:ℚ)
  let v2 : ℝ := (907/2000 : ℝ)
  have h2 : (⟨(907/2000:ℚ), (907/2000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (907/2000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(142/125:ℚ), (57/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(517/125:ℚ), (207/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (837580168261/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (907/2000:ℚ) (834935054157,837580168261)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(55784375994447/10000000000000:ℚ), (27953408306511/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (55784375994447,55906816613022)) (right:=powerIntervalFromScaled (173/100:ℚ) (55784375994447,55906816613022)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(55784375994447/10000000000000:ℚ), (56744396781283/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(63371051129691/10000000000000:ℚ), (64688612330663/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(834935054157/10000000000000:ℚ), (837580168261/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (907/2000:ℚ) (834935054157,837580168261)) (right:=powerIntervalFromScaled (907/2000:ℚ) (834935054157,837580168261)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(3453291383993/10000000000000:ℚ), (3467581896601/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(5990346923309/1000000000000:ℚ), (6123532094667/1000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (5990346923309/1000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell9Weight42Second (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((907/2000 : ℝ)^p+(173/100 : ℝ)^p) (907/2000 : ℝ) := by
  let v0 : ℝ := (907/2000 : ℝ)
  have h0 : (⟨(907/2000:ℚ), (907/2000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (907/2000:ℚ)
  let v2 : ℝ := (173/100 : ℝ)
  have h2 : (⟨(173/100:ℚ), (173/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (173/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(142/125:ℚ), (57/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(517/125:ℚ), (207/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(834935054157/10000000000000:ℚ), (837580168261/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (907/2000:ℚ) (834935054157,837580168261)) (right:=powerIntervalFromScaled (907/2000:ℚ) (834935054157,837580168261)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(55784375994447/10000000000000:ℚ), (27953408306511/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (55784375994447,55906816613022)) (right:=powerIntervalFromScaled (173/100:ℚ) (55784375994447,55906816613022)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(14154827762151/2500000000000:ℚ), (56744396781283/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(32159768675607/5000000000000:ℚ), (64688612330663/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(3453291383993/10000000000000:ℚ), (3467581896601/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(60851955454613/10000000000000:ℚ), (6123532094667/1000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (60851955454613/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell9Weight42Data : MinorBoxPowers := ⟨⟨(834935054157,837580168261),(834935054157,837580168261)⟩,⟨(834935054157,837580168261),(834935054157,837580168261)⟩,⟨(55784375994447,55906816613022),(55784375994447,55906816613022)⟩,⟨(1648148062991,1658607428126),(1648148062991,1658607428126)⟩,⟨(189022489773393,189156785980553),(189729482754199,189864452536973)⟩⟩

private theorem minor310Cell9Weight42 (p x y z : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (907/2000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (907/2000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(173/100 : ℝ)^p) : minorWeight p x y z≤(43873283/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(392/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (907/2000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (907/2000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(173/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell9Weight42First p hp y hy)
  have boundY : minorWeight p (907/2000 : ℝ) y (173/100 : ℝ)≤minorWeight p (907/2000 : ℝ) (907/2000 : ℝ) (173/100 : ℝ) := by
    rw [minorWeight_swap p (907/2000 : ℝ) y,minorWeight_swap p (907/2000 : ℝ) (907/2000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(907/2000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell9Weight42Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell9Weight42Data) (by decide +kernel) hp
    (RatInterval.point_contains (907/2000:ℚ)) (RatInterval.point_contains (907/2000:ℚ)) (RatInterval.point_contains (173/100:ℚ))
  have exactUpper : ((minor310Cell9Weight42Data.range (RatInterval.point (907/2000:ℚ)) (RatInterval.point (907/2000:ℚ)) (RatInterval.point (173/100:ℚ))).hi:ℝ)≤
      (((43873283/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell9Weight43First (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (907/2000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (907/2000 : ℝ)
  have h2 : (⟨(907/2000:ℚ), (907/2000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (907/2000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(142/125:ℚ), (57/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(517/125:ℚ), (207/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(55784375994447/10000000000000:ℚ), (26239236095789/2000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (55784375994447,55906816613022)) (right:=powerIntervalFromScaled (227/100:ℚ) (130766677129264,131196180478945)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(55784375994447/10000000000000:ℚ), (131196180478947/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(63371051129691/10000000000000:ℚ), (74781822873/5000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(834935054157/10000000000000:ℚ), (837580168261/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (907/2000:ℚ) (834935054157,837580168261)) (right:=powerIntervalFromScaled (907/2000:ℚ) (834935054157,837580168261)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(3453291383993/10000000000000:ℚ), (3467581896601/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(5990346923309/1000000000000:ℚ), (146110354362007/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (5990346923309/1000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell9Weight43Second (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((907/2000 : ℝ)^p+(0 : ℝ)^p) (173/100 : ℝ)≤0 := by
  let v0 : ℝ := (907/2000 : ℝ)
  have h0 : (⟨(907/2000:ℚ), (907/2000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (907/2000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (173/100 : ℝ)
  have h4 : (⟨(173/100:ℚ), (173/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (173/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(142/125:ℚ), (57/50:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(517/125:ℚ), (207/50:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(834935054157/10000000000000:ℚ), (837580168261/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (907/2000:ℚ) (834935054157,837580168261)) (right:=powerIntervalFromScaled (907/2000:ℚ) (834935054157,837580168261)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(834935054157/10000000000000:ℚ), (837580168263/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(474243110761/5000000000000:ℚ), (47742069591/500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(55784375994447/10000000000000:ℚ), (27953408306511/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (55784375994447,55906816613022)) (right:=powerIntervalFromScaled (173/100:ℚ) (55784375994447,55906816613022)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(28840522389129/1250000000000:ℚ), (28931777597239/1250000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-23050573455639/1000000000000:ℚ), (-57442334430303/2500000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-57442334430303/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell9Weight43Data : MinorBoxPowers := ⟨⟨(834935054157,837580168261),(834935054157,837580168261)⟩,⟨(55784375994447,55906816613022),(55784375994447,55906816613022)⟩,⟨(0,2),(0,2)⟩,⟨(7583517088973,7590880877783),(7583517088973,7590880877783)⟩,⟨(184427491653299,184557425748370),(185112971607851,185243554700362)⟩⟩

private theorem minor310Cell9Weight43 (p x y z : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (907/2000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (907/2000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(205795807/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(392/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (907/2000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell9Weight43First p hp y hy)
  have boundY : minorWeight p (907/2000 : ℝ) y (0 : ℝ)≤minorWeight p (907/2000 : ℝ) (173/100 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (907/2000 : ℝ) y,minorWeight_swap p (907/2000 : ℝ) (173/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(173/100 : ℝ)) (by norm_num : 0≤(907/2000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell9Weight43Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell9Weight43Data) (by decide +kernel) hp
    (RatInterval.point_contains (907/2000:ℚ)) (RatInterval.point_contains (173/100:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell9Weight43Data.range (RatInterval.point (907/2000:ℚ)) (RatInterval.point (173/100:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((205795807/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell9Weight44Corner0 : MinorBoxPowers := ⟨⟨(3762668478413,3767356549980),(3762668478413,3767356549980)⟩,⟨(3762668478413,3767356549980),(3762668478413,3767356549980)⟩,⟨(42687028032886,42766121766556),(42687028032886,42766121766556)⟩,⟨(4917692783869,4929954750682),(4917692783869,4929954750682)⟩,⟨(150712252810964,150811076621661),(151158929328644,151258154192591)⟩⟩
private theorem minor310Cell9Weight44Corner0Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (7478289/250000000 : ℝ)≤minorWeight p (293/400 : ℝ) (293/400 : ℝ) (3177/2000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight44Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (293/400:ℚ))
    (RatInterval.point_contains (293/400:ℚ)) (RatInterval.point_contains (3177/2000:ℚ))
  have h0 : (((7478289/250000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight44Corner0.range
    (RatInterval.point (293/400:ℚ)) (RatInterval.point (293/400:ℚ))
    (RatInterval.point (3177/2000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight44Corner1 : MinorBoxPowers := ⟨⟨(3762668478413,3767356549980),(3762668478413,3767356549980)⟩,⟨(42687028032886,42766121766556),(42687028032886,42766121766556)⟩,⟨(42687028032886,42766121766556),(42687028032886,42766121766556)⟩,⟨(11877989787530,11885189946966),(11877989787530,11885189946966)⟩,⟨(395513760543715,395865380944748),(396729471306242,397082466968409)⟩⟩
private theorem minor310Cell9Weight44Corner1Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (7478289/250000000 : ℝ)≤minorWeight p (293/400 : ℝ) (3177/2000 : ℝ) (3177/2000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight44Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (293/400:ℚ))
    (RatInterval.point_contains (3177/2000:ℚ)) (RatInterval.point_contains (3177/2000:ℚ))
  have h0 : (((7478289/250000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight44Corner1.range
    (RatInterval.point (293/400:ℚ)) (RatInterval.point (3177/2000:ℚ))
    (RatInterval.point (3177/2000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight44Corner2 : MinorBoxPowers := ⟨⟨(42687028032886,42766121766556),(42687028032886,42766121766556)⟩,⟨(3762668478413,3767356549980),(3762668478413,3767356549980)⟩,⟨(42687028032886,42766121766556),(42687028032886,42766121766556)⟩,⟨(11877989787530,11885189946966),(11877989787530,11885189946966)⟩,⟨(395513760543715,395865380944748),(396729471306242,397082466968409)⟩⟩
private theorem minor310Cell9Weight44Corner2Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (7478289/250000000 : ℝ)≤minorWeight p (3177/2000 : ℝ) (293/400 : ℝ) (3177/2000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight44Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (3177/2000:ℚ))
    (RatInterval.point_contains (293/400:ℚ)) (RatInterval.point_contains (3177/2000:ℚ))
  have h0 : (((7478289/250000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight44Corner2.range
    (RatInterval.point (3177/2000:ℚ)) (RatInterval.point (293/400:ℚ))
    (RatInterval.point (3177/2000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight44Corner3 : MinorBoxPowers := ⟨⟨(42687028032886,42766121766556),(42687028032886,42766121766556)⟩,⟨(42687028032886,42766121766556),(42687028032886,42766121766556)⟩,⟨(42687028032886,42766121766556),(42687028032886,42766121766556)⟩,⟨(28618242667079,28724392979311),(28618242667079,28724392979311)⟩,⟨(727283729172841,728037449186276),(729550581786835,730307200217721)⟩⟩
private theorem minor310Cell9Weight44Corner3Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (7478289/250000000 : ℝ)≤minorWeight p (3177/2000 : ℝ) (3177/2000 : ℝ) (3177/2000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight44Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (3177/2000:ℚ))
    (RatInterval.point_contains (3177/2000:ℚ)) (RatInterval.point_contains (3177/2000:ℚ))
  have h0 : (((7478289/250000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight44Corner3.range
    (RatInterval.point (3177/2000:ℚ)) (RatInterval.point (3177/2000:ℚ))
    (RatInterval.point (3177/2000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell9Weight44 (p x y z : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(293/400:ℚ), (3177/2000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(293/400:ℚ), (3177/2000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(293/400:ℚ), (3177/2000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (7478289/250000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(392/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(293/400:ℚ), (3177/2000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell9Weight44Corner0Sound p hp) (minor310Cell9Weight44Corner1Sound p hp) (minor310Cell9Weight44Corner2Sound p hp) (minor310Cell9Weight44Corner3Sound p hp)


private def minor310Cell9Weight45Corner0 : MinorBoxPowers := ⟨⟨(2775352479014,2779887986272),(2775352479014,2779887986272)⟩,⟨(6003097910335,6007001647247),(6003097910335,6007001647247)⟩,⟨(15500597077037,15509265073948),(15500597077037,15509265073948)⟩,⟨(5217111893009,5229035911204),(5217111893009,5229035911204)⟩,⟨(44424399404876,44440409420025),(44477034260771,44493075975283)⟩⟩
private theorem minor310Cell9Weight45Corner0Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (950022083/10000000000 : ℝ)≤minorWeight p (3989/6000 : ℝ) (17/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight45Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (3989/6000:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((950022083/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight45Corner0.range
    (RatInterval.point (3989/6000:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight45Corner1 : MinorBoxPowers := ⟨⟨(2775352479014,2779887986272),(2775352479014,2779887986272)⟩,⟨(15500597077037,15509265073948),(15500597077037,15509265073948)⟩,⟨(15500597077037,15509265073948),(15500597077037,15509265073948)⟩,⟨(7363564816242,7371476263974),(7363564816242,7371476263974)⟩,⟨(77386811735354,77425083984543),(77471072501524,77509406803808)⟩⟩
private theorem minor310Cell9Weight45Corner1Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (950022083/10000000000 : ℝ)≤minorWeight p (3989/6000 : ℝ) (23/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight45Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (3989/6000:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((950022083/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight45Corner1.range
    (RatInterval.point (3989/6000:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight45Corner2 : MinorBoxPowers := ⟨⟨(10451024497137,10451612582684),(10451024497137,10451612582684)⟩,⟨(6003097910335,6007001647247),(6003097910335,6007001647247)⟩,⟨(15500597077037,15509265073948),(15500597077037,15509265073948)⟩,⟨(8443105461328,8448120522672),(8443105461328,8448120522672)⟩,⟨(70499352892062,70532630254300),(70548168679691,70581480889259)⟩⟩
private theorem minor310Cell9Weight45Corner2Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (950022083/10000000000 : ℝ)≤minorWeight p (1217/1200 : ℝ) (17/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight45Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (1217/1200:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((950022083/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight45Corner2.range
    (RatInterval.point (1217/1200:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight45Corner3 : MinorBoxPowers := ⟨⟨(10451024497137,10451612582684),(10451024497137,10451612582684)⟩,⟨(15500597077037,15509265073948),(15500597077037,15509265073948)⟩,⟨(15500597077037,15509265073948),(15500597077037,15509265073948)⟩,⟨(11909484074228,11916814434857),(11909484074228,11916814434857)⟩,⟨(109187629338364,109250716271279),(109267012027876,109330164026367)⟩⟩
private theorem minor310Cell9Weight45Corner3Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (950022083/10000000000 : ℝ)≤minorWeight p (1217/1200 : ℝ) (23/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight45Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (1217/1200:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((950022083/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight45Corner3.range
    (RatInterval.point (1217/1200:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell9Weight45 (p x y z : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(3989/6000:ℚ), (1217/1200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (950022083/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(392/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell9Weight45Corner0Sound p hp) (minor310Cell9Weight45Corner1Sound p hp) (minor310Cell9Weight45Corner2Sound p hp) (minor310Cell9Weight45Corner3Sound p hp)


private def minor310Cell9Weight46Corner0 : MinorBoxPowers := ⟨⟨(6003097910335,6007001647247),(6003097910335,6007001647247)⟩,⟨(6003097910335,6007001647247),(6003097910335,6007001647247)⟩,⟨(10451024497137,10451612582684),(10451024497137,10451612582684)⟩,⟨(6903592537653,6912574090832),(6903592537653,6912574090832)⟩,⟨(38964800649066,38977608055014),(38989292450592,39002113828606)⟩⟩
private theorem minor310Cell9Weight46Corner0Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (1256508681/10000000000 : ℝ)≤minorWeight p (17/20 : ℝ) (17/20 : ℝ) (1217/1200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight46Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (17/20:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (1217/1200:ℚ))
  have h0 : (((1256508681/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight46Corner0.range
    (RatInterval.point (17/20:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (1217/1200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight46Corner1 : MinorBoxPowers := ⟨⟨(6003097910335,6007001647247),(6003097910335,6007001647247)⟩,⟨(15500597077037,15509265073948),(15500597077037,15509265073948)⟩,⟨(10451024497137,10451612582684),(10451024497137,10451612582684)⟩,⟨(9743906620836,9744793629040),(9743906620836,9744793629040)⟩,⟨(70499352892062,70532630254300),(70548168679691,70581480889259)⟩⟩
private theorem minor310Cell9Weight46Corner1Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (1256508681/10000000000 : ℝ)≤minorWeight p (17/20 : ℝ) (23/20 : ℝ) (1217/1200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight46Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (17/20:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (1217/1200:ℚ))
  have h0 : (((1256508681/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight46Corner1.range
    (RatInterval.point (17/20:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (1217/1200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight46Corner2 : MinorBoxPowers := ⟨⟨(15500597077037,15509265073948),(15500597077037,15509265073948)⟩,⟨(6003097910335,6007001647247),(6003097910335,6007001647247)⟩,⟨(10451024497137,10451612582684),(10451024497137,10451612582684)⟩,⟨(9743906620836,9744793629040),(9743906620836,9744793629040)⟩,⟨(70499352892062,70532630254300),(70548168679691,70581480889259)⟩⟩
private theorem minor310Cell9Weight46Corner2Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (1256508681/10000000000 : ℝ)≤minorWeight p (23/20 : ℝ) (17/20 : ℝ) (1217/1200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight46Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (23/20:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (1217/1200:ℚ))
  have h0 : (((1256508681/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight46Corner2.range
    (RatInterval.point (23/20:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (1217/1200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight46Corner3 : MinorBoxPowers := ⟨⟨(15500597077037,15509265073948),(15500597077037,15509265073948)⟩,⟨(15500597077037,15509265073948),(15500597077037,15509265073948)⟩,⟨(10451024497137,10451612582684),(10451024497137,10451612582684)⟩,⟨(13737430026032,13752798375304),(13737430026032,13752798375304)⟩,⟨(109187629338364,109250716271279),(109267012027876,109330164026367)⟩⟩
private theorem minor310Cell9Weight46Corner3Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (1256508681/10000000000 : ℝ)≤minorWeight p (23/20 : ℝ) (23/20 : ℝ) (1217/1200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight46Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (23/20:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (1217/1200:ℚ))
  have h0 : (((1256508681/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight46Corner3.range
    (RatInterval.point (23/20:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (1217/1200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell9Weight46 (p x y z : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(3989/6000:ℚ), (1217/1200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1256508681/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(392/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(3989/6000:ℚ), (1217/1200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell9Weight46Corner0Sound p hp) (minor310Cell9Weight46Corner1Sound p hp) (minor310Cell9Weight46Corner2Sound p hp) (minor310Cell9Weight46Corner3Sound p hp)


private theorem minor310Cell9Weight47First (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (2911/6000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(17/10 : ℝ)^p) (2911/6000 : ℝ) := by
  let v0 : ℝ := (17/10 : ℝ)
  have h0 : (⟨(17/10:ℚ), (17/10:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17/10:ℚ)
  let v2 : ℝ := (2911/6000 : ℝ)
  have h2 : (⟨(2911/6000:ℚ), (2911/6000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2911/6000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(142/125:ℚ), (57/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(517/125:ℚ), (207/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (1035032614893/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (2911/6000:ℚ) (1032042539828,1035032614893)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(52806552760537/10000000000000:ℚ), (52918754388067/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (52806552760537,52918754388067)) (right:=powerIntervalFromScaled (17/10:ℚ) (52806552760537,52918754388067)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(52806552760537/10000000000000:ℚ), (674422337537/125000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(5998824393597/1000000000000:ℚ), (492058537467/80000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(258010634957/2500000000000:ℚ), (1035032614893/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2911/6000:ℚ) (1032042539828,1035032614893)) (right:=powerIntervalFromScaled (2911/6000:ℚ) (1032042539828,1035032614893)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(533565993091/1250000000000:ℚ), (2142517512829/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(6962901113789/1250000000000:ℚ), (57238789238647/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (6962901113789/1250000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell9Weight47Second (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((2911/6000 : ℝ)^p+(17/10 : ℝ)^p) (2911/6000 : ℝ) := by
  let v0 : ℝ := (2911/6000 : ℝ)
  have h0 : (⟨(2911/6000:ℚ), (2911/6000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2911/6000:ℚ)
  let v2 : ℝ := (17/10 : ℝ)
  have h2 : (⟨(17/10:ℚ), (17/10:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17/10:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(142/125:ℚ), (57/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(517/125:ℚ), (207/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(258010634957/2500000000000:ℚ), (1035032614893/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2911/6000:ℚ) (1032042539828,1035032614893)) (right:=powerIntervalFromScaled (2911/6000:ℚ) (1032042539828,1035032614893)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(52806552760537/10000000000000:ℚ), (52918754388067/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (52806552760537,52918754388067)) (right:=powerIntervalFromScaled (17/10:ℚ) (52806552760537,52918754388067)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(10767719060073/2000000000000:ℚ), (674422337537/125000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(30580322130607/5000000000000:ℚ), (492058537467/80000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(533565993091/1250000000000:ℚ), (2142517512829/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(14218902308889/2500000000000:ℚ), (57238789238647/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (14218902308889/2500000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell9Weight47Data : MinorBoxPowers := ⟨⟨(1032042539828,1035032614893),(1032042539828,1035032614893)⟩,⟨(1032042539828,1035032614893),(1032042539828,1035032614893)⟩,⟨(52806552760537,52918754388067),(52806552760537,52918754388067)⟩,⟨(1922345199643,1933500327121),(1922345199643,1933500327121)⟩,⟨(174952875942284,175073903827795),(175586817631343,175708437625546)⟩⟩

private theorem minor310Cell9Weight47 (p x y z : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (2911/6000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (2911/6000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(17/10 : ℝ)^p) : minorWeight p x y z≤(110515493/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(392/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (2911/6000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (2911/6000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(17/10 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell9Weight47First p hp y hy)
  have boundY : minorWeight p (2911/6000 : ℝ) y (17/10 : ℝ)≤minorWeight p (2911/6000 : ℝ) (2911/6000 : ℝ) (17/10 : ℝ) := by
    rw [minorWeight_swap p (2911/6000 : ℝ) y,minorWeight_swap p (2911/6000 : ℝ) (2911/6000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(2911/6000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell9Weight47Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell9Weight47Data) (by decide +kernel) hp
    (RatInterval.point_contains (2911/6000:ℚ)) (RatInterval.point_contains (2911/6000:ℚ)) (RatInterval.point_contains (17/10:ℚ))
  have exactUpper : ((minor310Cell9Weight47Data.range (RatInterval.point (2911/6000:ℚ)) (RatInterval.point (2911/6000:ℚ)) (RatInterval.point (17/10:ℚ))).hi:ℝ)≤
      (((110515493/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private theorem minor310Cell9Weight48First (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (2911/6000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (2911/6000 : ℝ)
  have h2 : (⟨(2911/6000:ℚ), (2911/6000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2911/6000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(142/125:ℚ), (57/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(517/125:ℚ), (207/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(52806552760537/10000000000000:ℚ), (136717908227749/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (52806552760537,52918754388067)) (right:=powerIntervalFromScaled (23/10:ℚ) (136263171784508,136717908227749)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(52806552760537/10000000000000:ℚ), (136717908227751/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(5998824393597/1000000000000:ℚ), (155858415379637/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(258010634957/2500000000000:ℚ), (1035032614893/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2911/6000:ℚ) (1032042539828,1035032614893)) (right:=powerIntervalFromScaled (2911/6000:ℚ) (1032042539828,1035032614893)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(533565993091/1250000000000:ℚ), (2142517512829/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(6962901113789/1250000000000:ℚ), (151589887434909/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (6962901113789/1250000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell9Weight48Second (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((2911/6000 : ℝ)^p+(0 : ℝ)^p) (17/10 : ℝ)≤0 := by
  let v0 : ℝ := (2911/6000 : ℝ)
  have h0 : (⟨(2911/6000:ℚ), (2911/6000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2911/6000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (17/10 : ℝ)
  have h4 : (⟨(17/10:ℚ), (17/10:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17/10:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(142/125:ℚ), (57/50:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(517/125:ℚ), (207/50:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(258010634957/2500000000000:ℚ), (1035032614893/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2911/6000:ℚ) (1032042539828,1035032614893)) (right:=powerIntervalFromScaled (2911/6000:ℚ) (1032042539828,1035032614893)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(258010634957/2500000000000:ℚ), (207006522979/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(293100081311/2500000000000:ℚ), (1179937180981/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(52806552760537/10000000000000:ℚ), (52918754388067/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (52806552760537,52918754388067)) (right:=powerIntervalFromScaled (17/10:ℚ) (52806552760537,52918754388067)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(218407902217581/10000000000000:ℚ), (109541821583299/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-108955621420677/5000000000000:ℚ), (-1086139825183/50000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-1086139825183/50000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell9Weight48Data : MinorBoxPowers := ⟨⟨(1032042539828,1035032614893),(1032042539828,1035032614893)⟩,⟨(52806552760537,52918754388067),(52806552760537,52918754388067)⟩,⟨(0,2),(0,2)⟩,⟨(8028371473636,8034560024603),(8028371473636,8034560024603)⟩,⟨(169456434927332,169572352584602),(170066394644580,170182877300292)⟩⟩

private theorem minor310Cell9Weight48 (p x y z : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (2911/6000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (2911/6000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(118534301/2500000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(392/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (2911/6000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell9Weight48First p hp y hy)
  have boundY : minorWeight p (2911/6000 : ℝ) y (0 : ℝ)≤minorWeight p (2911/6000 : ℝ) (17/10 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (2911/6000 : ℝ) y,minorWeight_swap p (2911/6000 : ℝ) (17/10 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(17/10 : ℝ)) (by norm_num : 0≤(2911/6000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell9Weight48Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell9Weight48Data) (by decide +kernel) hp
    (RatInterval.point_contains (2911/6000:ℚ)) (RatInterval.point_contains (17/10:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell9Weight48Data.range (RatInterval.point (2911/6000:ℚ)) (RatInterval.point (17/10:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((118534301/2500000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell9Weight49Corner0 : MinorBoxPowers := ⟨⟨(3060034831622,3064654324078),(3060034831622,3064654324078)⟩,⟨(3060034831622,3064654324078),(3060034831622,3064654324078)⟩,⟨(46744499214147,46836535146540),(46744499214147,46836535146540)⟩,⟨(4232318894958,4245106934111),(4232318894958,4245106934111)⟩,⟨(164334369432289,164445563721771),(164863969642094,164975650538564)⟩⟩
private theorem minor310Cell9Weight49Corner0Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (979497/39062500 : ℝ)≤minorWeight p (823/1200 : ℝ) (823/1200 : ℝ) (9811/6000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight49Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (823/1200:ℚ))
    (RatInterval.point_contains (823/1200:ℚ)) (RatInterval.point_contains (9811/6000:ℚ))
  have h0 : (((979497/39062500:ℚ):ℚ):ℝ)≤(minor310Cell9Weight49Corner0.range
    (RatInterval.point (823/1200:ℚ)) (RatInterval.point (823/1200:ℚ))
    (RatInterval.point (9811/6000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight49Corner1 : MinorBoxPowers := ⟨⟨(3060034831622,3064654324078),(3060034831622,3064654324078)⟩,⟨(46744499214147,46836535146540),(46744499214147,46836535146540)⟩,⟨(46744499214147,46836535146540),(46744499214147,46836535146540)⟩,⟨(11390709551958,11395933348778),(11390709551958,11395933348778)⟩,⟨(452357558075537,452774405314831),(453844774517931,454263352507767)⟩⟩
private theorem minor310Cell9Weight49Corner1Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (979497/39062500 : ℝ)≤minorWeight p (823/1200 : ℝ) (9811/6000 : ℝ) (9811/6000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight49Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (823/1200:ℚ))
    (RatInterval.point_contains (9811/6000:ℚ)) (RatInterval.point_contains (9811/6000:ℚ))
  have h0 : (((979497/39062500:ℚ):ℚ):ℝ)≤(minor310Cell9Weight49Corner1.range
    (RatInterval.point (823/1200:ℚ)) (RatInterval.point (9811/6000:ℚ))
    (RatInterval.point (9811/6000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight49Corner2 : MinorBoxPowers := ⟨⟨(46744499214147,46836535146540),(46744499214147,46836535146540)⟩,⟨(3060034831622,3064654324078),(3060034831622,3064654324078)⟩,⟨(46744499214147,46836535146540),(46744499214147,46836535146540)⟩,⟨(11390709551958,11395933348778),(11390709551958,11395933348778)⟩,⟨(452357558075537,452774405314831),(453844774517931,454263352507767)⟩⟩
private theorem minor310Cell9Weight49Corner2Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (979497/39062500 : ℝ)≤minorWeight p (9811/6000 : ℝ) (823/1200 : ℝ) (9811/6000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight49Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (9811/6000:ℚ))
    (RatInterval.point_contains (823/1200:ℚ)) (RatInterval.point_contains (9811/6000:ℚ))
  have h0 : (((979497/39062500:ℚ):ℚ):ℝ)≤(minor310Cell9Weight49Corner2.range
    (RatInterval.point (9811/6000:ℚ)) (RatInterval.point (823/1200:ℚ))
    (RatInterval.point (9811/6000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight49Corner3 : MinorBoxPowers := ⟨⟨(46744499214147,46836535146540),(46744499214147,46836535146540)⟩,⟨(46744499214147,46836535146540),(46744499214147,46836535146540)⟩,⟨(46744499214147,46836535146540),(46744499214147,46836535146540)⟩,⟨(30564192165468,30684667226856),(30564192165468,30684667226856)⟩,⟨(847223999700266,848133302377001),(850030179886855,850943174275755)⟩⟩
private theorem minor310Cell9Weight49Corner3Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (979497/39062500 : ℝ)≤minorWeight p (9811/6000 : ℝ) (9811/6000 : ℝ) (9811/6000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight49Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (9811/6000:ℚ))
    (RatInterval.point_contains (9811/6000:ℚ)) (RatInterval.point_contains (9811/6000:ℚ))
  have h0 : (((979497/39062500:ℚ):ℚ):ℝ)≤(minor310Cell9Weight49Corner3.range
    (RatInterval.point (9811/6000:ℚ)) (RatInterval.point (9811/6000:ℚ))
    (RatInterval.point (9811/6000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell9Weight49 (p x y z : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(823/1200:ℚ), (9811/6000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(823/1200:ℚ), (9811/6000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(823/1200:ℚ), (9811/6000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (979497/39062500 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(392/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(823/1200:ℚ), (9811/6000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell9Weight49Corner0Sound p hp) (minor310Cell9Weight49Corner1Sound p hp) (minor310Cell9Weight49Corner2Sound p hp) (minor310Cell9Weight49Corner3Sound p hp)


private def minor310Cell9Weight50Corner0 : MinorBoxPowers := ⟨⟨(2562690832375,2567139496190),(2562690832375,2567139496190)⟩,⟨(5676694635758,5680790679819),(5676694635758,5680790679819)⟩,⟨(16143515013597,16153379847074),(16143515013597,16153379847074)⟩,⟨(4966442501120,4978653700065),(4966442501120,4978653700065)⟩,⟨(44744318591543,44760521510196),(44801126198621,44817363428817)⟩⟩
private theorem minor310Cell9Weight50Corner0Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (888595749/10000000000 : ℝ)≤minorWeight p (3889/6000 : ℝ) (167/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight50Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (3889/6000:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((888595749/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight50Corner0.range
    (RatInterval.point (3889/6000:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight50Corner1 : MinorBoxPowers := ⟨⟨(2562690832375,2567139496190),(2562690832375,2567139496190)⟩,⟨(16143515013597,16153379847074),(16143515013597,16153379847074)⟩,⟨(16143515013597,16153379847074),(16143515013597,16153379847074)⟩,⟨(7259962620790,7268124101771),(7259962620790,7268124101771)⟩,⟨(81564921298745,81606296725294),(81660076465380,81701523178916)⟩⟩
private theorem minor310Cell9Weight50Corner1Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (888595749/10000000000 : ℝ)≤minorWeight p (3889/6000 : ℝ) (233/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight50Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (3889/6000:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((888595749/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight50Corner1.range
    (RatInterval.point (3889/6000:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight50Corner2 : MinorBoxPowers := ⟨⟨(10999146598376,11000482747477),(10999146598376,11000482747477)⟩,⟨(5676694635758,5680790679819),(5676694635758,5680790679819)⟩,⟨(16143515013597,16153379847074),(16143515013597,16153379847074)⟩,⟨(8428638336325,8433695553048),(8428638336325,8433695553048)⟩,⟨(73735703354008,73771308419666),(73793489411922,73829136356167)⟩⟩
private theorem minor310Cell9Weight50Corner2Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (888595749/10000000000 : ℝ)≤minorWeight p (1237/1200 : ℝ) (167/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight50Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (1237/1200:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((888595749/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight50Corner2.range
    (RatInterval.point (1237/1200:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight50Corner3 : MinorBoxPowers := ⟨⟨(10999146598376,11000482747477),(10999146598376,11000482747477)⟩,⟨(16143515013597,16153379847074),(16143515013597,16153379847074)⟩,⟨(16143515013597,16153379847074),(16143515013597,16153379847074)⟩,⟨(12311992279217,12321012324634),(12311992279217,12321012324634)⟩,⟨(117430516553452,117500432416577),(117526607251659,117596603567274)⟩⟩
private theorem minor310Cell9Weight50Corner3Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (888595749/10000000000 : ℝ)≤minorWeight p (1237/1200 : ℝ) (233/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight50Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (1237/1200:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((888595749/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight50Corner3.range
    (RatInterval.point (1237/1200:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell9Weight50 (p x y z : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(3889/6000:ℚ), (1237/1200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (888595749/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(392/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell9Weight50Corner0Sound p hp) (minor310Cell9Weight50Corner1Sound p hp) (minor310Cell9Weight50Corner2Sound p hp) (minor310Cell9Weight50Corner3Sound p hp)


private def minor310Cell9Weight51Corner0 : MinorBoxPowers := ⟨⟨(5676694635758,5680790679819),(5676694635758,5680790679819)⟩,⟨(5676694635758,5680790679819),(5676694635758,5680790679819)⟩,⟨(10999146598376,11000482747477),(10999146598376,11000482747477)⟩,⟨(6628956423187,6638526180000),(6628956423187,6638526180000)⟩,⟨(38659935606718,38672569405717),(38687643868000,38700293421665)⟩⟩
private theorem minor310Cell9Weight51Corner0Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (120308891/1000000000 : ℝ)≤minorWeight p (167/200 : ℝ) (167/200 : ℝ) (1237/1200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight51Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (167/200:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (1237/1200:ℚ))
  have h0 : (((120308891/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight51Corner0.range
    (RatInterval.point (167/200:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (1237/1200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight51Corner1 : MinorBoxPowers := ⟨⟨(5676694635758,5680790679819),(5676694635758,5680790679819)⟩,⟨(16143515013597,16153379847074),(16143515013597,16153379847074)⟩,⟨(10999146598376,11000482747477),(10999146598376,11000482747477)⟩,⟨(9690231153654,9691301109869),(9690231153654,9691301109869)⟩,⟨(73735703354008,73771308419666),(73793489411922,73829136356167)⟩⟩
private theorem minor310Cell9Weight51Corner1Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (120308891/1000000000 : ℝ)≤minorWeight p (167/200 : ℝ) (233/200 : ℝ) (1237/1200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight51Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (167/200:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (1237/1200:ℚ))
  have h0 : (((120308891/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight51Corner1.range
    (RatInterval.point (167/200:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (1237/1200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight51Corner2 : MinorBoxPowers := ⟨⟨(16143515013597,16153379847074),(16143515013597,16153379847074)⟩,⟨(5676694635758,5680790679819),(5676694635758,5680790679819)⟩,⟨(10999146598376,11000482747477),(10999146598376,11000482747477)⟩,⟨(9690231153654,9691301109869),(9690231153654,9691301109869)⟩,⟨(73735703354008,73771308419666),(73793489411922,73829136356167)⟩⟩
private theorem minor310Cell9Weight51Corner2Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (120308891/1000000000 : ℝ)≤minorWeight p (233/200 : ℝ) (167/200 : ℝ) (1237/1200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight51Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (233/200:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (1237/1200:ℚ))
  have h0 : (((120308891/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight51Corner2.range
    (RatInterval.point (233/200:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (1237/1200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight51Corner3 : MinorBoxPowers := ⟨⟨(16143515013597,16153379847074),(16143515013597,16153379847074)⟩,⟨(16143515013597,16153379847074),(16143515013597,16153379847074)⟩,⟨(10999146598376,11000482747477),(10999146598376,11000482747477)⟩,⟨(14147916970652,14165213016457),(14147916970652,14165213016457)⟩,⟨(117430516553452,117500432416577),(117526607251659,117596603567274)⟩⟩
private theorem minor310Cell9Weight51Corner3Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (120308891/1000000000 : ℝ)≤minorWeight p (233/200 : ℝ) (233/200 : ℝ) (1237/1200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight51Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (233/200:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (1237/1200:ℚ))
  have h0 : (((120308891/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight51Corner3.range
    (RatInterval.point (233/200:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (1237/1200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell9Weight51 (p x y z : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(3889/6000:ℚ), (1237/1200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (120308891/1000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(392/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(3889/6000:ℚ), (1237/1200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell9Weight51Corner0Sound p hp) (minor310Cell9Weight51Corner1Sound p hp) (minor310Cell9Weight51Corner2Sound p hp) (minor310Cell9Weight51Corner3Sound p hp)


private theorem minor310Cell9Weight52First (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (3101/6000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(167/100 : ℝ)^p) (3101/6000 : ℝ) := by
  let v0 : ℝ := (167/100 : ℝ)
  have h0 : (⟨(167/100:ℚ), (167/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (167/100:ℚ)
  let v2 : ℝ := (3101/6000 : ℝ)
  have h2 : (⟨(3101/6000:ℚ), (3101/6000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3101/6000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(142/125:ℚ), (57/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(517/125:ℚ), (207/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (1262022848449/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (3101/6000:ℚ) (1258695326799,1262022848449)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(49938886381513/10000000000000:ℚ), (50041430883301/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (49938886381513,50041430883301)) (right:=powerIntervalFromScaled (167/100:ℚ) (49938886381513,50041430883301)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(49938886381513/10000000000000:ℚ), (205213814927/40000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(28365287464699/5000000000000:ℚ), (11697187450839/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(1258695326799/10000000000000:ℚ), (1262022848449/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3101/6000:ℚ) (1258695326799,1262022848449)) (right:=powerIntervalFromScaled (3101/6000:ℚ) (1258695326799,1262022848449)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(130149096791/250000000000:ℚ), (5224774592579/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(51505800336819/10000000000000:ℚ), (10655994676511/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (51505800336819/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell9Weight52Second (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((3101/6000 : ℝ)^p+(167/100 : ℝ)^p) (3101/6000 : ℝ) := by
  let v0 : ℝ := (3101/6000 : ℝ)
  have h0 : (⟨(3101/6000:ℚ), (3101/6000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3101/6000:ℚ)
  let v2 : ℝ := (167/100 : ℝ)
  have h2 : (⟨(167/100:ℚ), (167/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (167/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(142/125:ℚ), (57/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(517/125:ℚ), (207/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(1258695326799/10000000000000:ℚ), (1262022848449/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3101/6000:ℚ) (1258695326799,1262022848449)) (right:=powerIntervalFromScaled (3101/6000:ℚ) (1258695326799,1262022848449)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(49938886381513/10000000000000:ℚ), (50041430883301/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (49938886381513,50041430883301)) (right:=powerIntervalFromScaled (167/100:ℚ) (49938886381513,50041430883301)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(6399697713539/1250000000000:ℚ), (205213814927/40000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(29080226410321/5000000000000:ℚ), (11697187450839/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(130149096791/250000000000:ℚ), (5224774592579/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(52935678228063/10000000000000:ℚ), (10655994676511/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (52935678228063/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell9Weight52Data : MinorBoxPowers := ⟨⟨(1258695326799,1262022848449),(1258695326799,1262022848449)⟩,⟨(1258695326799,1262022848449),(1258695326799,1262022848449)⟩,⟨(49938886381513,50041430883301),(49938886381513,50041430883301)⟩,⟨(2220440684294,2232196238786),(2220440684294,2232196238786)⟩,⟨(162206284304593,162315527443460),(162774349401853,162884112718380)⟩⟩

private theorem minor310Cell9Weight52 (p x y z : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (3101/6000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (3101/6000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(167/100 : ℝ)^p) : minorWeight p x y z≤(137614659/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(392/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (3101/6000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (3101/6000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(167/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell9Weight52First p hp y hy)
  have boundY : minorWeight p (3101/6000 : ℝ) y (167/100 : ℝ)≤minorWeight p (3101/6000 : ℝ) (3101/6000 : ℝ) (167/100 : ℝ) := by
    rw [minorWeight_swap p (3101/6000 : ℝ) y,minorWeight_swap p (3101/6000 : ℝ) (3101/6000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(3101/6000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell9Weight52Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell9Weight52Data) (by decide +kernel) hp
    (RatInterval.point_contains (3101/6000:ℚ)) (RatInterval.point_contains (3101/6000:ℚ)) (RatInterval.point_contains (167/100:ℚ))
  have exactUpper : ((minor310Cell9Weight52Data.range (RatInterval.point (3101/6000:ℚ)) (RatInterval.point (3101/6000:ℚ)) (RatInterval.point (167/100:ℚ))).hi:ℝ)≤
      (((137614659/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell9Weight53First (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (3101/6000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (3101/6000 : ℝ)
  have h2 : (⟨(3101/6000:ℚ), (3101/6000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3101/6000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(142/125:ℚ), (57/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(517/125:ℚ), (207/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(49938886381513/10000000000000:ℚ), (4449872973047/312500000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (49938886381513,50041430883301)) (right:=powerIntervalFromScaled (233/100:ℚ) (141914956473669,142395935137504)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(49938886381513/10000000000000:ℚ), (71197967568753/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(28365287464699/5000000000000:ℚ), (162331366056757/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(1258695326799/10000000000000:ℚ), (1262022848449/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3101/6000:ℚ) (1258695326799,1262022848449)) (right:=powerIntervalFromScaled (3101/6000:ℚ) (1258695326799,1262022848449)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(130149096791/250000000000:ℚ), (5224774592579/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(51505800336819/10000000000000:ℚ), (157125402185117/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (51505800336819/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell9Weight53Second (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((3101/6000 : ℝ)^p+(0 : ℝ)^p) (167/100 : ℝ)≤0 := by
  let v0 : ℝ := (3101/6000 : ℝ)
  have h0 : (⟨(3101/6000:ℚ), (3101/6000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3101/6000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (167/100 : ℝ)
  have h4 : (⟨(167/100:ℚ), (167/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (167/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(142/125:ℚ), (57/50:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(517/125:ℚ), (207/50:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(1258695326799/10000000000000:ℚ), (1262022848449/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3101/6000:ℚ) (1258695326799,1262022848449)) (right:=powerIntervalFromScaled (3101/6000:ℚ) (1258695326799,1262022848449)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(1258695326799/10000000000000:ℚ), (1262022848451/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(1429877891243/10000000000000:ℚ), (287741209447/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(49938886381513/10000000000000:ℚ), (50041430883301/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (49938886381513,50041430883301)) (right:=powerIntervalFromScaled (167/100:ℚ) (49938886381513,50041430883301)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(206547234073937/10000000000000:ℚ), (207171523856867/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-25717705745703/1250000000000:ℚ), (-102554264013351/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-102554264013351/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell9Weight53Data : MinorBoxPowers := ⟨⟨(1258695326799,1262022848449),(1258695326799,1262022848449)⟩,⟨(49938886381513,50041430883301),(49938886381513,50041430883301)⟩,⟨(0,2),(0,2)⟩,⟨(8455053601377,8460033781951),(8455053601377,8460033781951)⟩,⟨(155716691811192,155820026994490),(156258408180432,156362234062882)⟩⟩

private theorem minor310Cell9Weight53 (p x y z : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (3101/6000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (3101/6000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(543296527/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(392/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (3101/6000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell9Weight53First p hp y hy)
  have boundY : minorWeight p (3101/6000 : ℝ) y (0 : ℝ)≤minorWeight p (3101/6000 : ℝ) (167/100 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (3101/6000 : ℝ) y,minorWeight_swap p (3101/6000 : ℝ) (167/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(167/100 : ℝ)) (by norm_num : 0≤(3101/6000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell9Weight53Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell9Weight53Data) (by decide +kernel) hp
    (RatInterval.point_contains (3101/6000:ℚ)) (RatInterval.point_contains (167/100:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell9Weight53Data.range (RatInterval.point (3101/6000:ℚ)) (RatInterval.point (167/100:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((543296527/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell9Weight54Corner0 : MinorBoxPowers := ⟨⟨(2452609071213,2457004057860),(2452609071213,2457004057860)⟩,⟨(2452609071213,2457004057860),(2452609071213,2457004057860)⟩,⟨(51057006625104,51163292078077),(51057006625104,51163292078077)⟩,⟨(3604127853430,3617056359982),(3604127853430,3617056359982)⟩,⟨(180843550936872,180970101921494),(181469146928045,181596287224586)⟩⟩
private theorem minor310Cell9Weight54Corner0Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (198469247/10000000000 : ℝ)≤minorWeight p (767/1200 : ℝ) (767/1200 : ℝ) (10091/6000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight54Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (767/1200:ℚ))
    (RatInterval.point_contains (767/1200:ℚ)) (RatInterval.point_contains (10091/6000:ℚ))
  have h0 : (((198469247/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight54Corner0.range
    (RatInterval.point (767/1200:ℚ)) (RatInterval.point (767/1200:ℚ))
    (RatInterval.point (10091/6000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight54Corner1 : MinorBoxPowers := ⟨⟨(2452609071213,2457004057860),(2452609071213,2457004057860)⟩,⟨(51057006625104,51163292078077),(51057006625104,51163292078077)⟩,⟨(51057006625104,51163292078077),(51057006625104,51163292078077)⟩,⟨(10855931035415,10859070782920),(10855931035415,10859070782920)⟩,⟨(517278694003200,517772144183279),(519084325145529,519579935256569)⟩⟩
private theorem minor310Cell9Weight54Corner1Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (198469247/10000000000 : ℝ)≤minorWeight p (767/1200 : ℝ) (10091/6000 : ℝ) (10091/6000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight54Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (767/1200:ℚ))
    (RatInterval.point_contains (10091/6000:ℚ)) (RatInterval.point_contains (10091/6000:ℚ))
  have h0 : (((198469247/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight54Corner1.range
    (RatInterval.point (767/1200:ℚ)) (RatInterval.point (10091/6000:ℚ))
    (RatInterval.point (10091/6000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight54Corner2 : MinorBoxPowers := ⟨⟨(51057006625104,51163292078077),(51057006625104,51163292078077)⟩,⟨(2452609071213,2457004057860),(2452609071213,2457004057860)⟩,⟨(51057006625104,51163292078077),(51057006625104,51163292078077)⟩,⟨(10855931035415,10859070782920),(10855931035415,10859070782920)⟩,⟨(517278694003200,517772144183279),(519084325145529,519579935256569)⟩⟩
private theorem minor310Cell9Weight54Corner2Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (198469247/10000000000 : ℝ)≤minorWeight p (10091/6000 : ℝ) (767/1200 : ℝ) (10091/6000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight54Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (10091/6000:ℚ))
    (RatInterval.point_contains (767/1200:ℚ)) (RatInterval.point_contains (10091/6000:ℚ))
  have h0 : (((198469247/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight54Corner2.range
    (RatInterval.point (10091/6000:ℚ)) (RatInterval.point (767/1200:ℚ))
    (RatInterval.point (10091/6000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight54Corner3 : MinorBoxPowers := ⟨⟨(51057006625104,51163292078077),(51057006625104,51163292078077)⟩,⟨(51057006625104,51163292078077),(51057006625104,51163292078077)⟩,⟨(51057006625104,51163292078077),(51057006625104,51163292078077)⟩,⟨(32582085241918,32717878794496),(32582085241918,32717878794496)⟩,⟨(982713664997709,983803650652727),(986155202732150,987249839564902)⟩⟩
private theorem minor310Cell9Weight54Corner3Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (198469247/10000000000 : ℝ)≤minorWeight p (10091/6000 : ℝ) (10091/6000 : ℝ) (10091/6000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight54Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (10091/6000:ℚ))
    (RatInterval.point_contains (10091/6000:ℚ)) (RatInterval.point_contains (10091/6000:ℚ))
  have h0 : (((198469247/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight54Corner3.range
    (RatInterval.point (10091/6000:ℚ)) (RatInterval.point (10091/6000:ℚ))
    (RatInterval.point (10091/6000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell9Weight54 (p x y z : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(767/1200:ℚ), (10091/6000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(767/1200:ℚ), (10091/6000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(767/1200:ℚ), (10091/6000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (198469247/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(392/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(767/1200:ℚ), (10091/6000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell9Weight54Corner0Sound p hp) (minor310Cell9Weight54Corner1Sound p hp) (minor310Cell9Weight54Corner2Sound p hp) (minor310Cell9Weight54Corner3Sound p hp)


private def minor310Cell9Weight55Corner0 : MinorBoxPowers := ⟨⟨(2361415091097,2365760852088),(2361415091097,2365760852088)⟩,⟨(5362601143853,5366859686781),(5362601143853,5366859686781)⟩,⟨(16804359924571,16815489065022),(16804359924571,16815489065022)⟩,⟨(4722515763999,4734963848017),(4722515763999,4734963848017)⟩,⟨(45194018972415,45210493983671),(45255160090094,45271672178758)⟩⟩
private theorem minor310Cell9Weight55Corner0Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (829848221/10000000000 : ℝ)≤minorWeight p (1263/2000 : ℝ) (41/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight55Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (1263/2000:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((829848221/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight55Corner0.range
    (RatInterval.point (1263/2000:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight55Corner1 : MinorBoxPowers := ⟨⟨(2361415091097,2365760852088),(2361415091097,2365760852088)⟩,⟨(16804359924571,16815489065022),(16804359924571,16815489065022)⟩,⟨(16804359924571,16815489065022),(16804359924571,16815489065022)⟩,⟨(7151071377302,7159490076390),(7151071377302,7159490076390)⟩,⟨(86021436214207,86066178598659),(86128420739090,86173244649912)⟩⟩
private theorem minor310Cell9Weight55Corner1Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (829848221/10000000000 : ℝ)≤minorWeight p (1263/2000 : ℝ) (59/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight55Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (1263/2000:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((829848221/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight55Corner1.range
    (RatInterval.point (1263/2000:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight55Corner2 : MinorBoxPowers := ⟨⟨(11566528791138,11568676033015),(11566528791138,11568676033015)⟩,⟨(5362601143853,5366859686781),(5362601143853,5366859686781)⟩,⟨(16804359924571,16815489065022),(16804359924571,16815489065022)⟩,⟨(8408594082192,8413709561747),(8408594082192,8413709561747)⟩,⟨(77221042500559,77259192735242),(77288534846601,77326734748675)⟩⟩
private theorem minor310Cell9Weight55Corner2Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (829848221/10000000000 : ℝ)≤minorWeight p (419/400 : ℝ) (41/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight55Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (419/400:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((829848221/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight55Corner2.range
    (RatInterval.point (419/400:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight55Corner3 : MinorBoxPowers := ⟨⟨(11566528791138,11568676033015),(11566528791138,11568676033015)⟩,⟨(16804359924571,16815489065022),(16804359924571,16815489065022)⟩,⟨(16804359924571,16815489065022),(16804359924571,16815489065022)⟩,⟨(12721928201875,12732716939330),(12721928201875,12732716939330)⟩,⟨(126173461852593,126250773757611),(126288075101044,126365484958342)⟩⟩
private theorem minor310Cell9Weight55Corner3Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (829848221/10000000000 : ℝ)≤minorWeight p (419/400 : ℝ) (59/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight55Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (419/400:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((829848221/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight55Corner3.range
    (RatInterval.point (419/400:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell9Weight55 (p x y z : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(1263/2000:ℚ), (419/400:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (829848221/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(392/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell9Weight55Corner0Sound p hp) (minor310Cell9Weight55Corner1Sound p hp) (minor310Cell9Weight55Corner2Sound p hp) (minor310Cell9Weight55Corner3Sound p hp)


private def minor310Cell9Weight56Corner0 : MinorBoxPowers := ⟨⟨(5362601143853,5366859686781),(5362601143853,5366859686781)⟩,⟨(5362601143853,5366859686781),(5362601143853,5366859686781)⟩,⟨(11566528791138,11568676033015),(11566528791138,11568676033015)⟩,⟨(6360563364185,6370669462487),(6360563364185,6370669462487)⟩,⟨(38483303831709,38495837312486),(38514258926110,38526809973729)⟩⟩
private theorem minor310Cell9Weight56Corner0Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (1152623453/10000000000 : ℝ)≤minorWeight p (41/50 : ℝ) (41/50 : ℝ) (419/400 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight56Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (41/50:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (419/400:ℚ))
  have h0 : (((1152623453/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight56Corner0.range
    (RatInterval.point (41/50:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (419/400:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight56Corner1 : MinorBoxPowers := ⟨⟨(5362601143853,5366859686781),(5362601143853,5366859686781)⟩,⟨(16804359924571,16815489065022),(16804359924571,16815489065022)⟩,⟨(11566528791138,11568676033015),(11566528791138,11568676033015)⟩,⟨(9631485608557,9632754601863),(9631485608557,9632754601863)⟩,⟨(77221042500559,77259192735242),(77288534846601,77326734748675)⟩⟩
private theorem minor310Cell9Weight56Corner1Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (1152623453/10000000000 : ℝ)≤minorWeight p (41/50 : ℝ) (59/50 : ℝ) (419/400 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight56Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (41/50:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (419/400:ℚ))
  have h0 : (((1152623453/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight56Corner1.range
    (RatInterval.point (41/50:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (419/400:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight56Corner2 : MinorBoxPowers := ⟨⟨(16804359924571,16815489065022),(16804359924571,16815489065022)⟩,⟨(5362601143853,5366859686781),(5362601143853,5366859686781)⟩,⟨(11566528791138,11568676033015),(11566528791138,11568676033015)⟩,⟨(9631485608557,9632754601863),(9631485608557,9632754601863)⟩,⟨(77221042500559,77259192735242),(77288534846601,77326734748675)⟩⟩
private theorem minor310Cell9Weight56Corner2Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (1152623453/10000000000 : ℝ)≤minorWeight p (59/50 : ℝ) (41/50 : ℝ) (419/400 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight56Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (59/50:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (419/400:ℚ))
  have h0 : (((1152623453/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight56Corner2.range
    (RatInterval.point (59/50:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (419/400:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight56Corner3 : MinorBoxPowers := ⟨⟨(16804359924571,16815489065022),(16804359924571,16815489065022)⟩,⟨(16804359924571,16815489065022),(16804359924571,16815489065022)⟩,⟨(11566528791138,11568676033015),(11566528791138,11568676033015)⟩,⟨(14565182162733,14584480920385),(14565182162733,14584480920385)⟩,⟨(126173461852593,126250773757611),(126288075101044,126365484958342)⟩⟩
private theorem minor310Cell9Weight56Corner3Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (1152623453/10000000000 : ℝ)≤minorWeight p (59/50 : ℝ) (59/50 : ℝ) (419/400 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight56Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (59/50:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (419/400:ℚ))
  have h0 : (((1152623453/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight56Corner3.range
    (RatInterval.point (59/50:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (419/400:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell9Weight56 (p x y z : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(1263/2000:ℚ), (419/400:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1152623453/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(392/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(1263/2000:ℚ), (419/400:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell9Weight56Corner0Sound p hp) (minor310Cell9Weight56Corner1Sound p hp) (minor310Cell9Weight56Corner2Sound p hp) (minor310Cell9Weight56Corner3Sound p hp)


private theorem minor310Cell9Weight57First (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (1097/2000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(41/25 : ℝ)^p) (1097/2000 : ℝ) := by
  let v0 : ℝ := (41/25 : ℝ)
  have h0 : (⟨(41/25:ℚ), (41/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/25:ℚ)
  let v2 : ℝ := (1097/2000 : ℝ)
  have h2 : (⟨(1097/2000:ℚ), (1097/2000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1097/2000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(142/125:ℚ), (57/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(517/125:ℚ), (207/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (304150064807/2000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (1097/2000:ℚ) (1517101452659,1520750324035)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(23589585607841/5000000000000:ℚ), (23636310539279/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (47179171215682,47272621078558)) (right:=powerIntervalFromScaled (41/25:ℚ) (47179171215682,47272621078558)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(23589585607841/5000000000000:ℚ), (48793371402593/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(26797769250507/5000000000000:ℚ), (55624443398957/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(1517101452659/10000000000000:ℚ), (304150064807/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1097/2000:ℚ) (1517101452659,1520750324035)) (right:=powerIntervalFromScaled (1097/2000:ℚ) (1517101452659,1520750324035)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(6274731608197/10000000000000:ℚ), (1259181268301/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(47299632159509/10000000000000:ℚ), (1233742794769/250000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (47299632159509/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell9Weight57Second (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((1097/2000 : ℝ)^p+(41/25 : ℝ)^p) (1097/2000 : ℝ) := by
  let v0 : ℝ := (1097/2000 : ℝ)
  have h0 : (⟨(1097/2000:ℚ), (1097/2000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1097/2000:ℚ)
  let v2 : ℝ := (41/25 : ℝ)
  have h2 : (⟨(41/25:ℚ), (41/25:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/25:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(142/125:ℚ), (57/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(517/125:ℚ), (207/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(1517101452659/10000000000000:ℚ), (304150064807/2000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1097/2000:ℚ) (1517101452659,1520750324035)) (right:=powerIntervalFromScaled (1097/2000:ℚ) (1517101452659,1520750324035)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(23589585607841/5000000000000:ℚ), (23636310539279/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (47179171215682,47272621078558)) (right:=powerIntervalFromScaled (41/25:ℚ) (47179171215682,47272621078558)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(48696272668341/10000000000000:ℚ), (48793371402593/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(11063793150247/2000000000000:ℚ), (55624443398957/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(6274731608197/10000000000000:ℚ), (1259181268301/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(4902305940973/1000000000000:ℚ), (1233742794769/250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (4902305940973/1000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell9Weight57Data : MinorBoxPowers := ⟨⟨(1517101452659,1520750324035),(1517101452659,1520750324035)⟩,⟨(1517101452659,1520750324035),(1517101452659,1520750324035)⟩,⟨(47179171215682,47272621078558),(47179171215682,47272621078558)⟩,⟨(2542861583763,2555108270431),(2542861583763,2555108270431)⟩,⟨(150717344804882,150816173185677),(151226059752558,151325344917885)⟩⟩

private theorem minor310Cell9Weight57 (p x y z : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (1097/2000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (1097/2000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(41/25 : ℝ)^p) : minorWeight p x y z≤(16952981/1000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(392/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (1097/2000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (1097/2000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(41/25 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell9Weight57First p hp y hy)
  have boundY : minorWeight p (1097/2000 : ℝ) y (41/25 : ℝ)≤minorWeight p (1097/2000 : ℝ) (1097/2000 : ℝ) (41/25 : ℝ) := by
    rw [minorWeight_swap p (1097/2000 : ℝ) y,minorWeight_swap p (1097/2000 : ℝ) (1097/2000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(1097/2000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell9Weight57Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell9Weight57Data) (by decide +kernel) hp
    (RatInterval.point_contains (1097/2000:ℚ)) (RatInterval.point_contains (1097/2000:ℚ)) (RatInterval.point_contains (41/25:ℚ))
  have exactUpper : ((minor310Cell9Weight57Data.range (RatInterval.point (1097/2000:ℚ)) (RatInterval.point (1097/2000:ℚ)) (RatInterval.point (41/25:ℚ))).hi:ℝ)≤
      (((16952981/1000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell9Weight58First (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (1097/2000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (1097/2000 : ℝ)
  have h2 : (⟨(1097/2000:ℚ), (1097/2000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1097/2000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(142/125:ℚ), (57/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(517/125:ℚ), (207/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(23589585607841/5000000000000:ℚ), (148232587413711/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (47179171215682,47272621078558)) (right:=powerIntervalFromScaled (59/25:ℚ) (147724334214373,148232587413711)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(23589585607841/5000000000000:ℚ), (148232587413713/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(26797769250507/5000000000000:ℚ), (168985149651633/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(1517101452659/10000000000000:ℚ), (304150064807/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1097/2000:ℚ) (1517101452659,1520750324035)) (right:=powerIntervalFromScaled (1097/2000:ℚ) (1517101452659,1520750324035)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(6274731608197/10000000000000:ℚ), (1259181268301/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(47299632159509/10000000000000:ℚ), (40677604510859/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (47299632159509/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell9Weight58Second (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((1097/2000 : ℝ)^p+(0 : ℝ)^p) (41/25 : ℝ)≤0 := by
  let v0 : ℝ := (1097/2000 : ℝ)
  have h0 : (⟨(1097/2000:ℚ), (1097/2000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1097/2000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (41/25 : ℝ)
  have h4 : (⟨(41/25:ℚ), (41/25:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/25:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(142/125:ℚ), (57/50:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(517/125:ℚ), (207/50:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(1517101452659/10000000000000:ℚ), (304150064807/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1097/2000:ℚ) (1517101452659,1520750324035)) (right:=powerIntervalFromScaled (1097/2000:ℚ) (1517101452659,1520750324035)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(1517101452659/10000000000000:ℚ), (1520750324037/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(86171362511/500000000000:ℚ), (1733655369403/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(23589585607841/5000000000000:ℚ), (23636310539279/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (47179171215682,47272621078558)) (right:=powerIntervalFromScaled (41/25:ℚ) (47179171215682,47272621078558)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(9756652607403/500000000000:ℚ), (195708651265231/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-193985224015011/10000000000000:ℚ), (-193399396778657/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-193399396778657/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell9Weight58Data : MinorBoxPowers := ⟨⟨(1517101452659,1520750324035),(1517101452659,1520750324035)⟩,⟨(47179171215682,47272621078558),(47179171215682,47272621078558)⟩,⟨(0,2),(0,2)⟩,⟨(8863053016556,8866807199423),(8863053016556,8866807199423)⟩,⟨(143141145823444,143233221328330),(143621295275801,143713795925473)⟩⟩

private theorem minor310Cell9Weight58 (p x y z : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (1097/2000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (1097/2000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(123889007/2000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(392/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (1097/2000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell9Weight58First p hp y hy)
  have boundY : minorWeight p (1097/2000 : ℝ) y (0 : ℝ)≤minorWeight p (1097/2000 : ℝ) (41/25 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (1097/2000 : ℝ) y,minorWeight_swap p (1097/2000 : ℝ) (41/25 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(41/25 : ℝ)) (by norm_num : 0≤(1097/2000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell9Weight58Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell9Weight58Data) (by decide +kernel) hp
    (RatInterval.point_contains (1097/2000:ℚ)) (RatInterval.point_contains (41/25:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell9Weight58Data.range (RatInterval.point (1097/2000:ℚ)) (RatInterval.point (41/25:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((123889007/2000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell9Weight59Corner0 : MinorBoxPowers := ⟨⟨(1933042638608,1937093930195),(1933042638608,1937093930195)⟩,⟨(1933042638608,1937093930195),(1933042638608,1937093930195)⟩,⟨(55632834497316,55754749045554),(55632834497316,55754749045554)⟩,⟨(3032001757334,3044724079055),(3032001757334,3044724079055)⟩,⟨(200467790181241,200613067699623),(201204774851030,201350764992316)⟩⟩
private theorem minor310Cell9Weight59Corner0Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (37645769/2500000000 : ℝ)≤minorWeight p (237/400 : ℝ) (237/400 : ℝ) (3457/2000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight59Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (237/400:ℚ))
    (RatInterval.point_contains (237/400:ℚ)) (RatInterval.point_contains (3457/2000:ℚ))
  have h0 : (((37645769/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight59Corner0.range
    (RatInterval.point (237/400:ℚ)) (RatInterval.point (237/400:ℚ))
    (RatInterval.point (3457/2000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight59Corner1 : MinorBoxPowers := ⟨⟨(1933042638608,1937093930195),(1933042638608,1937093930195)⟩,⟨(55632834497316,55754749045554),(55632834497316,55754749045554)⟩,⟨(55632834497316,55754749045554),(55632834497316,55754749045554)⟩,⟨(10274634721382,10275614950801),(10274634721382,10275614950801)⟩,⟨(591066814289477,591649716771491),(593244324942769,593829902502684)⟩⟩
private theorem minor310Cell9Weight59Corner1Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (37645769/2500000000 : ℝ)≤minorWeight p (237/400 : ℝ) (3457/2000 : ℝ) (3457/2000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight59Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (237/400:ℚ))
    (RatInterval.point_contains (3457/2000:ℚ)) (RatInterval.point_contains (3457/2000:ℚ))
  have h0 : (((37645769/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight59Corner1.range
    (RatInterval.point (237/400:ℚ)) (RatInterval.point (3457/2000:ℚ))
    (RatInterval.point (3457/2000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight59Corner2 : MinorBoxPowers := ⟨⟨(55632834497316,55754749045554),(55632834497316,55754749045554)⟩,⟨(1933042638608,1937093930195),(1933042638608,1937093930195)⟩,⟨(55632834497316,55754749045554),(55632834497316,55754749045554)⟩,⟨(10274634721382,10275614950801),(10274634721382,10275614950801)⟩,⟨(591066814289477,591649716771491),(593244324942769,593829902502684)⟩⟩
private theorem minor310Cell9Weight59Corner2Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (37645769/2500000000 : ℝ)≤minorWeight p (3457/2000 : ℝ) (237/400 : ℝ) (3457/2000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight59Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (3457/2000:ℚ))
    (RatInterval.point_contains (237/400:ℚ)) (RatInterval.point_contains (3457/2000:ℚ))
  have h0 : (((37645769/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight59Corner2.range
    (RatInterval.point (3457/2000:ℚ)) (RatInterval.point (237/400:ℚ))
    (RatInterval.point (3457/2000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell9Weight59Corner3 : MinorBoxPowers := ⟨⟨(55632834497316,55754749045554),(55632834497316,55754749045554)⟩,⟨(55632834497316,55754749045554),(55632834497316,55754749045554)⟩,⟨(55632834497316,55754749045554),(55632834497316,55754749045554)⟩,⟨(34672474719179,34824604689515),(34672474719179,34824604689515)⟩,⟨(1135251917191032,1136550717868670),(1139437345039924,1140741948470316)⟩⟩
private theorem minor310Cell9Weight59Corner3Sound (p : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p) :
    (37645769/2500000000 : ℝ)≤minorWeight p (3457/2000 : ℝ) (3457/2000 : ℝ) (3457/2000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell9Weight59Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (3457/2000:ℚ))
    (RatInterval.point_contains (3457/2000:ℚ)) (RatInterval.point_contains (3457/2000:ℚ))
  have h0 : (((37645769/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell9Weight59Corner3.range
    (RatInterval.point (3457/2000:ℚ)) (RatInterval.point (3457/2000:ℚ))
    (RatInterval.point (3457/2000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell9Weight59 (p x y z : ℝ) (hp : (⟨(392/125:ℚ), (157/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(237/400:ℚ), (3457/2000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(237/400:ℚ), (3457/2000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(237/400:ℚ), (3457/2000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (37645769/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(392/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(237/400:ℚ), (3457/2000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell9Weight59Corner0Sound p hp) (minor310Cell9Weight59Corner1Sound p hp) (minor310Cell9Weight59Corner2Sound p hp) (minor310Cell9Weight59Corner3Sound p hp)


end HlawkaSchatten.MiddlePrimal

end

theorem solution : (∀ (p x y z : ℝ) (hp : (((392/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((157/50 : ℚ) : ℝ)))
    (hx : (((4889/6000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((1037/1200 : ℚ) : ℝ))) (hy : (((197/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((203/200 : ℚ) : ℝ))) (hz : (((197/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((203/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1592510043/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((392/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((157/50 : ℚ) : ℝ)))
    (hx : (((197/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((203/200 : ℚ) : ℝ))) (hy : (((197/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((203/200 : ℚ) : ℝ))) (hz : (((4889/6000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((1037/1200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (29889899/156250000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((392/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((157/50 : ℚ) : ℝ)))
    (hx : (((29/240 : ℚ) : ℝ) ≤ x ∧ x ≤ ((1201/6000 : ℚ) : ℝ))) (hy : (((29/240 : ℚ) : ℝ) ≤ y ∧ y ≤ ((1201/6000 : ℚ) : ℝ))) (hz : (((197/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((203/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(197/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(7231391/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((392/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((157/50 : ℚ) : ℝ)))
    (hx : (((29/240 : ℚ) : ℝ) ≤ x ∧ x ≤ ((1201/6000 : ℚ) : ℝ))) (hy : (((197/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((203/100 : ℚ) : ℝ))) (hz : (((29/240 : ℚ) : ℝ) ≤ z ∧ z ≤ ((1201/6000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(29/240 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(48614651/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((392/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((157/50 : ℚ) : ℝ)))
    (hx : (((1327/1200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((7291/6000 : ℚ) : ℝ))) (hy : (((1327/1200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((7291/6000 : ℚ) : ℝ))) (hz : (((1327/1200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((7291/6000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (877247833/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((392/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((157/50 : ℚ) : ℝ)))
    (hx : (((4789/6000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((1057/1200 : ℚ) : ℝ))) (hy : (((97/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((103/100 : ℚ) : ℝ))) (hz : (((97/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((103/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (758557073/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((392/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((157/50 : ℚ) : ℝ)))
    (hx : (((97/100 : ℚ) : ℝ) ≤ x ∧ x ≤ ((103/100 : ℚ) : ℝ))) (hy : (((97/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((103/100 : ℚ) : ℝ))) (hz : (((4789/6000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((1057/1200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1820469703/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((392/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((157/50 : ℚ) : ℝ)))
    (hx : (((107/1200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((1391/6000 : ℚ) : ℝ))) (hy : (((107/1200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((1391/6000 : ℚ) : ℝ))) (hz : (((97/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((103/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(97/50 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(1092787/1000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((392/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((157/50 : ℚ) : ℝ)))
    (hx : (((107/1200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((1391/6000 : ℚ) : ℝ))) (hy : (((97/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((103/50 : ℚ) : ℝ))) (hz : (((107/1200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((1391/6000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(107/1200 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(24465181/2000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((392/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((157/50 : ℚ) : ℝ)))
    (hx : (((1271/1200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((7571/6000 : ℚ) : ℝ))) (hy : (((1271/1200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((7571/6000 : ℚ) : ℝ))) (hz : (((1271/1200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((7571/6000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (195809131/2500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((392/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((157/50 : ℚ) : ℝ)))
    (hx : (((1563/2000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((359/400 : ℚ) : ℝ))) (hy : (((191/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((209/200 : ℚ) : ℝ))) (hz : (((191/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((209/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1441652129/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((392/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((157/50 : ℚ) : ℝ)))
    (hx : (((191/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((209/200 : ℚ) : ℝ))) (hy : (((191/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((209/200 : ℚ) : ℝ))) (hz : (((1563/2000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((359/400 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1733778017/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((392/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((157/50 : ℚ) : ℝ)))
    (hx : (((23/400 : ℚ) : ℝ) ≤ x ∧ x ≤ ((527/2000 : ℚ) : ℝ))) (hy : (((23/400 : ℚ) : ℝ) ≤ y ∧ y ≤ ((527/2000 : ℚ) : ℝ))) (hz : (((191/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((209/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(191/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(15830639/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((392/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((157/50 : ℚ) : ℝ)))
    (hx : (((23/400 : ℚ) : ℝ) ≤ x ∧ x ≤ ((527/2000 : ℚ) : ℝ))) (hy : (((191/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((209/100 : ℚ) : ℝ))) (hz : (((23/400 : ℚ) : ℝ) ≤ z ∧ z ≤ ((527/2000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(23/400 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(37681269/2500000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((392/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((157/50 : ℚ) : ℝ)))
    (hx : (((81/80 : ℚ) : ℝ) ≤ x ∧ x ≤ ((2617/2000 : ℚ) : ℝ))) (hy : (((81/80 : ℚ) : ℝ) ≤ y ∧ y ≤ ((2617/2000 : ℚ) : ℝ))) (hz : (((81/80 : ℚ) : ℝ) ≤ z ∧ z ≤ ((2617/2000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (351092513/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((392/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((157/50 : ℚ) : ℝ)))
    (hx : (((4589/6000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((1097/1200 : ℚ) : ℝ))) (hy : (((47/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((53/50 : ℚ) : ℝ))) (hz : (((47/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((53/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (273336507/2000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((392/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((157/50 : ℚ) : ℝ)))
    (hx : (((47/50 : ℚ) : ℝ) ≤ x ∧ x ≤ ((53/50 : ℚ) : ℝ))) (hy : (((47/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((53/50 : ℚ) : ℝ))) (hz : (((4589/6000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((1097/1200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (413109313/2500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((392/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((157/50 : ℚ) : ℝ)))
    (hx : (((31/1200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((1771/6000 : ℚ) : ℝ))) (hy : (((31/1200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((1771/6000 : ℚ) : ℝ))) (hz : (((47/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((53/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(47/25 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(554899/250000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((392/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((157/50 : ℚ) : ℝ)))
    (hx : (((31/1200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((1771/6000 : ℚ) : ℝ))) (hy : (((47/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((53/25 : ℚ) : ℝ))) (hz : (((31/1200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((1771/6000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(31/1200 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(182766207/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((392/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((157/50 : ℚ) : ℝ)))
    (hx : (((1159/1200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((8131/6000 : ℚ) : ℝ))) (hy : (((1159/1200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((8131/6000 : ℚ) : ℝ))) (hz : (((1159/1200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((8131/6000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (78991957/1250000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((392/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((157/50 : ℚ) : ℝ)))
    (hx : (((4489/6000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((1117/1200 : ℚ) : ℝ))) (hy : (((37/40 : ℚ) : ℝ) ≤ y ∧ y ≤ ((43/40 : ℚ) : ℝ))) (hz : (((37/40 : ℚ) : ℝ) ≤ z ∧ z ≤ ((43/40 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1292695809/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((392/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((157/50 : ℚ) : ℝ)))
    (hx : (((37/40 : ℚ) : ℝ) ≤ x ∧ x ≤ ((43/40 : ℚ) : ℝ))) (hy : (((37/40 : ℚ) : ℝ) ≤ y ∧ y ≤ ((43/40 : ℚ) : ℝ))) (hz : (((4489/6000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((1117/1200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (788022739/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((392/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((157/50 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((1961/6000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((1961/6000 : ℚ) : ℝ))) (hz : (((37/20 : ℚ) : ℝ) ≤ z ∧ z ≤ ((43/20 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(37/20 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(3031903/1000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((392/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((157/50 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((1961/6000 : ℚ) : ℝ))) (hy : (((37/20 : ℚ) : ℝ) ≤ y ∧ y ≤ ((43/20 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((1961/6000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(27352893/1250000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((392/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((157/50 : ℚ) : ℝ)))
    (hx : (((1103/1200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((8411/6000 : ℚ) : ℝ))) (hy : (((1103/1200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((8411/6000 : ℚ) : ℝ))) (hz : (((1103/1200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((8411/6000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (17702571/312500000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((392/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((157/50 : ℚ) : ℝ)))
    (hx : (((1463/2000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((379/400 : ℚ) : ℝ))) (hy : (((91/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((109/100 : ℚ) : ℝ))) (hz : (((91/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((109/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1220114117/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((392/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((157/50 : ℚ) : ℝ)))
    (hx : (((91/100 : ℚ) : ℝ) ≤ x ∧ x ≤ ((109/100 : ℚ) : ℝ))) (hy : (((91/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((109/100 : ℚ) : ℝ))) (hz : (((1463/2000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((379/400 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (60169443/400000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((392/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((157/50 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((717/2000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((717/2000 : ℚ) : ℝ))) (hz : (((91/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((109/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(91/50 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(1621459/400000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((392/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((157/50 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((717/2000 : ℚ) : ℝ))) (hy : (((91/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((109/50 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((717/2000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(129649987/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((392/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((157/50 : ℚ) : ℝ)))
    (hx : (((349/400 : ℚ) : ℝ) ≤ x ∧ x ≤ ((2897/2000 : ℚ) : ℝ))) (hy : (((349/400 : ℚ) : ℝ) ≤ y ∧ y ≤ ((2897/2000 : ℚ) : ℝ))) (hz : (((349/400 : ℚ) : ℝ) ≤ z ∧ z ≤ ((2897/2000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (488481309/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((392/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((157/50 : ℚ) : ℝ)))
    (hx : (((4289/6000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((1157/1200 : ℚ) : ℝ))) (hy : (((179/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((221/200 : ℚ) : ℝ))) (hz : (((179/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((221/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (114929301/1000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((392/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((157/50 : ℚ) : ℝ)))
    (hx : (((179/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((221/200 : ℚ) : ℝ))) (hy : (((179/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((221/200 : ℚ) : ℝ))) (hz : (((4289/6000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((1157/1200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1436674207/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((392/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((157/50 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((2341/6000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((2341/6000 : ℚ) : ℝ))) (hz : (((179/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((221/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(179/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(53227347/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((392/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((157/50 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((2341/6000 : ℚ) : ℝ))) (hy : (((179/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((221/100 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((2341/6000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(152311473/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((392/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((157/50 : ℚ) : ℝ)))
    (hx : (((991/1200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((8971/6000 : ℚ) : ℝ))) (hy : (((991/1200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((8971/6000 : ℚ) : ℝ))) (hz : (((991/1200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((8971/6000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (417745971/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((392/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((157/50 : ℚ) : ℝ)))
    (hx : (((4189/6000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((1177/1200 : ℚ) : ℝ))) (hy : (((22/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((28/25 : ℚ) : ℝ))) (hz : (((22/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((28/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (54026227/500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((392/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((157/50 : ℚ) : ℝ)))
    (hx : (((22/25 : ℚ) : ℝ) ≤ x ∧ x ≤ ((28/25 : ℚ) : ℝ))) (hy : (((22/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((28/25 : ℚ) : ℝ))) (hz : (((4189/6000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((1177/1200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (686526839/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((392/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((157/50 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((2531/6000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((2531/6000 : ℚ) : ℝ))) (hz : (((44/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((56/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(44/25 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(34405913/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((392/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((157/50 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((2531/6000 : ℚ) : ℝ))) (hy : (((44/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((56/25 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((2531/6000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(88809/2500000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((392/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((157/50 : ℚ) : ℝ)))
    (hx : (((187/240 : ℚ) : ℝ) ≤ x ∧ x ≤ ((9251/6000 : ℚ) : ℝ))) (hy : (((187/240 : ℚ) : ℝ) ≤ y ∧ y ≤ ((9251/6000 : ℚ) : ℝ))) (hz : (((187/240 : ℚ) : ℝ) ≤ z ∧ z ≤ ((9251/6000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (177330589/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((392/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((157/50 : ℚ) : ℝ)))
    (hx : (((1363/2000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((399/400 : ℚ) : ℝ))) (hy : (((173/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((227/200 : ℚ) : ℝ))) (hz : (((173/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((227/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (126755181/1250000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((392/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((157/50 : ℚ) : ℝ)))
    (hx : (((173/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((227/200 : ℚ) : ℝ))) (hy : (((173/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((227/200 : ℚ) : ℝ))) (hz : (((1363/2000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((399/400 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (26261883/200000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((392/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((157/50 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((907/2000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((907/2000 : ℚ) : ℝ))) (hz : (((173/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((227/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(173/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(43873283/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((392/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((157/50 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((907/2000 : ℚ) : ℝ))) (hy : (((173/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((227/100 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((907/2000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(205795807/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((392/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((157/50 : ℚ) : ℝ)))
    (hx : (((293/400 : ℚ) : ℝ) ≤ x ∧ x ≤ ((3177/2000 : ℚ) : ℝ))) (hy : (((293/400 : ℚ) : ℝ) ≤ y ∧ y ≤ ((3177/2000 : ℚ) : ℝ))) (hz : (((293/400 : ℚ) : ℝ) ≤ z ∧ z ≤ ((3177/2000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (7478289/250000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((392/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((157/50 : ℚ) : ℝ)))
    (hx : (((3989/6000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((1217/1200 : ℚ) : ℝ))) (hy : (((17/20 : ℚ) : ℝ) ≤ y ∧ y ≤ ((23/20 : ℚ) : ℝ))) (hz : (((17/20 : ℚ) : ℝ) ≤ z ∧ z ≤ ((23/20 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (950022083/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((392/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((157/50 : ℚ) : ℝ)))
    (hx : (((17/20 : ℚ) : ℝ) ≤ x ∧ x ≤ ((23/20 : ℚ) : ℝ))) (hy : (((17/20 : ℚ) : ℝ) ≤ y ∧ y ≤ ((23/20 : ℚ) : ℝ))) (hz : (((3989/6000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((1217/1200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1256508681/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((392/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((157/50 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((2911/6000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((2911/6000 : ℚ) : ℝ))) (hz : (((17/10 : ℚ) : ℝ) ≤ z ∧ z ≤ ((23/10 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(17/10 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(110515493/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((392/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((157/50 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((2911/6000 : ℚ) : ℝ))) (hy : (((17/10 : ℚ) : ℝ) ≤ y ∧ y ≤ ((23/10 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((2911/6000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(118534301/2500000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((392/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((157/50 : ℚ) : ℝ)))
    (hx : (((823/1200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((9811/6000 : ℚ) : ℝ))) (hy : (((823/1200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((9811/6000 : ℚ) : ℝ))) (hz : (((823/1200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((9811/6000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (979497/39062500 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((392/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((157/50 : ℚ) : ℝ)))
    (hx : (((3889/6000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((1237/1200 : ℚ) : ℝ))) (hy : (((167/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((233/200 : ℚ) : ℝ))) (hz : (((167/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((233/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (888595749/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((392/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((157/50 : ℚ) : ℝ)))
    (hx : (((167/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((233/200 : ℚ) : ℝ))) (hy : (((167/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((233/200 : ℚ) : ℝ))) (hz : (((3889/6000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((1237/1200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (120308891/1000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((392/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((157/50 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((3101/6000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((3101/6000 : ℚ) : ℝ))) (hz : (((167/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((233/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(167/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(137614659/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((392/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((157/50 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((3101/6000 : ℚ) : ℝ))) (hy : (((167/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((233/100 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((3101/6000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(543296527/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((392/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((157/50 : ℚ) : ℝ)))
    (hx : (((767/1200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((10091/6000 : ℚ) : ℝ))) (hy : (((767/1200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((10091/6000 : ℚ) : ℝ))) (hz : (((767/1200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((10091/6000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (198469247/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((392/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((157/50 : ℚ) : ℝ)))
    (hx : (((1263/2000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((419/400 : ℚ) : ℝ))) (hy : (((41/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((59/50 : ℚ) : ℝ))) (hz : (((41/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((59/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (829848221/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((392/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((157/50 : ℚ) : ℝ)))
    (hx : (((41/50 : ℚ) : ℝ) ≤ x ∧ x ≤ ((59/50 : ℚ) : ℝ))) (hy : (((41/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((59/50 : ℚ) : ℝ))) (hz : (((1263/2000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((419/400 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1152623453/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((392/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((157/50 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((1097/2000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((1097/2000 : ℚ) : ℝ))) (hz : (((41/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((59/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(41/25 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(16952981/1000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((392/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((157/50 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((1097/2000 : ℚ) : ℝ))) (hy : (((41/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((59/25 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((1097/2000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(123889007/2000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((392/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((157/50 : ℚ) : ℝ)))
    (hx : (((237/400 : ℚ) : ℝ) ≤ x ∧ x ≤ ((3457/2000 : ℚ) : ℝ))) (hy : (((237/400 : ℚ) : ℝ) ≤ y ∧ y ≤ ((3457/2000 : ℚ) : ℝ))) (hz : (((237/400 : ℚ) : ℝ) ≤ z ∧ z ≤ ((3457/2000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (37645769/2500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) := by
  exact ⟨HlawkaSchatten.MiddlePrimal.minor310Cell9Weight0,
    HlawkaSchatten.MiddlePrimal.minor310Cell9Weight1,
    HlawkaSchatten.MiddlePrimal.minor310Cell9Weight2,
    HlawkaSchatten.MiddlePrimal.minor310Cell9Weight3,
    HlawkaSchatten.MiddlePrimal.minor310Cell9Weight4,
    HlawkaSchatten.MiddlePrimal.minor310Cell9Weight5,
    HlawkaSchatten.MiddlePrimal.minor310Cell9Weight6,
    HlawkaSchatten.MiddlePrimal.minor310Cell9Weight7,
    HlawkaSchatten.MiddlePrimal.minor310Cell9Weight8,
    HlawkaSchatten.MiddlePrimal.minor310Cell9Weight9,
    HlawkaSchatten.MiddlePrimal.minor310Cell9Weight10,
    HlawkaSchatten.MiddlePrimal.minor310Cell9Weight11,
    HlawkaSchatten.MiddlePrimal.minor310Cell9Weight12,
    HlawkaSchatten.MiddlePrimal.minor310Cell9Weight13,
    HlawkaSchatten.MiddlePrimal.minor310Cell9Weight14,
    HlawkaSchatten.MiddlePrimal.minor310Cell9Weight15,
    HlawkaSchatten.MiddlePrimal.minor310Cell9Weight16,
    HlawkaSchatten.MiddlePrimal.minor310Cell9Weight17,
    HlawkaSchatten.MiddlePrimal.minor310Cell9Weight18,
    HlawkaSchatten.MiddlePrimal.minor310Cell9Weight19,
    HlawkaSchatten.MiddlePrimal.minor310Cell9Weight20,
    HlawkaSchatten.MiddlePrimal.minor310Cell9Weight21,
    HlawkaSchatten.MiddlePrimal.minor310Cell9Weight22,
    HlawkaSchatten.MiddlePrimal.minor310Cell9Weight23,
    HlawkaSchatten.MiddlePrimal.minor310Cell9Weight24,
    HlawkaSchatten.MiddlePrimal.minor310Cell9Weight25,
    HlawkaSchatten.MiddlePrimal.minor310Cell9Weight26,
    HlawkaSchatten.MiddlePrimal.minor310Cell9Weight27,
    HlawkaSchatten.MiddlePrimal.minor310Cell9Weight28,
    HlawkaSchatten.MiddlePrimal.minor310Cell9Weight29,
    HlawkaSchatten.MiddlePrimal.minor310Cell9Weight30,
    HlawkaSchatten.MiddlePrimal.minor310Cell9Weight31,
    HlawkaSchatten.MiddlePrimal.minor310Cell9Weight32,
    HlawkaSchatten.MiddlePrimal.minor310Cell9Weight33,
    HlawkaSchatten.MiddlePrimal.minor310Cell9Weight34,
    HlawkaSchatten.MiddlePrimal.minor310Cell9Weight35,
    HlawkaSchatten.MiddlePrimal.minor310Cell9Weight36,
    HlawkaSchatten.MiddlePrimal.minor310Cell9Weight37,
    HlawkaSchatten.MiddlePrimal.minor310Cell9Weight38,
    HlawkaSchatten.MiddlePrimal.minor310Cell9Weight39,
    HlawkaSchatten.MiddlePrimal.minor310Cell9Weight40,
    HlawkaSchatten.MiddlePrimal.minor310Cell9Weight41,
    HlawkaSchatten.MiddlePrimal.minor310Cell9Weight42,
    HlawkaSchatten.MiddlePrimal.minor310Cell9Weight43,
    HlawkaSchatten.MiddlePrimal.minor310Cell9Weight44,
    HlawkaSchatten.MiddlePrimal.minor310Cell9Weight45,
    HlawkaSchatten.MiddlePrimal.minor310Cell9Weight46,
    HlawkaSchatten.MiddlePrimal.minor310Cell9Weight47,
    HlawkaSchatten.MiddlePrimal.minor310Cell9Weight48,
    HlawkaSchatten.MiddlePrimal.minor310Cell9Weight49,
    HlawkaSchatten.MiddlePrimal.minor310Cell9Weight50,
    HlawkaSchatten.MiddlePrimal.minor310Cell9Weight51,
    HlawkaSchatten.MiddlePrimal.minor310Cell9Weight52,
    HlawkaSchatten.MiddlePrimal.minor310Cell9Weight53,
    HlawkaSchatten.MiddlePrimal.minor310Cell9Weight54,
    HlawkaSchatten.MiddlePrimal.minor310Cell9Weight55,
    HlawkaSchatten.MiddlePrimal.minor310Cell9Weight56,
    HlawkaSchatten.MiddlePrimal.minor310Cell9Weight57,
    HlawkaSchatten.MiddlePrimal.minor310Cell9Weight58,
    HlawkaSchatten.MiddlePrimal.minor310Cell9Weight59⟩

#print axioms solution
