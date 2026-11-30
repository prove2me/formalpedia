-- Prove2me | solution 1 for Hlawka310.movingContactCell24Minors
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-30T08:09:43.714617+00:00
-- url     : https://prove2.me/submissions/373eb89f-611a-45aa-8984-6389e90c9530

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

private def minor310Cell24Weight0Corner0 : MinorBoxPowers := ⟨⟨(4944738320631,4949093220454),(4944738320631,4949093220454)⟩,⟨(9527872515724,9528448536396),(9527872515724,9528448536396)⟩,⟨(10487342969013,10487967555556),(10487342969013,10487967555556)⟩,⟨(7540970105026,7548067843557),(7540970105026,7548067843557)⟩,⟨(46794359425320,46811102963106),(46811932580803,46828686482575)⟩⟩
private theorem minor310Cell24Weight0Corner0Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (391608207/2500000000 : ℝ)≤minorWeight p (7523/9375 : ℝ) (197/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight0Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (7523/9375:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((391608207/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight0Corner0.range
    (RatInterval.point (7523/9375:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight0Corner1 : MinorBoxPowers := ⟨⟨(4944738320631,4949093220454),(4944738320631,4949093220454)⟩,⟨(10487342969013,10487967555556),(10487342969013,10487967555556)⟩,⟨(10487342969013,10487967555556),(10487342969013,10487967555556)⟩,⟨(7817411857422,7823830802973),(7817411857422,7823830802973)⟩,⟨(49869039574438,49887619243465),(49887231756814,49905822423430)⟩⟩
private theorem minor310Cell24Weight0Corner1Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (391608207/2500000000 : ℝ)≤minorWeight p (7523/9375 : ℝ) (203/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight0Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (7523/9375:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((391608207/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight0Corner1.range
    (RatInterval.point (7523/9375:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight0Corner2 : MinorBoxPowers := ⟨⟨(5984924558405,5988766177449),(5984924558405,5988766177449)⟩,⟨(9527872515724,9528448536396),(9527872515724,9528448536396)⟩,⟨(10487342969013,10487967555556),(10487342969013,10487967555556)⟩,⟨(8100661442652,8106351167434),(8100661442652,8106351167434)⟩,⟨(50131323379755,50150061753945),(50147726552499,50166474862670)⟩⟩
private theorem minor310Cell24Weight0Corner2Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (391608207/2500000000 : ℝ)≤minorWeight p (15971/18750 : ℝ) (197/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight0Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (15971/18750:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((391608207/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight0Corner2.range
    (RatInterval.point (15971/18750:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight0Corner3 : MinorBoxPowers := ⟨⟨(5984924558405,5988766177449),(5984924558405,5988766177449)⟩,⟨(10487342969013,10487967555556),(10487342969013,10487967555556)⟩,⟨(10487342969013,10487967555556),(10487342969013,10487967555556)⟩,⟨(8397620721576,8402510586551),(8397620721576,8402510586551)⟩,⟨(53291846031183,53312521364792),(53308824706398,53329510565361)⟩⟩
private theorem minor310Cell24Weight0Corner3Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (391608207/2500000000 : ℝ)≤minorWeight p (15971/18750 : ℝ) (203/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight0Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (15971/18750:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((391608207/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight0Corner3.range
    (RatInterval.point (15971/18750:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell24Weight0 (p x y z : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(7523/9375:ℚ), (15971/18750:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (391608207/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(799/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell24Weight0Corner0Sound p hp) (minor310Cell24Weight0Corner1Sound p hp) (minor310Cell24Weight0Corner2Sound p hp) (minor310Cell24Weight0Corner3Sound p hp)


private def minor310Cell24Weight1Corner0 : MinorBoxPowers := ⟨⟨(9527872515724,9528448536396),(9527872515724,9528448536396)⟩,⟨(9527872515724,9528448536396),(9527872515724,9528448536396)⟩,⟨(5984924558405,5988766177449),(5984924558405,5988766177449)⟩,⟨(9643772422906,9644938513272),(9643772422906,9644938513272)⟩,⟨(47049943259507,47066837681521),(47065774138719,47082677917121)⟩⟩
private theorem minor310Cell24Weight1Corner0Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (1943118001/10000000000 : ℝ)≤minorWeight p (197/200 : ℝ) (197/200 : ℝ) (15971/18750 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight1Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (197/200:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (15971/18750:ℚ))
  have h0 : (((1943118001/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight1Corner0.range
    (RatInterval.point (197/200:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (15971/18750:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight1Corner1 : MinorBoxPowers := ⟨⟨(9527872515724,9528448536396),(9527872515724,9528448536396)⟩,⟨(10487342969013,10487967555556),(10487342969013,10487967555556)⟩,⟨(5984924558405,5988766177449),(5984924558405,5988766177449)⟩,⟨(9997300060752,9997309059342),(9997300060752,9997309059342)⟩,⟨(50131323379755,50150061753945),(50147726552499,50166474862670)⟩⟩
private theorem minor310Cell24Weight1Corner1Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (1943118001/10000000000 : ℝ)≤minorWeight p (197/200 : ℝ) (203/200 : ℝ) (15971/18750 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight1Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (197/200:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (15971/18750:ℚ))
  have h0 : (((1943118001/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight1Corner1.range
    (RatInterval.point (197/200:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (15971/18750:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight1Corner2 : MinorBoxPowers := ⟨⟨(10487342969013,10487967555556),(10487342969013,10487967555556)⟩,⟨(9527872515724,9528448536396),(9527872515724,9528448536396)⟩,⟨(5984924558405,5988766177449),(5984924558405,5988766177449)⟩,⟨(9997300060752,9997309059342),(9997300060752,9997309059342)⟩,⟨(50131323379755,50150061753945),(50147726552499,50166474862670)⟩⟩
private theorem minor310Cell24Weight1Corner2Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (1943118001/10000000000 : ℝ)≤minorWeight p (203/200 : ℝ) (197/200 : ℝ) (15971/18750 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight1Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (203/200:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (15971/18750:ℚ))
  have h0 : (((1943118001/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight1Corner2.range
    (RatInterval.point (203/200:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (15971/18750:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight1Corner3 : MinorBoxPowers := ⟨⟨(10487342969013,10487967555556),(10487342969013,10487967555556)⟩,⟨(10487342969013,10487967555556),(10487342969013,10487967555556)⟩,⟨(5984924558405,5988766177449),(5984924558405,5988766177449)⟩,⟨(10362553197248,10363787543073),(10362553197248,10363787543073)⟩,⟨(53291846031183,53312521364792),(53308824706398,53329510565361)⟩⟩
private theorem minor310Cell24Weight1Corner3Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (1943118001/10000000000 : ℝ)≤minorWeight p (203/200 : ℝ) (203/200 : ℝ) (15971/18750 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight1Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (203/200:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (15971/18750:ℚ))
  have h0 : (((1943118001/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight1Corner3.range
    (RatInterval.point (203/200:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (15971/18750:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell24Weight1 (p x y z : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(7523/9375:ℚ), (15971/18750:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1943118001/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(799/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(7523/9375:ℚ), (15971/18750:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell24Weight1Corner0Sound p hp) (minor310Cell24Weight1Corner1Sound p hp) (minor310Cell24Weight1Corner2Sound p hp) (minor310Cell24Weight1Corner3Sound p hp)


private theorem minor310Cell24Weight2First (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(9991/75000:ℚ), (15941/75000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(197/100 : ℝ)^p) (15941/75000 : ℝ) := by
  let v0 : ℝ := (197/100 : ℝ)
  have h0 : (⟨(197/100:ℚ), (197/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (197/100:ℚ)
  let v2 : ℝ := (15941/75000 : ℝ)
  have h2 : (⟨(15941/75000:ℚ), (15941/75000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (15941/75000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(299/250:ℚ), (6/5:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1049/250:ℚ), (21/5:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(15796200073/10000000000000:ℚ), (70883301561/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (9991/75000:ℚ) (15796200073,15924083094)) (right:=powerIntervalFromScaled (15941/75000:ℚ) (70445580921,70883301561)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(1746401334147/200000000000:ℚ), (2736162871359/312500000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (87320066707350,87557211883488)) (right:=powerIntervalFromScaled (197/100:ℚ) (87320066707350,87557211883488)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(87335862907423/10000000000000:ℚ), (87628095185049/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(104453692037277/10000000000000:ℚ), (105153714222059/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(70445580921/10000000000000:ℚ), (70883301561/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (15941/75000:ℚ) (70445580921,70883301561)) (right:=powerIntervalFromScaled (15941/75000:ℚ) (70445580921,70883301561)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(36948707193/1250000000000:ℚ), (297709866557/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(650974888567/62500000000:ℚ), (20971624912903/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (650974888567/62500000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell24Weight2Second (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((15941/75000 : ℝ)^p+(197/100 : ℝ)^p) (15941/75000 : ℝ) := by
  let v0 : ℝ := (15941/75000 : ℝ)
  have h0 : (⟨(15941/75000:ℚ), (15941/75000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (15941/75000:ℚ)
  let v2 : ℝ := (197/100 : ℝ)
  have h2 : (⟨(197/100:ℚ), (197/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (197/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(299/250:ℚ), (6/5:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1049/250:ℚ), (21/5:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(70445580921/10000000000000:ℚ), (70883301561/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (15941/75000:ℚ) (70445580921,70883301561)) (right:=powerIntervalFromScaled (15941/75000:ℚ) (70445580921,70883301561)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(1746401334147/200000000000:ℚ), (2736162871359/312500000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (87320066707350,87557211883488)) (right:=powerIntervalFromScaled (197/100:ℚ) (87320066707350,87557211883488)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(87390512288271/10000000000000:ℚ), (87628095185049/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(26129763174193/2500000000000:ℚ), (105153714222059/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(36948707193/1250000000000:ℚ), (297709866557/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(20844268566043/2000000000000:ℚ), (20971624912903/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (20844268566043/2000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell24Weight2Data : MinorBoxPowers := ⟨⟨(70445580921,70883301561),(70445580921,70883301561)⟩,⟨(70445580921,70883301561),(70445580921,70883301561)⟩,⟨(87320066707350,87557211883488),(87320066707350,87557211883488)⟩,⟨(243158981786,246190154995),(243158981786,246190154995)⟩,⟨(388099564589672,388428879599319),(389883143639009,390214386851668)⟩⟩

private theorem minor310Cell24Weight2 (p x y z : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(9991/75000:ℚ), (15941/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(9991/75000:ℚ), (15941/75000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(197/100 : ℝ)^p) : minorWeight p x y z≤(158587/250000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(799/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(9991/75000:ℚ), (15941/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(9991/75000:ℚ), (15941/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(197/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell24Weight2First p hp y hy)
  have boundY : minorWeight p (15941/75000 : ℝ) y (197/100 : ℝ)≤minorWeight p (15941/75000 : ℝ) (15941/75000 : ℝ) (197/100 : ℝ) := by
    rw [minorWeight_swap p (15941/75000 : ℝ) y,minorWeight_swap p (15941/75000 : ℝ) (15941/75000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(15941/75000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell24Weight2Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell24Weight2Data) (by decide +kernel) hp
    (RatInterval.point_contains (15941/75000:ℚ)) (RatInterval.point_contains (15941/75000:ℚ)) (RatInterval.point_contains (197/100:ℚ))
  have exactUpper : ((minor310Cell24Weight2Data.range (RatInterval.point (15941/75000:ℚ)) (RatInterval.point (15941/75000:ℚ)) (RatInterval.point (197/100:ℚ))).hi:ℝ)≤
      (((158587/250000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell24Weight3First (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(9991/75000 : ℝ)^p) (15941/75000 : ℝ) := by
  let v0 : ℝ := (9991/75000 : ℝ)
  have h0 : (⟨(9991/75000:ℚ), (9991/75000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (9991/75000:ℚ)
  let v2 : ℝ := (15941/75000 : ℝ)
  have h2 : (⟨(15941/75000:ℚ), (15941/75000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (15941/75000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(299/250:ℚ), (6/5:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1049/250:ℚ), (21/5:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(1746401334147/200000000000:ℚ), (96380088626627/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (87320066707350,87557211883488)) (right:=powerIntervalFromScaled (203/100:ℚ) (96107512586063,96380088626627)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(15796200073/10000000000000:ℚ), (7962041547/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (9991/75000:ℚ) (15796200073,15924083094)) (right:=powerIntervalFromScaled (9991/75000:ℚ) (15796200073,15924083094)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(87335862907423/10000000000000:ℚ), (96396012709721/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(104453692037277/10000000000000:ℚ), (57837607625833/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(70445580921/10000000000000:ℚ), (70883301561/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (15941/75000:ℚ) (70445580921,70883301561)) (right:=powerIntervalFromScaled (15941/75000:ℚ) (70445580921,70883301561)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(36948707193/1250000000000:ℚ), (297709866557/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(650974888567/62500000000:ℚ), (57689812797061/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (650974888567/62500000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell24Weight3Second (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((15941/75000 : ℝ)^p+(9991/75000 : ℝ)^p) (197/100 : ℝ)≤0 := by
  let v0 : ℝ := (15941/75000 : ℝ)
  have h0 : (⟨(15941/75000:ℚ), (15941/75000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (15941/75000:ℚ)
  let v2 : ℝ := (9991/75000 : ℝ)
  have h2 : (⟨(9991/75000:ℚ), (9991/75000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (9991/75000:ℚ)
  let v4 : ℝ := (197/100 : ℝ)
  have h4 : (⟨(197/100:ℚ), (197/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (197/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(299/250:ℚ), (6/5:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1049/250:ℚ), (21/5:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(70445580921/10000000000000:ℚ), (70883301561/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (15941/75000:ℚ) (70445580921,70883301561)) (right:=powerIntervalFromScaled (15941/75000:ℚ) (70445580921,70883301561)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(15796200073/10000000000000:ℚ), (7962041547/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (9991/75000:ℚ) (15796200073,15924083094)) (right:=powerIntervalFromScaled (9991/75000:ℚ) (15796200073,15924083094)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(43120890497/5000000000000:ℚ), (17361476931/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(25786292517/2500000000000:ℚ), (52084430793/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(1746401334147/200000000000:ℚ), (2736162871359/312500000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (87320066707350,87557211883488)) (right:=powerIntervalFromScaled (197/100:ℚ) (87320066707350,87557211883488)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(9159874997601/250000000000:ℚ), (7354805798213/200000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-183818572370291/5000000000000:ℚ), (-183145415521227/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-183145415521227/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell24Weight3Data : MinorBoxPowers := ⟨⟨(70445580921,70883301561),(70445580921,70883301561)⟩,⟨(87320066707350,87557211883488),(87320066707350,87557211883488)⟩,⟨(15796200073,15924083094),(15796200073,15924083094)⟩,⟨(3518071239223,3530343364775),(3518071239223,3530343364775)⟩,⟨(387690526228336,388019399300021),(389471017589291,389801815089556)⟩⟩

private theorem minor310Cell24Weight3 (p x y z : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(9991/75000:ℚ), (15941/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(9991/75000:ℚ), (15941/75000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(9991/75000 : ℝ)^p) : minorWeight p x y z≤(91060863/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(799/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(9991/75000:ℚ), (15941/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(9991/75000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell24Weight3First p hp y hy)
  have boundY : minorWeight p (15941/75000 : ℝ) y (9991/75000 : ℝ)≤minorWeight p (15941/75000 : ℝ) (197/100 : ℝ) (9991/75000 : ℝ) := by
    rw [minorWeight_swap p (15941/75000 : ℝ) y,minorWeight_swap p (15941/75000 : ℝ) (197/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(197/100 : ℝ)) (by norm_num : 0≤(15941/75000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell24Weight3Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell24Weight3Data) (by decide +kernel) hp
    (RatInterval.point_contains (15941/75000:ℚ)) (RatInterval.point_contains (197/100:ℚ)) (RatInterval.point_contains (9991/75000:ℚ))
  have exactUpper : ((minor310Cell24Weight3Data.range (RatInterval.point (15941/75000:ℚ)) (RatInterval.point (197/100:ℚ)) (RatInterval.point (9991/75000:ℚ))).hi:ℝ)≤
      (((91060863/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell24Weight4Corner0 : MinorBoxPowers := ⟨⟨(14291731016027,14298119828272),(14291731016027,14298119828272)⟩,⟨(14291731016027,14298119828272),(14291731016027,14298119828272)⟩,⟨(19255973705768,19271771436387),(19255973705768,19271771436387)⟩,⟨(13063844490378,13075526924728),(13063844490378,13075526924728)⟩,⟨(140240381060145,140326262082362),(140381735967741,140467736359681)⟩⟩
private theorem minor310Cell24Weight4Corner0Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (845340243/10000000000 : ℝ)≤minorWeight p (41933/37500 : ℝ) (41933/37500 : ℝ) (46033/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight4Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (41933/37500:ℚ))
    (RatInterval.point_contains (41933/37500:ℚ)) (RatInterval.point_contains (46033/37500:ℚ))
  have h0 : (((845340243/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight4Corner0.range
    (RatInterval.point (41933/37500:ℚ)) (RatInterval.point (41933/37500:ℚ))
    (RatInterval.point (46033/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight4Corner1 : MinorBoxPowers := ⟨⟨(14291731016027,14298119828272),(14291731016027,14298119828272)⟩,⟨(19255973705768,19271771436387),(19255973705768,19271771436387)⟩,⟨(19255973705768,19271771436387),(19255973705768,19271771436387)⟩,⟨(14605786987755,14624304234688),(14605786987755,14624304234688)⟩,⟨(165658282967805,165766130433393),(165859378871159,165967403932646)⟩⟩
private theorem minor310Cell24Weight4Corner1Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (845340243/10000000000 : ℝ)≤minorWeight p (41933/37500 : ℝ) (46033/37500 : ℝ) (46033/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight4Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (41933/37500:ℚ))
    (RatInterval.point_contains (46033/37500:ℚ)) (RatInterval.point_contains (46033/37500:ℚ))
  have h0 : (((845340243/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight4Corner1.range
    (RatInterval.point (41933/37500:ℚ)) (RatInterval.point (46033/37500:ℚ))
    (RatInterval.point (46033/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight4Corner2 : MinorBoxPowers := ⟨⟨(19255973705768,19271771436387),(19255973705768,19271771436387)⟩,⟨(14291731016027,14298119828272),(14291731016027,14298119828272)⟩,⟨(19255973705768,19271771436387),(19255973705768,19271771436387)⟩,⟨(14605786987755,14624304234688),(14605786987755,14624304234688)⟩,⟨(165658282967805,165766130433393),(165859378871159,165967403932646)⟩⟩
private theorem minor310Cell24Weight4Corner2Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (845340243/10000000000 : ℝ)≤minorWeight p (46033/37500 : ℝ) (41933/37500 : ℝ) (46033/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight4Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (46033/37500:ℚ))
    (RatInterval.point_contains (41933/37500:ℚ)) (RatInterval.point_contains (46033/37500:ℚ))
  have h0 : (((845340243/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight4Corner2.range
    (RatInterval.point (46033/37500:ℚ)) (RatInterval.point (41933/37500:ℚ))
    (RatInterval.point (46033/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight4Corner3 : MinorBoxPowers := ⟨⟨(19255973705768,19271771436387),(19255973705768,19271771436387)⟩,⟨(19255973705768,19271771436387),(19255973705768,19271771436387)⟩,⟨(19255973705768,19271771436387),(19255973705768,19271771436387)⟩,⟨(16329726956624,16356531983750),(16329726956624,16356531983750)⟩,⟨(192774003011467,192906282574918),(193040899695743,193173424359602)⟩⟩
private theorem minor310Cell24Weight4Corner3Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (845340243/10000000000 : ℝ)≤minorWeight p (46033/37500 : ℝ) (46033/37500 : ℝ) (46033/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight4Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (46033/37500:ℚ))
    (RatInterval.point_contains (46033/37500:ℚ)) (RatInterval.point_contains (46033/37500:ℚ))
  have h0 : (((845340243/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight4Corner3.range
    (RatInterval.point (46033/37500:ℚ)) (RatInterval.point (46033/37500:ℚ))
    (RatInterval.point (46033/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell24Weight4 (p x y z : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(41933/37500:ℚ), (46033/37500:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41933/37500:ℚ), (46033/37500:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(41933/37500:ℚ), (46033/37500:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (845340243/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(799/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(41933/37500:ℚ), (46033/37500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell24Weight4Corner0Sound p hp) (minor310Cell24Weight4Corner1Sound p hp) (minor310Cell24Weight4Corner2Sound p hp) (minor310Cell24Weight4Corner3Sound p hp)


private def minor310Cell24Weight5Corner0 : MinorBoxPowers := ⟨⟨(4623542959198,4628003498352),(4623542959198,4628003498352)⟩,⟨(9071300413001,9072405698820),(9071300413001,9072405698820)⟩,⟨(10990761155758,10992060727529),(10990761155758,10992060727529)⟩,⟨(7219243118631,7227088317977),(7219243118631,7227088317977)⟩,⟨(45929885936021,45946121541194),(45951438644004,45967686867167)⟩⟩
private theorem minor310Cell24Weight5Corner0Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (371867751/2500000000 : ℝ)≤minorWeight p (29467/37500 : ℝ) (97/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight5Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (29467/37500:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((371867751/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight5Corner0.range
    (RatInterval.point (29467/37500:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight5Corner1 : MinorBoxPowers := ⟨⟨(4623542959198,4628003498352),(4623542959198,4628003498352)⟩,⟨(10990761155758,10992060727529),(10990761155758,10992060727529)⟩,⟨(10990761155758,10992060727529),(10990761155758,10992060727529)⟩,⟨(7758365866975,7764932567609),(7758365866975,7764932567609)⟩,⟨(52114802381842,52134751128313),(52138135063172,52158098153415)⟩⟩
private theorem minor310Cell24Weight5Corner1Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (371867751/2500000000 : ℝ)≤minorWeight p (29467/37500 : ℝ) (103/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight5Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (29467/37500:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((371867751/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight5Corner1.range
    (RatInterval.point (29467/37500:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight5Corner2 : MinorBoxPowers := ⟨⟨(6367790351725,6371383854256),(6367790351725,6371383854256)⟩,⟨(9071300413001,9072405698820),(9071300413001,9072405698820)⟩,⟨(10990761155758,10992060727529),(10990761155758,10992060727529)⟩,⟨(8139952391863,8145538335640),(8139952391863,8145538335640)⟩,⟨(51537075376858,51556669741088),(51556810259523,51576416704597)⟩⟩
private theorem minor310Cell24Weight5Corner2Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (371867751/2500000000 : ℝ)≤minorWeight p (32567/37500 : ℝ) (97/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight5Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (32567/37500:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((371867751/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight5Corner2.range
    (RatInterval.point (32567/37500:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight5Corner3 : MinorBoxPowers := ⟨⟨(6367790351725,6371383854256),(6367790351725,6371383854256)⟩,⟨(10990761155758,10992060727529),(10990761155758,10992060727529)⟩,⟨(10990761155758,10992060727529),(10990761155758,10992060727529)⟩,⟨(8747832391578,8751734186753),(8747832391578,8751734186753)⟩,⟨(58008085209272,58031731083005),(58029464729692,58053124277612)⟩⟩
private theorem minor310Cell24Weight5Corner3Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (371867751/2500000000 : ℝ)≤minorWeight p (32567/37500 : ℝ) (103/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight5Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (32567/37500:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((371867751/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight5Corner3.range
    (RatInterval.point (32567/37500:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell24Weight5 (p x y z : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(29467/37500:ℚ), (32567/37500:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (371867751/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(799/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell24Weight5Corner0Sound p hp) (minor310Cell24Weight5Corner1Sound p hp) (minor310Cell24Weight5Corner2Sound p hp) (minor310Cell24Weight5Corner3Sound p hp)


private def minor310Cell24Weight6Corner0 : MinorBoxPowers := ⟨⟨(9071300413001,9072405698820),(9071300413001,9072405698820)⟩,⟨(9071300413001,9072405698820),(9071300413001,9072405698820)⟩,⟨(6367790351725,6371383854256),(6367790351725,6371383854256)⟩,⟨(9295059245191,9297324482277),(9295059245191,9297324482277)⟩,⟨(45381229083878,45397144272019),(45399360737216,45415286489807)⟩⟩
private theorem minor310Cell24Weight6Corner0Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (924381081/5000000000 : ℝ)≤minorWeight p (97/100 : ℝ) (97/100 : ℝ) (32567/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight6Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (97/100:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (32567/37500:ℚ))
  have h0 : (((924381081/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight6Corner0.range
    (RatInterval.point (97/100:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (32567/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight6Corner1 : MinorBoxPowers := ⟨⟨(9071300413001,9072405698820),(9071300413001,9072405698820)⟩,⟨(10990761155758,10992060727529),(10990761155758,10992060727529)⟩,⟨(6367790351725,6371383854256),(6367790351725,6371383854256)⟩,⟨(9989200972232,9989236949615),(9989200972232,9989236949615)⟩,⟨(51537075376858,51556669741088),(51556810259523,51576416704597)⟩⟩
private theorem minor310Cell24Weight6Corner1Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (924381081/5000000000 : ℝ)≤minorWeight p (97/100 : ℝ) (103/100 : ℝ) (32567/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight6Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (97/100:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (32567/37500:ℚ))
  have h0 : (((924381081/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight6Corner1.range
    (RatInterval.point (97/100:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (32567/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight6Corner2 : MinorBoxPowers := ⟨⟨(10990761155758,10992060727529),(10990761155758,10992060727529)⟩,⟨(9071300413001,9072405698820),(9071300413001,9072405698820)⟩,⟨(6367790351725,6371383854256),(6367790351725,6371383854256)⟩,⟨(9989200972232,9989236949615),(9989200972232,9989236949615)⟩,⟨(51537075376858,51556669741088),(51556810259523,51576416704597)⟩⟩
private theorem minor310Cell24Weight6Corner2Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (924381081/5000000000 : ℝ)≤minorWeight p (103/100 : ℝ) (97/100 : ℝ) (32567/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight6Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (103/100:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (32567/37500:ℚ))
  have h0 : (((924381081/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight6Corner2.range
    (RatInterval.point (103/100:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (32567/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight6Corner3 : MinorBoxPowers := ⟨⟨(10990761155758,10992060727529),(10990761155758,10992060727529)⟩,⟨(10990761155758,10992060727529),(10990761155758,10992060727529)⟩,⟨(6367790351725,6371383854256),(6367790351725,6371383854256)⟩,⟨(10732641957989,10735180210421),(10732641957989,10735180210421)⟩,⟨(58008085209272,58031731083005),(58029464729692,58053124277612)⟩⟩
private theorem minor310Cell24Weight6Corner3Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (924381081/5000000000 : ℝ)≤minorWeight p (103/100 : ℝ) (103/100 : ℝ) (32567/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight6Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (103/100:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (32567/37500:ℚ))
  have h0 : (((924381081/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight6Corner3.range
    (RatInterval.point (103/100:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (32567/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell24Weight6 (p x y z : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(29467/37500:ℚ), (32567/37500:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (924381081/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(799/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(29467/37500:ℚ), (32567/37500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell24Weight6Corner0Sound p hp) (minor310Cell24Weight6Corner1Sound p hp) (minor310Cell24Weight6Corner2Sound p hp) (minor310Cell24Weight6Corner3Sound p hp)


private theorem minor310Cell24Weight7First (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(952/9375:ℚ), (4579/18750:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(97/50 : ℝ)^p) (4579/18750 : ℝ) := by
  let v0 : ℝ := (97/50 : ℝ)
  have h0 : (⟨(97/50:ℚ), (97/50:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97/50:ℚ)
  let v2 : ℝ := (4579/18750 : ℝ)
  have h2 : (⟨(4579/18750:ℚ), (4579/18750:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4579/18750:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(299/250:ℚ), (6/5:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1049/250:ℚ), (21/5:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(1325440223/2000000000000:ℚ), (110486931223/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (952/9375:ℚ) (6627201115,6688111238)) (right:=powerIntervalFromScaled (4579/18750:ℚ) (109865664975,110486931223)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(41570412422921/5000000000000:ℚ), (83361502896797/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (83140824845842,83361502896797)) (right:=powerIntervalFromScaled (97/50:ℚ) (83140824845842,83361502896797)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(83147452046957/10000000000000:ℚ), (4173599491401/500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(621527204051/62500000000:ℚ), (12520798474203/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(4394626599/400000000000:ℚ), (110486931223/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4579/18750:ℚ) (109865664975,110486931223)) (right:=powerIntervalFromScaled (4579/18750:ℚ) (109865664975,110486931223)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(92199266047/2000000000000:ℚ), (464045111137/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(98980307537023/10000000000000:ℚ), (99705391463389/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (98980307537023/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell24Weight7Second (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((4579/18750 : ℝ)^p+(97/50 : ℝ)^p) (4579/18750 : ℝ) := by
  let v0 : ℝ := (4579/18750 : ℝ)
  have h0 : (⟨(4579/18750:ℚ), (4579/18750:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4579/18750:ℚ)
  let v2 : ℝ := (97/50 : ℝ)
  have h2 : (⟨(97/50:ℚ), (97/50:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97/50:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(299/250:ℚ), (6/5:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1049/250:ℚ), (21/5:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(4394626599/400000000000:ℚ), (110486931223/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4579/18750:ℚ) (109865664975,110486931223)) (right:=powerIntervalFromScaled (4579/18750:ℚ) (109865664975,110486931223)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(41570412422921/5000000000000:ℚ), (83361502896797/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (83140824845842,83361502896797)) (right:=powerIntervalFromScaled (97/50:ℚ) (83140824845842,83361502896797)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(83250690510817/10000000000000:ℚ), (4173599491401/500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(99567825850937/10000000000000:ℚ), (12520798474203/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(92199266047/2000000000000:ℚ), (464045111137/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(495518903699/50000000000:ℚ), (99705391463389/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (495518903699/50000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell24Weight7Data : MinorBoxPowers := ⟨⟨(109865664975,110486931223),(109865664975,110486931223)⟩,⟨(109865664975,110486931223),(109865664975,110486931223)⟩,⟨(83140824845842,83361502896797),(83140824845842,83361502896797)⟩,⟨(339348935747,343197674600),(339348935747,343197674600)⟩,⟨(357899274475556,358196236499371),(359508206989701,359806878141414)⟩⟩

private theorem minor310Cell24Weight7 (p x y z : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(952/9375:ℚ), (4579/18750:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(952/9375:ℚ), (4579/18750:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(97/50 : ℝ)^p) : minorWeight p x y z≤(4794613/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(799/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(952/9375:ℚ), (4579/18750:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(952/9375:ℚ), (4579/18750:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(97/50 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell24Weight7First p hp y hy)
  have boundY : minorWeight p (4579/18750 : ℝ) y (97/50 : ℝ)≤minorWeight p (4579/18750 : ℝ) (4579/18750 : ℝ) (97/50 : ℝ) := by
    rw [minorWeight_swap p (4579/18750 : ℝ) y,minorWeight_swap p (4579/18750 : ℝ) (4579/18750 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(4579/18750 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell24Weight7Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell24Weight7Data) (by decide +kernel) hp
    (RatInterval.point_contains (4579/18750:ℚ)) (RatInterval.point_contains (4579/18750:ℚ)) (RatInterval.point_contains (97/50:ℚ))
  have exactUpper : ((minor310Cell24Weight7Data.range (RatInterval.point (4579/18750:ℚ)) (RatInterval.point (4579/18750:ℚ)) (RatInterval.point (97/50:ℚ))).hi:ℝ)≤
      (((4794613/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell24Weight8First (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(952/9375 : ℝ)^p) (4579/18750 : ℝ) := by
  let v0 : ℝ := (952/9375 : ℝ)
  have h0 : (⟨(952/9375:ℚ), (952/9375:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (952/9375:ℚ)
  let v2 : ℝ := (4579/18750 : ℝ)
  have h2 : (⟨(4579/18750:ℚ), (4579/18750:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4579/18750:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(299/250:ℚ), (6/5:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1049/250:ℚ), (21/5:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(41570412422921/5000000000000:ℚ), (20202499321181/2000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (83140824845842,83361502896797)) (right:=powerIntervalFromScaled (103/50:ℚ) (100720908930741,101012496605905)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(1325440223/2000000000000:ℚ), (3344055619/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (952/9375:ℚ) (6627201115,6688111238)) (right:=powerIntervalFromScaled (952/9375:ℚ) (6627201115,6688111238)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(83147452046957/10000000000000:ℚ), (101019184717143/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(621527204051/62500000000:ℚ), (30305755415143/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(4394626599/400000000000:ℚ), (110486931223/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4579/18750:ℚ) (109865664975,110486931223)) (right:=powerIntervalFromScaled (4579/18750:ℚ) (109865664975,110486931223)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(92199266047/2000000000000:ℚ), (464045111137/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(98980307537023/10000000000000:ℚ), (120762025330337/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (98980307537023/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell24Weight8Second (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((4579/18750 : ℝ)^p+(952/9375 : ℝ)^p) (97/50 : ℝ)≤0 := by
  let v0 : ℝ := (4579/18750 : ℝ)
  have h0 : (⟨(4579/18750:ℚ), (4579/18750:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4579/18750:ℚ)
  let v2 : ℝ := (952/9375 : ℝ)
  have h2 : (⟨(952/9375:ℚ), (952/9375:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (952/9375:ℚ)
  let v4 : ℝ := (97/50 : ℝ)
  have h4 : (⟨(97/50:ℚ), (97/50:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97/50:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(299/250:ℚ), (6/5:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1049/250:ℚ), (21/5:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(4394626599/400000000000:ℚ), (110486931223/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4579/18750:ℚ) (109865664975,110486931223)) (right:=powerIntervalFromScaled (4579/18750:ℚ) (109865664975,110486931223)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(1325440223/2000000000000:ℚ), (3344055619/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (952/9375:ℚ) (6627201115,6688111238)) (right:=powerIntervalFromScaled (952/9375:ℚ) (6627201115,6688111238)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(11649286609/1000000000000:ℚ), (117175042461/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(139325467843/10000000000000:ℚ), (70305025477/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(41570412422921/5000000000000:ℚ), (83361502896797/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (83140824845842,83361502896797)) (right:=powerIntervalFromScaled (97/50:ℚ) (83140824845842,83361502896797)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(348858901053153/10000000000000:ℚ), (87529578041637/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-69995797339741/2000000000000:ℚ), (-348718291002199/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-348718291002199/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell24Weight8Data : MinorBoxPowers := ⟨⟨(109865664975,110486931223),(109865664975,110486931223)⟩,⟨(83140824845842,83361502896797),(83140824845842,83361502896797)⟩,⟨(6627201115,6688111238),(6627201115,6688111238)⟩,⟨(4080236360341,4092446750842),(4080236360341,4092446750842)⟩,⟨(357151793720768,357447962285482),(358755295809165,359053166954091)⟩⟩

private theorem minor310Cell24Weight8 (p x y z : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(952/9375:ℚ), (4579/18750:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(952/9375:ℚ), (4579/18750:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(952/9375 : ℝ)^p) : minorWeight p x y z≤(57292821/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(799/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(952/9375:ℚ), (4579/18750:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(952/9375 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell24Weight8First p hp y hy)
  have boundY : minorWeight p (4579/18750 : ℝ) y (952/9375 : ℝ)≤minorWeight p (4579/18750 : ℝ) (97/50 : ℝ) (952/9375 : ℝ) := by
    rw [minorWeight_swap p (4579/18750 : ℝ) y,minorWeight_swap p (4579/18750 : ℝ) (97/50 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(97/50 : ℝ)) (by norm_num : 0≤(4579/18750 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell24Weight8Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell24Weight8Data) (by decide +kernel) hp
    (RatInterval.point_contains (4579/18750:ℚ)) (RatInterval.point_contains (97/50:ℚ)) (RatInterval.point_contains (952/9375:ℚ))
  have exactUpper : ((minor310Cell24Weight8Data.range (RatInterval.point (4579/18750:ℚ)) (RatInterval.point (97/50:ℚ)) (RatInterval.point (952/9375:ℚ))).hi:ℝ)≤
      (((57292821/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell24Weight9Corner0 : MinorBoxPowers := ⟨⟨(12471406712596,12474854439918),(12471406712596,12474854439918)⟩,⟨(12471406712596,12474854439918),(12471406712596,12474854439918)⟩,⟨(21694712345578,21715751572097),(21694712345578,21715751572097)⟩,⟨(11797406021475,11803929722001),(11797406021475,11803929722001)⟩,⟨(134347505765176,134428440267627),(134483296548028,134564344369019)⟩⟩
private theorem minor310Cell24Weight9Corner0Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (151119151/2000000000 : ℝ)≤minorWeight p (40183/37500 : ℝ) (40183/37500 : ℝ) (47783/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight9Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (40183/37500:ℚ))
    (RatInterval.point_contains (40183/37500:ℚ)) (RatInterval.point_contains (47783/37500:ℚ))
  have h0 : (((151119151/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight9Corner0.range
    (RatInterval.point (40183/37500:ℚ)) (RatInterval.point (40183/37500:ℚ))
    (RatInterval.point (47783/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight9Corner1 : MinorBoxPowers := ⟨⟨(12471406712596,12474854439918),(12471406712596,12474854439918)⟩,⟨(21694712345578,21715751572097),(21694712345578,21715751572097)⟩,⟨(21694712345578,21715751572097),(21694712345578,21715751572097)⟩,⟨(14513189599237,14531280356420),(14513189599237,14531280356420)⟩,⟨(182159374096898,182281976674798),(182409910034019,182532739394947)⟩⟩
private theorem minor310Cell24Weight9Corner1Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (151119151/2000000000 : ℝ)≤minorWeight p (40183/37500 : ℝ) (47783/37500 : ℝ) (47783/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight9Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (40183/37500:ℚ))
    (RatInterval.point_contains (47783/37500:ℚ)) (RatInterval.point_contains (47783/37500:ℚ))
  have h0 : (((151119151/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight9Corner1.range
    (RatInterval.point (40183/37500:ℚ)) (RatInterval.point (47783/37500:ℚ))
    (RatInterval.point (47783/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight9Corner2 : MinorBoxPowers := ⟨⟨(21694712345578,21715751572097),(21694712345578,21715751572097)⟩,⟨(12471406712596,12474854439918),(12471406712596,12474854439918)⟩,⟨(21694712345578,21715751572097),(21694712345578,21715751572097)⟩,⟨(14513189599237,14531280356420),(14513189599237,14531280356420)⟩,⟨(182159374096898,182281976674798),(182409910034019,182532739394947)⟩⟩
private theorem minor310Cell24Weight9Corner2Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (151119151/2000000000 : ℝ)≤minorWeight p (47783/37500 : ℝ) (40183/37500 : ℝ) (47783/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight9Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (47783/37500:ℚ))
    (RatInterval.point_contains (40183/37500:ℚ)) (RatInterval.point_contains (47783/37500:ℚ))
  have h0 : (((151119151/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight9Corner2.range
    (RatInterval.point (47783/37500:ℚ)) (RatInterval.point (40183/37500:ℚ))
    (RatInterval.point (47783/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight9Corner3 : MinorBoxPowers := ⟨⟨(21694712345578,21715751572097),(21694712345578,21715751572097)⟩,⟨(21694712345578,21715751572097),(21694712345578,21715751572097)⟩,⟨(21694712345578,21715751572097),(21694712345578,21715751572097)⟩,⟨(17854151324451,17888797525057),(17854151324451,17888797525057)⟩,⟨(235733419260153,235906179368682),(236119239315383,236292371758320)⟩⟩
private theorem minor310Cell24Weight9Corner3Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (151119151/2000000000 : ℝ)≤minorWeight p (47783/37500 : ℝ) (47783/37500 : ℝ) (47783/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight9Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (47783/37500:ℚ))
    (RatInterval.point_contains (47783/37500:ℚ)) (RatInterval.point_contains (47783/37500:ℚ))
  have h0 : (((151119151/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight9Corner3.range
    (RatInterval.point (47783/37500:ℚ)) (RatInterval.point (47783/37500:ℚ))
    (RatInterval.point (47783/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell24Weight9 (p x y z : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(40183/37500:ℚ), (47783/37500:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(40183/37500:ℚ), (47783/37500:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(40183/37500:ℚ), (47783/37500:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (151119151/2000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(799/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(40183/37500:ℚ), (47783/37500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell24Weight9Corner0Sound p hp) (minor310Cell24Weight9Corner1Sound p hp) (minor310Cell24Weight9Corner2Sound p hp) (minor310Cell24Weight9Corner3Sound p hp)


private def minor310Cell24Weight10Corner0 : MinorBoxPowers := ⟨⟨(4316990921115,4321526285199),(4316990921115,4321526285199)⟩,⟨(8629999867910,8631589451022),(8629999867910,8631589451022)⟩,⟨(11510539095585,11512565906332),(11510539095585,11512565906332)⟩,⟨(6905529289412,6914057416464),(6905529289412,6914057416464)⟩,⟨(45216228709659,45232047837250),(45241657509169,45257491431905)⟩⟩
private theorem minor310Cell24Weight10Corner0Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (1408823327/10000000000 : ℝ)≤minorWeight p (4807/6250 : ℝ) (191/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight10Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (4807/6250:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((1408823327/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight10Corner0.range
    (RatInterval.point (4807/6250:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight10Corner1 : MinorBoxPowers := ⟨⟨(4316990921115,4321526285199),(4316990921115,4321526285199)⟩,⟨(11510539095585,11512565906332),(11510539095585,11512565906332)⟩,⟨(11510539095585,11512565906332),(11510539095585,11512565906332)⟩,⟨(7693650864666,7700377789660),(7693650864666,7700377789660)⟩,⟨(54560067523727,54581532474467),(54588990229577,54610473268470)⟩⟩
private theorem minor310Cell24Weight10Corner1Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (1408823327/10000000000 : ℝ)≤minorWeight p (4807/6250 : ℝ) (209/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight10Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (4807/6250:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((1408823327/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight10Corner1.range
    (RatInterval.point (4807/6250:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight10Corner2 : MinorBoxPowers := ⟨⟨(6767166983992,6770471035367),(6767166983992,6770471035367)⟩,⟨(8629999867910,8631589451022),(8629999867910,8631589451022)⟩,⟨(11510539095585,11512565906332),(11510539095585,11512565906332)⟩,⟨(8173472971491,8178969877277),(8173472971491,8178969877277)⟩,⟨(53118861099328,53139429268380),(53141911984233,53162494425823)⟩⟩
private theorem minor310Cell24Weight10Corner2Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (1408823327/10000000000 : ℝ)≤minorWeight p (2766/3125 : ℝ) (191/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight10Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (2766/3125:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((1408823327/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight10Corner2.range
    (RatInterval.point (2766/3125:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight10Corner3 : MinorBoxPowers := ⟨⟨(6767166983992,6770471035367),(6767166983992,6770471035367)⟩,⟨(11510539095585,11512565906332),(11510539095585,11512565906332)⟩,⟨(11510539095585,11512565906332),(11510539095585,11512565906332)⟩,⟨(9106303768901,9109145931492),(9106303768901,9109145931492)⟩,⟨(63061659671253,63088587201986),(63087940612479,63114885461707)⟩⟩
private theorem minor310Cell24Weight10Corner3Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (1408823327/10000000000 : ℝ)≤minorWeight p (2766/3125 : ℝ) (209/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight10Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (2766/3125:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((1408823327/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight10Corner3.range
    (RatInterval.point (2766/3125:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell24Weight10 (p x y z : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(4807/6250:ℚ), (2766/3125:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1408823327/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(799/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell24Weight10Corner0Sound p hp) (minor310Cell24Weight10Corner1Sound p hp) (minor310Cell24Weight10Corner2Sound p hp) (minor310Cell24Weight10Corner3Sound p hp)


private def minor310Cell24Weight11Corner0 : MinorBoxPowers := ⟨⟨(8629999867910,8631589451022),(8629999867910,8631589451022)⟩,⟨(8629999867910,8631589451022),(8629999867910,8631589451022)⟩,⟨(6767166983992,6770471035367),(6767166983992,6770471035367)⟩,⟨(8953814481952,8957113240536),(8953814481952,8957113240536)⟩,⟨(43882026474285,43897074026423),(43902004753607,43917063790587)⟩⟩
private theorem minor310Cell24Weight11Corner0Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (880165563/5000000000 : ℝ)≤minorWeight p (191/200 : ℝ) (191/200 : ℝ) (2766/3125 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight11Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (191/200:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (2766/3125:ℚ))
  have h0 : (((880165563/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight11Corner0.range
    (RatInterval.point (191/200:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (2766/3125:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight11Corner1 : MinorBoxPowers := ⟨⟨(8629999867910,8631589451022),(8629999867910,8631589451022)⟩,⟨(11510539095585,11512565906332),(11510539095585,11512565906332)⟩,⟨(6767166983992,6770471035367),(6767166983992,6770471035367)⟩,⟨(9975704923408,9975785808873),(9975704923408,9975785808873)⟩,⟨(53118861099328,53139429268380),(53141911984233,53162494425823)⟩⟩
private theorem minor310Cell24Weight11Corner1Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (880165563/5000000000 : ℝ)≤minorWeight p (191/200 : ℝ) (209/200 : ℝ) (2766/3125 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight11Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (191/200:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (2766/3125:ℚ))
  have h0 : (((880165563/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight11Corner1.range
    (RatInterval.point (191/200:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (2766/3125:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight11Corner2 : MinorBoxPowers := ⟨⟨(11510539095585,11512565906332),(11510539095585,11512565906332)⟩,⟨(8629999867910,8631589451022),(8629999867910,8631589451022)⟩,⟨(6767166983992,6770471035367),(6767166983992,6770471035367)⟩,⟨(9975704923408,9975785808873),(9975704923408,9975785808873)⟩,⟨(53118861099328,53139429268380),(53141911984233,53162494425823)⟩⟩
private theorem minor310Cell24Weight11Corner2Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (880165563/5000000000 : ℝ)≤minorWeight p (209/200 : ℝ) (191/200 : ℝ) (2766/3125 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight11Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (209/200:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (2766/3125:ℚ))
  have h0 : (((880165563/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight11Corner2.range
    (RatInterval.point (209/200:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (2766/3125:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight11Corner3 : MinorBoxPowers := ⟨⟨(11510539095585,11512565906332),(11510539095585,11512565906332)⟩,⟨(11510539095585,11512565906332),(11510539095585,11512565906332)⟩,⟨(6767166983992,6770471035367),(6767166983992,6770471035367)⟩,⟨(11110309742888,11114222761654),(11110309742888,11114222761654)⟩,⟨(63061659671253,63088587201986),(63087940612479,63114885461707)⟩⟩
private theorem minor310Cell24Weight11Corner3Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (880165563/5000000000 : ℝ)≤minorWeight p (209/200 : ℝ) (209/200 : ℝ) (2766/3125 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight11Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (209/200:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (2766/3125:ℚ))
  have h0 : (((880165563/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight11Corner3.range
    (RatInterval.point (209/200:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (2766/3125:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell24Weight11 (p x y z : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(4807/6250:ℚ), (2766/3125:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (880165563/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(799/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(4807/6250:ℚ), (2766/3125:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell24Weight11Corner0Sound p hp) (minor310Cell24Weight11Corner1Sound p hp) (minor310Cell24Weight11Corner2Sound p hp) (minor310Cell24Weight11Corner3Sound p hp)


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private theorem minor310Cell24Weight12First (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(1747/25000:ℚ), (6897/25000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(191/100 : ℝ)^p) (6897/25000 : ℝ) := by
  let v0 : ℝ := (191/100 : ℝ)
  have h0 : (⟨(191/100:ℚ), (191/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (191/100:ℚ)
  let v2 : ℝ := (6897/25000 : ℝ)
  have h2 : (⟨(6897/25000:ℚ), (6897/25000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (6897/25000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(299/250:ℚ), (6/5:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1049/250:ℚ), (21/5:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(250518199/1250000000000:ℚ), (81566498433/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1747/25000:ℚ) (2004145592,2025591458)) (right:=powerIntervalFromScaled (6897/25000:ℚ) (162294833766,163132996866)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(79101121633257/10000000000000:ℚ), (39653066607577/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (79101121633257,79306133215154)) (right:=powerIntervalFromScaled (191/100:ℚ) (79101121633257,79306133215154)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(79103125778849/10000000000000:ℚ), (3973463310601/500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(94607338431503/10000000000000:ℚ), (11920389931803/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(81147416883/5000000000000:ℚ), (81566498433/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6897/25000:ℚ) (162294833766,163132996866)) (right:=powerIntervalFromScaled (6897/25000:ℚ) (162294833766,163132996866)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(340494561241/5000000000000:ℚ), (342579293419/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(18784435968933/2000000000000:ℚ), (47341065165971/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (18784435968933/2000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell24Weight12Second (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((6897/25000 : ℝ)^p+(191/100 : ℝ)^p) (6897/25000 : ℝ) := by
  let v0 : ℝ := (6897/25000 : ℝ)
  have h0 : (⟨(6897/25000:ℚ), (6897/25000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (6897/25000:ℚ)
  let v2 : ℝ := (191/100 : ℝ)
  have h2 : (⟨(191/100:ℚ), (191/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (191/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(299/250:ℚ), (6/5:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1049/250:ℚ), (21/5:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(81147416883/5000000000000:ℚ), (81566498433/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6897/25000:ℚ) (162294833766,163132996866)) (right:=powerIntervalFromScaled (6897/25000:ℚ) (162294833766,163132996866)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(79101121633257/10000000000000:ℚ), (39653066607577/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (79101121633257,79306133215154)) (right:=powerIntervalFromScaled (191/100:ℚ) (79101121633257,79306133215154)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(79263416467023/10000000000000:ℚ), (3973463310601/500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(94799046094559/10000000000000:ℚ), (11920389931803/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(340494561241/5000000000000:ℚ), (342579293419/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(94113887507721/10000000000000:ℚ), (47341065165971/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (94113887507721/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell24Weight12Data : MinorBoxPowers := ⟨⟨(162294833766,163132996866),(162294833766,163132996866)⟩,⟨(162294833766,163132996866),(162294833766,163132996866)⟩,⟨(79101121633257,79306133215154),(79101121633257,79306133215154)⟩,⟨(454703734983,459412449469),(454703734983,459412449469)⟩,⟨(329862078097746,330129533313293),(331311575534794,331580543056314)⟩⟩

private theorem minor310Cell24Weight12 (p x y z : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(1747/25000:ℚ), (6897/25000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(1747/25000:ℚ), (6897/25000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(191/100 : ℝ)^p) : minorWeight p x y z≤(13927411/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(799/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(1747/25000:ℚ), (6897/25000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(1747/25000:ℚ), (6897/25000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(191/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell24Weight12First p hp y hy)
  have boundY : minorWeight p (6897/25000 : ℝ) y (191/100 : ℝ)≤minorWeight p (6897/25000 : ℝ) (6897/25000 : ℝ) (191/100 : ℝ) := by
    rw [minorWeight_swap p (6897/25000 : ℝ) y,minorWeight_swap p (6897/25000 : ℝ) (6897/25000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(6897/25000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell24Weight12Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell24Weight12Data) (by decide +kernel) hp
    (RatInterval.point_contains (6897/25000:ℚ)) (RatInterval.point_contains (6897/25000:ℚ)) (RatInterval.point_contains (191/100:ℚ))
  have exactUpper : ((minor310Cell24Weight12Data.range (RatInterval.point (6897/25000:ℚ)) (RatInterval.point (6897/25000:ℚ)) (RatInterval.point (191/100:ℚ))).hi:ℝ)≤
      (((13927411/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell24Weight13First (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(1747/25000 : ℝ)^p) (6897/25000 : ℝ) := by
  let v0 : ℝ := (1747/25000 : ℝ)
  have h0 : (⟨(1747/25000:ℚ), (1747/25000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1747/25000:ℚ)
  let v2 : ℝ := (6897/25000 : ℝ)
  have h2 : (⟨(6897/25000:ℚ), (6897/25000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (6897/25000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(299/250:ℚ), (6/5:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1049/250:ℚ), (21/5:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(79101121633257/10000000000000:ℚ), (4231828965887/400000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (79101121633257,79306133215154)) (right:=powerIntervalFromScaled (209/100:ℚ) (105484228395115,105795724147175)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(250518199/1250000000000:ℚ), (1012795729/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1747/25000:ℚ) (2004145592,2025591458)) (right:=powerIntervalFromScaled (1747/25000:ℚ) (2004145592,2025591458)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(79103125778849/10000000000000:ℚ), (105797749738633/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(94607338431503/10000000000000:ℚ), (3173932492159/250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(81147416883/5000000000000:ℚ), (81566498433/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6897/25000:ℚ) (162294833766,163132996866)) (right:=powerIntervalFromScaled (6897/25000:ℚ) (162294833766,163132996866)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(340494561241/5000000000000:ℚ), (342579293419/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(18784435968933/2000000000000:ℚ), (63138155281939/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (18784435968933/2000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell24Weight13Second (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((6897/25000 : ℝ)^p+(1747/25000 : ℝ)^p) (191/100 : ℝ)≤0 := by
  let v0 : ℝ := (6897/25000 : ℝ)
  have h0 : (⟨(6897/25000:ℚ), (6897/25000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (6897/25000:ℚ)
  let v2 : ℝ := (1747/25000 : ℝ)
  have h2 : (⟨(1747/25000:ℚ), (1747/25000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1747/25000:ℚ)
  let v4 : ℝ := (191/100 : ℝ)
  have h4 : (⟨(191/100:ℚ), (191/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (191/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(299/250:ℚ), (6/5:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1049/250:ℚ), (21/5:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(81147416883/5000000000000:ℚ), (81566498433/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6897/25000:ℚ) (162294833766,163132996866)) (right:=powerIntervalFromScaled (6897/25000:ℚ) (162294833766,163132996866)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(250518199/1250000000000:ℚ), (1012795729/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1747/25000:ℚ) (2004145592,2025591458)) (right:=powerIntervalFromScaled (1747/25000:ℚ) (2004145592,2025591458)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(82149489679/5000000000000:ℚ), (41289647081/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(12281348707/625000000000:ℚ), (198190305989/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(79101121633257/10000000000000:ℚ), (39653066607577/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (79101121633257,79306133215154)) (right:=powerIntervalFromScaled (191/100:ℚ) (79101121633257,79306133215154)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(165954153186573/5000000000000:ℚ), (333085759503647/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-66577851584867/2000000000000:ℚ), (-331710116067157/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-331710116067157/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell24Weight13Data : MinorBoxPowers := ⟨⟨(162294833766,163132996866),(162294833766,163132996866)⟩,⟨(79101121633257,79306133215154),(79101121633257,79306133215154)⟩,⟨(2004145592,2025591458),(2004145592,2025591458)⟩,⟨(4635582359179,4647477406428),(4635582359179,4647477406428)⟩,⟨(328739745944727,329006031211079),(330181510606331,330449298969044)⟩⟩

private theorem minor310Cell24Weight13 (p x y z : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(1747/25000:ℚ), (6897/25000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(1747/25000:ℚ), (6897/25000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(1747/25000 : ℝ)^p) : minorWeight p x y z≤(1104473/78125000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(799/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(1747/25000:ℚ), (6897/25000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(1747/25000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell24Weight13First p hp y hy)
  have boundY : minorWeight p (6897/25000 : ℝ) y (1747/25000 : ℝ)≤minorWeight p (6897/25000 : ℝ) (191/100 : ℝ) (1747/25000 : ℝ) := by
    rw [minorWeight_swap p (6897/25000 : ℝ) y,minorWeight_swap p (6897/25000 : ℝ) (191/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(191/100 : ℝ)) (by norm_num : 0≤(6897/25000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell24Weight13Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell24Weight13Data) (by decide +kernel) hp
    (RatInterval.point_contains (6897/25000:ℚ)) (RatInterval.point_contains (191/100:ℚ)) (RatInterval.point_contains (1747/25000:ℚ))
  have exactUpper : ((minor310Cell24Weight13Data.range (RatInterval.point (6897/25000:ℚ)) (RatInterval.point (191/100:ℚ)) (RatInterval.point (1747/25000:ℚ))).hi:ℝ)≤
      (((1104473/78125000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell24Weight14Corner0 : MinorBoxPowers := ⟨⟨(10817103026216,10818166422756),(10817103026216,10818166422756)⟩,⟨(10817103026216,10818166422756),(10817103026216,10818166422756)⟩,⟨(24337687623955,24364795245958),(24337687623955,24364795245958)⟩,⟨(10605468527321,10607553812603),(10605468527321,10607553812603)⟩,⟨(131128412723870,131206670264076),(131269126558217,131347500734504)⟩⟩
private theorem minor310Cell24Weight14Corner0Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (135622229/2000000000 : ℝ)≤minorWeight p (12811/12500 : ℝ) (12811/12500 : ℝ) (16511/12500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight14Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (12811/12500:ℚ))
    (RatInterval.point_contains (12811/12500:ℚ)) (RatInterval.point_contains (16511/12500:ℚ))
  have h0 : (((135622229/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight14Corner0.range
    (RatInterval.point (12811/12500:ℚ)) (RatInterval.point (12811/12500:ℚ))
    (RatInterval.point (16511/12500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight14Corner1 : MinorBoxPowers := ⟨⟨(10817103026216,10818166422756),(10817103026216,10818166422756)⟩,⟨(24337687623955,24364795245958),(24337687623955,24364795245958)⟩,⟨(24337687623955,24364795245958),(24337687623955,24364795245958)⟩,⟨(14365393062760,14382807208991),(14365393062760,14382807208991)⟩,⟨(202582452521093,202723794889155),(202900124443298,203041762205403)⟩⟩
private theorem minor310Cell24Weight14Corner1Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (135622229/2000000000 : ℝ)≤minorWeight p (12811/12500 : ℝ) (16511/12500 : ℝ) (16511/12500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight14Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (12811/12500:ℚ))
    (RatInterval.point_contains (16511/12500:ℚ)) (RatInterval.point_contains (16511/12500:ℚ))
  have h0 : (((135622229/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight14Corner1.range
    (RatInterval.point (12811/12500:ℚ)) (RatInterval.point (16511/12500:ℚ))
    (RatInterval.point (16511/12500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight14Corner2 : MinorBoxPowers := ⟨⟨(24337687623955,24364795245958),(24337687623955,24364795245958)⟩,⟨(10817103026216,10818166422756),(10817103026216,10818166422756)⟩,⟨(24337687623955,24364795245958),(24337687623955,24364795245958)⟩,⟨(14365393062760,14382807208991),(14365393062760,14382807208991)⟩,⟨(202582452521093,202723794889155),(202900124443298,203041762205403)⟩⟩
private theorem minor310Cell24Weight14Corner2Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (135622229/2000000000 : ℝ)≤minorWeight p (16511/12500 : ℝ) (12811/12500 : ℝ) (16511/12500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight14Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (16511/12500:ℚ))
    (RatInterval.point_contains (12811/12500:ℚ)) (RatInterval.point_contains (16511/12500:ℚ))
  have h0 : (((135622229/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight14Corner2.range
    (RatInterval.point (16511/12500:ℚ)) (RatInterval.point (12811/12500:ℚ))
    (RatInterval.point (16511/12500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight14Corner3 : MinorBoxPowers := ⟨⟨(24337687623955,24364795245958),(24337687623955,24364795245958)⟩,⟨(24337687623955,24364795245958),(24337687623955,24364795245958)⟩,⟨(24337687623955,24364795245958),(24337687623955,24364795245958)⟩,⟨(19458312220340,19501682184749),(19458312220340,19501682184749)⟩,⟨(286187571515479,286410184701397),(286725558940755,286948715537475)⟩⟩
private theorem minor310Cell24Weight14Corner3Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (135622229/2000000000 : ℝ)≤minorWeight p (16511/12500 : ℝ) (16511/12500 : ℝ) (16511/12500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight14Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (16511/12500:ℚ))
    (RatInterval.point_contains (16511/12500:ℚ)) (RatInterval.point_contains (16511/12500:ℚ))
  have h0 : (((135622229/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight14Corner3.range
    (RatInterval.point (16511/12500:ℚ)) (RatInterval.point (16511/12500:ℚ))
    (RatInterval.point (16511/12500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell24Weight14 (p x y z : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(12811/12500:ℚ), (16511/12500:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(12811/12500:ℚ), (16511/12500:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(12811/12500:ℚ), (16511/12500:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (135622229/2000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(799/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(12811/12500:ℚ), (16511/12500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell24Weight14Corner0Sound p hp) (minor310Cell24Weight14Corner1Sound p hp) (minor310Cell24Weight14Corner2Sound p hp) (minor310Cell24Weight14Corner3Sound p hp)


private def minor310Cell24Weight15Corner0 : MinorBoxPowers := ⟨⟨(4024710302228,4029291680621),(4024710302228,4029291680621)⟩,⟨(8203687933043,8205718610345),(8203687933043,8205718610345)⟩,⟨(12046962137223,12049770317792),(12046962137223,12049770317792)⟩,⟨(6599771642344,6608919761378),(6599771642344,6608919761378)⟩,⟨(44649484710682,44664974955991),(44678720415406,44694227585594)⟩⟩
private theorem minor310Cell24Weight15Corner0Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (665532129/5000000000 : ℝ)≤minorWeight p (28217/37500 : ℝ) (47/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight15Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (28217/37500:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((665532129/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight15Corner0.range
    (RatInterval.point (28217/37500:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight15Corner1 : MinorBoxPowers := ⟨⟨(4024710302228,4029291680621),(4024710302228,4029291680621)⟩,⟨(12046962137223,12049770317792),(12046962137223,12049770317792)⟩,⟨(12046962137223,12049770317792),(12046962137223,12049770317792)⟩,⟨(7623291432809,7630190502649),(7623291432809,7630190502649)⟩,⟨(57213978905554,57237118175217),(57248990271740,57272151823459)⟩⟩
private theorem minor310Cell24Weight15Corner1Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (665532129/5000000000 : ℝ)≤minorWeight p (28217/37500 : ℝ) (53/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight15Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (28217/37500:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((665532129/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight15Corner1.range
    (RatInterval.point (28217/37500:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight15Corner2 : MinorBoxPowers := ⟨⟨(7183435412071,7186406442889),(7183435412071,7186406442889)⟩,⟨(8203687933043,8205718610345),(8203687933043,8205718610345)⟩,⟨(12046962137223,12049770317792),(12046962137223,12049770317792)⟩,⟨(8201211198639,8206634079979),(8201211198639,8206634079979)⟩,⟨(54883749846633,54905417429486),(54910112172095,54931796277870)⟩⟩
private theorem minor310Cell24Weight15Corner2Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (665532129/5000000000 : ℝ)≤minorWeight p (33817/37500 : ℝ) (47/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight15Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (33817/37500:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((665532129/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight15Corner2.range
    (RatInterval.point (33817/37500:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight15Corner3 : MinorBoxPowers := ⟨⟨(7183435412071,7186406442889),(7183435412071,7186406442889)⟩,⟨(12046962137223,12049770317792),(12046962137223,12049770317792)⟩,⟨(12046962137223,12049770317792),(12046962137223,12049770317792)⟩,⟨(9473088836607,9474798253975),(9473088836607,9474798253975)⟩,⟨(68471063935480,68501608214346),(68502783144752,68533348931538)⟩⟩
private theorem minor310Cell24Weight15Corner3Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (665532129/5000000000 : ℝ)≤minorWeight p (33817/37500 : ℝ) (53/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight15Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (33817/37500:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((665532129/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight15Corner3.range
    (RatInterval.point (33817/37500:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell24Weight15 (p x y z : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(28217/37500:ℚ), (33817/37500:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (665532129/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(799/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell24Weight15Corner0Sound p hp) (minor310Cell24Weight15Corner1Sound p hp) (minor310Cell24Weight15Corner2Sound p hp) (minor310Cell24Weight15Corner3Sound p hp)


private def minor310Cell24Weight16Corner0 : MinorBoxPowers := ⟨⟨(8203687933043,8205718610345),(8203687933043,8205718610345)⟩,⟨(8203687933043,8205718610345),(8203687933043,8205718610345)⟩,⟨(7183435412071,7186406442889),(7183435412071,7186406442889)⟩,⟨(8619991719588,8624259699577),(8619991719588,8624259699577)⟩,⟨(42545910181397,42560194482518),(42567309758660,42581606208313)⟩⟩
private theorem minor310Cell24Weight16Corner0Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (335474621/2000000000 : ℝ)≤minorWeight p (47/50 : ℝ) (47/50 : ℝ) (33817/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight16Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (47/50:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (33817/37500:ℚ))
  have h0 : (((335474621/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight16Corner0.range
    (RatInterval.point (47/50:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (33817/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight16Corner1 : MinorBoxPowers := ⟨⟨(8203687933043,8205718610345),(8203687933043,8205718610345)⟩,⟨(12046962137223,12049770317792),(12046962137223,12049770317792)⟩,⟨(7183435412071,7186406442889),(7183435412071,7186406442889)⟩,⟨(9956815566953,9956959204838),(9956815566953,9956959204838)⟩,⟨(54883749846633,54905417429486),(54910112172095,54931796277870)⟩⟩
private theorem minor310Cell24Weight16Corner1Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (335474621/2000000000 : ℝ)≤minorWeight p (47/50 : ℝ) (53/50 : ℝ) (33817/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight16Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (47/50:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (33817/37500:ℚ))
  have h0 : (((335474621/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight16Corner1.range
    (RatInterval.point (47/50:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (33817/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight16Corner2 : MinorBoxPowers := ⟨⟨(12046962137223,12049770317792),(12046962137223,12049770317792)⟩,⟨(8203687933043,8205718610345),(8203687933043,8205718610345)⟩,⟨(7183435412071,7186406442889),(7183435412071,7186406442889)⟩,⟨(9956815566953,9956959204838),(9956815566953,9956959204838)⟩,⟨(54883749846633,54905417429486),(54910112172095,54931796277870)⟩⟩
private theorem minor310Cell24Weight16Corner2Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (335474621/2000000000 : ℝ)≤minorWeight p (53/50 : ℝ) (47/50 : ℝ) (33817/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight16Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (53/50:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (33817/37500:ℚ))
  have h0 : (((335474621/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight16Corner2.range
    (RatInterval.point (53/50:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (33817/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight16Corner3 : MinorBoxPowers := ⟨⟨(12046962137223,12049770317792),(12046962137223,12049770317792)⟩,⟨(12046962137223,12049770317792),(12046962137223,12049770317792)⟩,⟨(7183435412071,7186406442889),(7183435412071,7186406442889)⟩,⟨(11495599629454,11500959566940),(11495599629454,11500959566940)⟩,⟨(68471063935480,68501608214346),(68502783144752,68533348931538)⟩⟩
private theorem minor310Cell24Weight16Corner3Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (335474621/2000000000 : ℝ)≤minorWeight p (53/50 : ℝ) (53/50 : ℝ) (33817/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight16Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (53/50:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (33817/37500:ℚ))
  have h0 : (((335474621/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight16Corner3.range
    (RatInterval.point (53/50:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (33817/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell24Weight16 (p x y z : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(28217/37500:ℚ), (33817/37500:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (335474621/2000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(799/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(28217/37500:ℚ), (33817/37500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell24Weight16Corner0Sound p hp) (minor310Cell24Weight16Corner1Sound p hp) (minor310Cell24Weight16Corner2Sound p hp) (minor310Cell24Weight16Corner3Sound p hp)


private theorem minor310Cell24Weight17First (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(1433/37500:ℚ), (11533/37500:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(47/25 : ℝ)^p) (11533/37500 : ℝ) := by
  let v0 : ℝ := (47/25 : ℝ)
  have h0 : (⟨(47/25:ℚ), (47/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47/25:ℚ)
  let v2 : ℝ := (11533/37500 : ℝ)
  have h2 : (⟨(11533/37500:ℚ), (11533/37500:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (11533/37500:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(299/250:ℚ), (6/5:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1049/250:ℚ), (21/5:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(72615237/2500000000000:ℚ), (23086794311/1000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1433/37500:ℚ) (290460948,294278745)) (right:=powerIntervalFromScaled (11533/37500:ℚ) (229781615129,230867943110)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(7519838027147/1000000000000:ℚ), (75388502668779/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (75198380271470,75388502668779)) (right:=powerIntervalFromScaled (47/25:ℚ) (75198380271470,75388502668779)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(37599335366209/5000000000000:ℚ), (75619370611889/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(89937610195971/10000000000000:ℚ), (90743244734267/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(229781615129/10000000000000:ℚ), (23086794311/1000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (11533/37500:ℚ) (229781615129,230867943110)) (right:=powerIntervalFromScaled (11533/37500:ℚ) (229781615129,230867943110)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(964163657081/10000000000000:ℚ), (484822680531/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(88967964834909/10000000000000:ℚ), (44889540538593/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (88967964834909/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell24Weight17Second (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((11533/37500 : ℝ)^p+(47/25 : ℝ)^p) (11533/37500 : ℝ) := by
  let v0 : ℝ := (11533/37500 : ℝ)
  have h0 : (⟨(11533/37500:ℚ), (11533/37500:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (11533/37500:ℚ)
  let v2 : ℝ := (47/25 : ℝ)
  have h2 : (⟨(47/25:ℚ), (47/25:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47/25:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(299/250:ℚ), (6/5:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1049/250:ℚ), (21/5:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(229781615129/10000000000000:ℚ), (23086794311/1000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (11533/37500:ℚ) (229781615129,230867943110)) (right:=powerIntervalFromScaled (11533/37500:ℚ) (229781615129,230867943110)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(7519838027147/1000000000000:ℚ), (75388502668779/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (75198380271470,75388502668779)) (right:=powerIntervalFromScaled (47/25:ℚ) (75198380271470,75388502668779)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(75428161886599/10000000000000:ℚ), (75619370611889/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(22553020404093/2500000000000:ℚ), (90743244734267/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(964163657081/10000000000000:ℚ), (484822680531/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(8924243625531/1000000000000:ℚ), (44889540538593/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (8924243625531/1000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell24Weight17Data : MinorBoxPowers := ⟨⟨(229781615129,230867943110),(229781615129,230867943110)⟩,⟨(229781615129,230867943110),(229781615129,230867943110)⟩,⟨(75198380271470,75388502668779),(75198380271470,75388502668779)⟩,⟨(590182677475,595776227503),(590182677475,595776227503)⟩,⟨(303894815562951,304135435216069),(305199059840966,305441015420704)⟩⟩

private theorem minor310Cell24Weight17 (p x y z : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(1433/37500:ℚ), (11533/37500:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(1433/37500:ℚ), (11533/37500:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(47/25 : ℝ)^p) : minorWeight p x y z≤(9802343/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(799/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(1433/37500:ℚ), (11533/37500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(1433/37500:ℚ), (11533/37500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(47/25 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell24Weight17First p hp y hy)
  have boundY : minorWeight p (11533/37500 : ℝ) y (47/25 : ℝ)≤minorWeight p (11533/37500 : ℝ) (11533/37500 : ℝ) (47/25 : ℝ) := by
    rw [minorWeight_swap p (11533/37500 : ℝ) y,minorWeight_swap p (11533/37500 : ℝ) (11533/37500 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(11533/37500 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell24Weight17Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell24Weight17Data) (by decide +kernel) hp
    (RatInterval.point_contains (11533/37500:ℚ)) (RatInterval.point_contains (11533/37500:ℚ)) (RatInterval.point_contains (47/25:ℚ))
  have exactUpper : ((minor310Cell24Weight17Data.range (RatInterval.point (11533/37500:ℚ)) (RatInterval.point (11533/37500:ℚ)) (RatInterval.point (47/25:ℚ))).hi:ℝ)≤
      (((9802343/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell24Weight18First (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(1433/37500 : ℝ)^p) (11533/37500 : ℝ) := by
  let v0 : ℝ := (1433/37500 : ℝ)
  have h0 : (⟨(1433/37500:ℚ), (1433/37500:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1433/37500:ℚ)
  let v2 : ℝ := (11533/37500 : ℝ)
  have h2 : (⟨(11533/37500:ℚ), (11533/37500:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (11533/37500:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(299/250:ℚ), (6/5:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1049/250:ℚ), (21/5:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(7519838027147/1000000000000:ℚ), (11073241073711/1000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (75198380271470,75388502668779)) (right:=powerIntervalFromScaled (53/25:ℚ) (110400085955801,110732410737110)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(72615237/2500000000000:ℚ), (58855749/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1433/37500:ℚ) (290460948,294278745)) (right:=powerIntervalFromScaled (1433/37500:ℚ) (290460948,294278745)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(37599335366209/5000000000000:ℚ), (22146541003171/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(89937610195971/10000000000000:ℚ), (66439623009513/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(229781615129/10000000000000:ℚ), (23086794311/1000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (11533/37500:ℚ) (229781615129,230867943110)) (right:=powerIntervalFromScaled (11533/37500:ℚ) (229781615129,230867943110)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(964163657081/10000000000000:ℚ), (484822680531/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(88967964834909/10000000000000:ℚ), (26383016472389/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (88967964834909/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell24Weight18Second (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((11533/37500 : ℝ)^p+(1433/37500 : ℝ)^p) (47/25 : ℝ)≤0 := by
  let v0 : ℝ := (11533/37500 : ℝ)
  have h0 : (⟨(11533/37500:ℚ), (11533/37500:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (11533/37500:ℚ)
  let v2 : ℝ := (1433/37500 : ℝ)
  have h2 : (⟨(1433/37500:ℚ), (1433/37500:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1433/37500:ℚ)
  let v4 : ℝ := (47/25 : ℝ)
  have h4 : (⟨(47/25:ℚ), (47/25:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47/25:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(299/250:ℚ), (6/5:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1049/250:ℚ), (21/5:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(229781615129/10000000000000:ℚ), (23086794311/1000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (11533/37500:ℚ) (229781615129,230867943110)) (right:=powerIntervalFromScaled (11533/37500:ℚ) (229781615129,230867943110)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(72615237/2500000000000:ℚ), (58855749/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1433/37500:ℚ) (290460948,294278745)) (right:=powerIntervalFromScaled (1433/37500:ℚ) (290460948,294278745)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(230072076077/10000000000000:ℚ), (46232444371/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(68791550747/2500000000000:ℚ), (138697333113/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(7519838027147/1000000000000:ℚ), (75388502668779/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (75198380271470,75388502668779)) (right:=powerIntervalFromScaled (47/25:ℚ) (75198380271470,75388502668779)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(19720775226193/625000000000:ℚ), (39578963901109/1250000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-79089136251471/2500000000000:ℚ), (-157627504476431/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-157627504476431/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell24Weight18Data : MinorBoxPowers := ⟨⟨(229781615129,230867943110),(229781615129,230867943110)⟩,⟨(75198380271470,75388502668779),(75198380271470,75388502668779)⟩,⟨(290460948,294278745),(290460948,294278745)⟩,⟨(5181823882281,5193191920847),(5181823882281,5193191920847)⟩,⟨(302341266881907,302580296943582),(303635461805771,303875815959640)⟩⟩

private theorem minor310Cell24Weight18 (p x y z : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(1433/37500:ℚ), (11533/37500:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(1433/37500:ℚ), (11533/37500:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(1433/37500 : ℝ)^p) : minorWeight p x y z≤(171765899/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(799/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(1433/37500:ℚ), (11533/37500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(1433/37500 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell24Weight18First p hp y hy)
  have boundY : minorWeight p (11533/37500 : ℝ) y (1433/37500 : ℝ)≤minorWeight p (11533/37500 : ℝ) (47/25 : ℝ) (1433/37500 : ℝ) := by
    rw [minorWeight_swap p (11533/37500 : ℝ) y,minorWeight_swap p (11533/37500 : ℝ) (47/25 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(47/25 : ℝ)) (by norm_num : 0≤(11533/37500 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell24Weight18Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell24Weight18Data) (by decide +kernel) hp
    (RatInterval.point_contains (11533/37500:ℚ)) (RatInterval.point_contains (47/25:ℚ)) (RatInterval.point_contains (1433/37500:ℚ))
  have exactUpper : ((minor310Cell24Weight18Data.range (RatInterval.point (11533/37500:ℚ)) (RatInterval.point (47/25:ℚ)) (RatInterval.point (1433/37500:ℚ))).hi:ℝ)≤
      (((171765899/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell24Weight19Corner0 : MinorBoxPowers := ⟨⟨(9319389212583,9320210380164),(9319389212583,9320210380164)⟩,⟨(9319389212583,9320210380164),(9319389212583,9320210380164)⟩,⟨(27193876963399,27227947021340),(27193876963399,27227947021340)⟩,⟨(9485071027987,9486742634525),(9485071027987,9486742634525)⟩,⟨(130459061725579,130536764928775),(130630606514852,130708451710673)⟩⟩
private theorem minor310Cell24Weight19Corner0Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (305431541/5000000000 : ℝ)≤minorWeight p (36683/37500 : ℝ) (36683/37500 : ℝ) (51283/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight19Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (36683/37500:ℚ))
    (RatInterval.point_contains (36683/37500:ℚ)) (RatInterval.point_contains (51283/37500:ℚ))
  have h0 : (((305431541/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight19Corner0.range
    (RatInterval.point (36683/37500:ℚ)) (RatInterval.point (36683/37500:ℚ))
    (RatInterval.point (51283/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight19Corner1 : MinorBoxPowers := ⟨⟨(9319389212583,9320210380164),(9319389212583,9320210380164)⟩,⟨(27193876963399,27227947021340),(27193876963399,27227947021340)⟩,⟨(27193876963399,27227947021340),(27193876963399,27227947021340)⟩,⟨(14162677865805,14179172303776),(14162677865805,14179172303776)⟩,⟨(227380355166377,227545090516879),(227795763036118,227960895806152)⟩⟩
private theorem minor310Cell24Weight19Corner1Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (305431541/5000000000 : ℝ)≤minorWeight p (36683/37500 : ℝ) (51283/37500 : ℝ) (51283/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight19Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (36683/37500:ℚ))
    (RatInterval.point_contains (51283/37500:ℚ)) (RatInterval.point_contains (51283/37500:ℚ))
  have h0 : (((305431541/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight19Corner1.range
    (RatInterval.point (36683/37500:ℚ)) (RatInterval.point (51283/37500:ℚ))
    (RatInterval.point (51283/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight19Corner2 : MinorBoxPowers := ⟨⟨(27193876963399,27227947021340),(27193876963399,27227947021340)⟩,⟨(9319389212583,9320210380164),(9319389212583,9320210380164)⟩,⟨(27193876963399,27227947021340),(27193876963399,27227947021340)⟩,⟨(14162677865805,14179172303776),(14162677865805,14179172303776)⟩,⟨(227380355166377,227545090516879),(227795763036118,227960895806152)⟩⟩
private theorem minor310Cell24Weight19Corner2Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (305431541/5000000000 : ℝ)≤minorWeight p (51283/37500 : ℝ) (36683/37500 : ℝ) (51283/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight19Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (51283/37500:ℚ))
    (RatInterval.point_contains (36683/37500:ℚ)) (RatInterval.point_contains (51283/37500:ℚ))
  have h0 : (((305431541/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight19Corner2.range
    (RatInterval.point (51283/37500:ℚ)) (RatInterval.point (36683/37500:ℚ))
    (RatInterval.point (51283/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight19Corner3 : MinorBoxPowers := ⟨⟨(27193876963399,27227947021340),(27193876963399,27227947021340)⟩,⟨(27193876963399,27227947021340),(27193876963399,27227947021340)⟩,⟨(27193876963399,27227947021340),(27193876963399,27227947021340)⟩,⟨(21143342036143,21196354421268),(21143342036143,21196354421268)⟩,⟨(345108463293947,345391898314133),(345838235523911,346122439397891)⟩⟩
private theorem minor310Cell24Weight19Corner3Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (305431541/5000000000 : ℝ)≤minorWeight p (51283/37500 : ℝ) (51283/37500 : ℝ) (51283/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight19Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (51283/37500:ℚ))
    (RatInterval.point_contains (51283/37500:ℚ)) (RatInterval.point_contains (51283/37500:ℚ))
  have h0 : (((305431541/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight19Corner3.range
    (RatInterval.point (51283/37500:ℚ)) (RatInterval.point (51283/37500:ℚ))
    (RatInterval.point (51283/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell24Weight19 (p x y z : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(36683/37500:ℚ), (51283/37500:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(36683/37500:ℚ), (51283/37500:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(36683/37500:ℚ), (51283/37500:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (305431541/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(799/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(36683/37500:ℚ), (51283/37500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell24Weight19Corner0Sound p hp) (minor310Cell24Weight19Corner1Sound p hp) (minor310Cell24Weight19Corner2Sound p hp) (minor310Cell24Weight19Corner3Sound p hp)


private def minor310Cell24Weight20Corner0 : MinorBoxPowers := ⟨⟨(3746330806926,3750931352190),(3746330806926,3750931352190)⟩,⟨(7792082548500,7794512858492),(7792082548500,7794512858492)⟩,⟨(12600316433380,12603962013542),(12600316433380,12603962013542)⟩,⟨(6301912598703,6311619380658),(6301912598703,6311619380658)⟩,⟨(44226328498771,44241574272906),(44259335179204,44274599988723)⟩⟩
private theorem minor310Cell24Weight20Corner0Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (627344881/5000000000 : ℝ)≤minorWeight p (6898/9375 : ℝ) (37/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight20Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (6898/9375:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((627344881/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight20Corner0.range
    (RatInterval.point (6898/9375:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight20Corner1 : MinorBoxPowers := ⟨⟨(3746330806926,3750931352190),(3746330806926,3750931352190)⟩,⟨(12600316433380,12603962013542),(12600316433380,12603962013542)⟩,⟨(12600316433380,12603962013542),(12600316433380,12603962013542)⟩,⟨(7547314601565,7554397134586),(7547314601565,7554397134586)⟩,⟨(60086173895061,60111157344001),(60127824381995,60152834811927)⟩⟩
private theorem minor310Cell24Weight20Corner1Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (627344881/5000000000 : ℝ)≤minorWeight p (6898/9375 : ℝ) (43/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight20Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (6898/9375:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((627344881/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight20Corner1.range
    (RatInterval.point (6898/9375:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight20Corner2 : MinorBoxPowers := ⟨⟨(7616978030345,7619570199380),(7616978030345,7619570199380)⟩,⟨(7792082548500,7794512858492),(7792082548500,7794512858492)⟩,⟨(12600316433380,12603962013542),(12600316433380,12603962013542)⟩,⟨(8223157204944,8228521298374),(8223157204944,8228521298374)⟩,⟨(56839418226577,56862319428639),(56869097777542,56892017822837)⟩⟩
private theorem minor310Cell24Weight20Corner2Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (627344881/5000000000 : ℝ)≤minorWeight p (17221/18750 : ℝ) (37/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight20Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (17221/18750:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((627344881/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight20Corner2.range
    (RatInterval.point (17221/18750:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight20Corner3 : MinorBoxPowers := ⟨⟨(7616978030345,7619570199380),(7616978030345,7619570199380)⟩,⟨(12600316433380,12603962013542),(12600316433380,12603962013542)⟩,⟨(12600316433380,12603962013542),(12600316433380,12603962013542)⟩,⟨(9848241065199,9848743083084),(9848241065199,9848743083084)⟩,⟨(74255502417845,74290023803637),(74293234692847,74327782373947)⟩⟩
private theorem minor310Cell24Weight20Corner3Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (627344881/5000000000 : ℝ)≤minorWeight p (17221/18750 : ℝ) (43/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight20Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (17221/18750:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((627344881/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight20Corner3.range
    (RatInterval.point (17221/18750:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell24Weight20 (p x y z : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(6898/9375:ℚ), (17221/18750:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (627344881/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(799/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell24Weight20Corner0Sound p hp) (minor310Cell24Weight20Corner1Sound p hp) (minor310Cell24Weight20Corner2Sound p hp) (minor310Cell24Weight20Corner3Sound p hp)


private def minor310Cell24Weight21Corner0 : MinorBoxPowers := ⟨⟨(7792082548500,7794512858492),(7792082548500,7794512858492)⟩,⟨(7792082548500,7794512858492),(7792082548500,7794512858492)⟩,⟨(7616978030345,7619570199380),(7616978030345,7619570199380)⟩,⟨(8293544104972,8298718338233),(8293544104972,8298718338233)⟩,⟨(41367009725134,41380628657714),(41389430706037,41403062220962)⟩⟩
private theorem minor310Cell24Weight21Corner0Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (799738263/5000000000 : ℝ)≤minorWeight p (37/40 : ℝ) (37/40 : ℝ) (17221/18750 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight21Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (37/40:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (17221/18750:ℚ))
  have h0 : (((799738263/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight21Corner0.range
    (RatInterval.point (37/40:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (17221/18750:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight21Corner1 : MinorBoxPowers := ⟨⟨(7792082548500,7794512858492),(7792082548500,7794512858492)⟩,⟨(12600316433380,12603962013542),(12600316433380,12603962013542)⟩,⟨(7616978030345,7619570199380),(7616978030345,7619570199380)⟩,⟨(9932538025846,9932762141394),(9932538025846,9932762141394)⟩,⟨(56839418226577,56862319428639),(56869097777542,56892017822837)⟩⟩
private theorem minor310Cell24Weight21Corner1Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (799738263/5000000000 : ℝ)≤minorWeight p (37/40 : ℝ) (43/40 : ℝ) (17221/18750 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight21Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (37/40:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (17221/18750:ℚ))
  have h0 : (((799738263/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight21Corner1.range
    (RatInterval.point (37/40:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (17221/18750:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight21Corner2 : MinorBoxPowers := ⟨⟨(12600316433380,12603962013542),(12600316433380,12603962013542)⟩,⟨(7792082548500,7794512858492),(7792082548500,7794512858492)⟩,⟨(7616978030345,7619570199380),(7616978030345,7619570199380)⟩,⟨(9932538025846,9932762141394),(9932538025846,9932762141394)⟩,⟨(56839418226577,56862319428639),(56869097777542,56892017822837)⟩⟩
private theorem minor310Cell24Weight21Corner2Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (799738263/5000000000 : ℝ)≤minorWeight p (43/40 : ℝ) (37/40 : ℝ) (17221/18750 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight21Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (43/40:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (17221/18750:ℚ))
  have h0 : (((799738263/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight21Corner2.range
    (RatInterval.point (43/40:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (17221/18750:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight21Corner3 : MinorBoxPowers := ⟨⟨(12600316433380,12603962013542),(12600316433380,12603962013542)⟩,⟨(12600316433380,12603962013542),(12600316433380,12603962013542)⟩,⟨(7616978030345,7619570199380),(7616978030345,7619570199380)⟩,⟨(11888554320845,11895434615916),(11888554320845,11895434615916)⟩,⟨(74255502417845,74290023803637),(74293234692847,74327782373947)⟩⟩
private theorem minor310Cell24Weight21Corner3Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (799738263/5000000000 : ℝ)≤minorWeight p (43/40 : ℝ) (43/40 : ℝ) (17221/18750 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight21Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (43/40:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (17221/18750:ℚ))
  have h0 : (((799738263/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight21Corner3.range
    (RatInterval.point (43/40:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (17221/18750:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell24Weight21 (p x y z : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(6898/9375:ℚ), (17221/18750:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (799738263/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(799/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(6898/9375:ℚ), (17221/18750:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell24Weight21Corner0Sound p hp) (minor310Cell24Weight21Corner1Sound p hp) (minor310Cell24Weight21Corner2Sound p hp) (minor310Cell24Weight21Corner3Sound p hp)


private theorem minor310Cell24Weight22First (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(491/75000:ℚ), (25441/75000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(37/20 : ℝ)^p) (25441/75000 : ℝ) := by
  let v0 : ℝ := (37/20 : ℝ)
  have h0 : (⟨(37/20:ℚ), (37/20:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37/20:ℚ)
  let v2 : ℝ := (25441/75000 : ℝ)
  have h2 : (⟨(25441/75000:ℚ), (25441/75000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (25441/75000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(299/250:ℚ), (6/5:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1049/250:ℚ), (21/5:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(256569/2500000000000:ℚ), (78946238747/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (491/75000:ℚ) (1026276,1047132)) (right:=powerIntervalFromScaled (25441/75000:ℚ) (314422290147,315784954988)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(17857507970867/2500000000000:ℚ), (71606019243719/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (71430031883468,71606019243719)) (right:=powerIntervalFromScaled (37/20:ℚ) (71430031883468,71606019243719)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(4464377056859/625000000000:ℚ), (71921804198707/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(85430319360053/10000000000000:ℚ), (86306165038449/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(314422290147/10000000000000:ℚ), (78946238747/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (25441/75000:ℚ) (314422290147,315784954988)) (right:=powerIntervalFromScaled (25441/75000:ℚ) (314422290147,315784954988)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(82457245591/625000000000:ℚ), (26525936219/200000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(84104022549103/10000000000000:ℚ), (84986849108993/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (84104022549103/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell24Weight22Second (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((25441/75000 : ℝ)^p+(37/20 : ℝ)^p) (25441/75000 : ℝ) := by
  let v0 : ℝ := (25441/75000 : ℝ)
  have h0 : (⟨(25441/75000:ℚ), (25441/75000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (25441/75000:ℚ)
  let v2 : ℝ := (37/20 : ℝ)
  have h2 : (⟨(37/20:ℚ), (37/20:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37/20:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(299/250:ℚ), (6/5:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1049/250:ℚ), (21/5:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(314422290147/10000000000000:ℚ), (78946238747/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (25441/75000:ℚ) (314422290147,315784954988)) (right:=powerIntervalFromScaled (25441/75000:ℚ) (314422290147,315784954988)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(17857507970867/2500000000000:ℚ), (71606019243719/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (71430031883468,71606019243719)) (right:=powerIntervalFromScaled (37/20:ℚ) (71430031883468,71606019243719)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(14348890834723/2000000000000:ℚ), (71921804198707/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(85806367191643/10000000000000:ℚ), (86306165038449/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(82457245591/625000000000:ℚ), (26525936219/200000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(84480070380693/10000000000000:ℚ), (84986849108993/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (84480070380693/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell24Weight22Data : MinorBoxPowers := ⟨⟨(314422290147,315784954988),(314422290147,315784954988)⟩,⟨(314422290147,315784954988),(314422290147,315784954988)⟩,⟨(71430031883468,71606019243719),(71430031883468,71606019243719)⟩,⟨(746680818678,753166876010),(746680818678,753166876010)⟩,⟨(279905981780063,280122267537661),(281078158209400,281295622236256)⟩⟩

private theorem minor310Cell24Weight22 (p x y z : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(491/75000:ℚ), (25441/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(491/75000:ℚ), (25441/75000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(37/20 : ℝ)^p) : minorWeight p x y z≤(26907853/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(799/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(491/75000:ℚ), (25441/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(491/75000:ℚ), (25441/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(37/20 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell24Weight22First p hp y hy)
  have boundY : minorWeight p (25441/75000 : ℝ) y (37/20 : ℝ)≤minorWeight p (25441/75000 : ℝ) (25441/75000 : ℝ) (37/20 : ℝ) := by
    rw [minorWeight_swap p (25441/75000 : ℝ) y,minorWeight_swap p (25441/75000 : ℝ) (25441/75000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(25441/75000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell24Weight22Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell24Weight22Data) (by decide +kernel) hp
    (RatInterval.point_contains (25441/75000:ℚ)) (RatInterval.point_contains (25441/75000:ℚ)) (RatInterval.point_contains (37/20:ℚ))
  have exactUpper : ((minor310Cell24Weight22Data.range (RatInterval.point (25441/75000:ℚ)) (RatInterval.point (25441/75000:ℚ)) (RatInterval.point (37/20:ℚ))).hi:ℝ)≤
      (((26907853/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell24Weight23First (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(491/75000 : ℝ)^p) (25441/75000 : ℝ) := by
  let v0 : ℝ := (491/75000 : ℝ)
  have h0 : (⟨(491/75000:ℚ), (491/75000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (491/75000:ℚ)
  let v2 : ℝ := (25441/75000 : ℝ)
  have h2 : (⟨(25441/75000:ℚ), (25441/75000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (25441/75000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(299/250:ℚ), (6/5:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1049/250:ℚ), (21/5:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(17857507970867/2500000000000:ℚ), (11582520345119/1000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (71430031883468,71606019243719)) (right:=powerIntervalFromScaled (43/20:ℚ) (115471103957175,115825203451190)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(256569/2500000000000:ℚ), (261783/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (491/75000:ℚ) (1026276,1047132)) (right:=powerIntervalFromScaled (491/75000:ℚ) (1026276,1047132)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(4464377056859/625000000000:ℚ), (57912602249161/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(85430319360053/10000000000000:ℚ), (138990245397987/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(314422290147/10000000000000:ℚ), (78946238747/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (25441/75000:ℚ) (314422290147,315784954988)) (right:=powerIntervalFromScaled (25441/75000:ℚ) (314422290147,315784954988)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(82457245591/625000000000:ℚ), (26525936219/200000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(84104022549103/10000000000000:ℚ), (137670929468531/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (84104022549103/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell24Weight23Second (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((25441/75000 : ℝ)^p+(491/75000 : ℝ)^p) (37/20 : ℝ)≤0 := by
  let v0 : ℝ := (25441/75000 : ℝ)
  have h0 : (⟨(25441/75000:ℚ), (25441/75000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (25441/75000:ℚ)
  let v2 : ℝ := (491/75000 : ℝ)
  have h2 : (⟨(491/75000:ℚ), (491/75000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (491/75000:ℚ)
  let v4 : ℝ := (37/20 : ℝ)
  have h4 : (⟨(37/20:ℚ), (37/20:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37/20:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(299/250:ℚ), (6/5:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1049/250:ℚ), (21/5:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(314422290147/10000000000000:ℚ), (78946238747/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (25441/75000:ℚ) (314422290147,315784954988)) (right:=powerIntervalFromScaled (25441/75000:ℚ) (314422290147,315784954988)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(256569/2500000000000:ℚ), (261783/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (491/75000:ℚ) (1026276,1047132)) (right:=powerIntervalFromScaled (491/75000:ℚ) (1026276,1047132)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(314423316423/10000000000000:ℚ), (7894650053/250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(376050286441/10000000000000:ℚ), (23683950159/625000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(17857507970867/2500000000000:ℚ), (71606019243719/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (71430031883468,71606019243719)) (right:=powerIntervalFromScaled (37/20:ℚ) (71430031883468,71606019243719)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(299720413783031/10000000000000:ℚ), (15037264041181/500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-300369230537179/10000000000000:ℚ), (-299341470580487/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-299341470580487/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell24Weight23Data : MinorBoxPowers := ⟨⟨(314422290147,315784954988),(314422290147,315784954988)⟩,⟨(71430031883468,71606019243719),(71430031883468,71606019243719)⟩,⟨(1026276,1047132),(1026276,1047132)⟩,⟨(5717070813643,5727736006949),(5717070813643,5727736006949)⟩,⟨(277848538388922,278062758766155),(279008284081922,279223668245695)⟩⟩

private theorem minor310Cell24Weight23 (p x y z : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(491/75000:ℚ), (25441/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(491/75000:ℚ), (25441/75000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(491/75000 : ℝ)^p) : minorWeight p x y z≤(206145983/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(799/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(491/75000:ℚ), (25441/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(491/75000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell24Weight23First p hp y hy)
  have boundY : minorWeight p (25441/75000 : ℝ) y (491/75000 : ℝ)≤minorWeight p (25441/75000 : ℝ) (37/20 : ℝ) (491/75000 : ℝ) := by
    rw [minorWeight_swap p (25441/75000 : ℝ) y,minorWeight_swap p (25441/75000 : ℝ) (37/20 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(37/20 : ℝ)) (by norm_num : 0≤(25441/75000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell24Weight23Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell24Weight23Data) (by decide +kernel) hp
    (RatInterval.point_contains (25441/75000:ℚ)) (RatInterval.point_contains (37/20:ℚ)) (RatInterval.point_contains (491/75000:ℚ))
  have exactUpper : ((minor310Cell24Weight23Data.range (RatInterval.point (25441/75000:ℚ)) (RatInterval.point (37/20:ℚ)) (RatInterval.point (491/75000:ℚ))).hi:ℝ)≤
      (((206145983/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private def minor310Cell24Weight24Corner0 : MinorBoxPowers := ⟨⟨(7969934857239,7972195738041),(7969934857239,7972195738041)⟩,⟨(7969934857239,7972195738041),(7969934857239,7972195738041)⟩,⟨(30272320190129,30314315619573),(30272320190129,30314315619573)⟩,⟨(8435116376011,8439902738253),(8435116376011,8439902738253)⟩,⟨(132286851927444,132366070724200),(132511584940094,132590990490381)⟩⟩
private theorem minor310Cell24Weight24Corner0Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (539360073/10000000000 : ℝ)≤minorWeight p (34933/37500 : ℝ) (34933/37500 : ℝ) (53033/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight24Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (34933/37500:ℚ))
    (RatInterval.point_contains (34933/37500:ℚ)) (RatInterval.point_contains (53033/37500:ℚ))
  have h0 : (((539360073/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight24Corner0.range
    (RatInterval.point (34933/37500:ℚ)) (RatInterval.point (34933/37500:ℚ))
    (RatInterval.point (53033/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight24Corner1 : MinorBoxPowers := ⟨⟨(7969934857239,7972195738041),(7969934857239,7972195738041)⟩,⟨(30272320190129,30314315619573),(30272320190129,30314315619573)⟩,⟨(30272320190129,30314315619573),(30272320190129,30314315619573)⟩,⟨(13905434835696,13920776227732),(13905434835696,13920776227732)⟩,⟨(257073242207599,257266809857293),(257619468557161,257813574356029)⟩⟩
private theorem minor310Cell24Weight24Corner1Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (539360073/10000000000 : ℝ)≤minorWeight p (34933/37500 : ℝ) (53033/37500 : ℝ) (53033/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight24Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (34933/37500:ℚ))
    (RatInterval.point_contains (53033/37500:ℚ)) (RatInterval.point_contains (53033/37500:ℚ))
  have h0 : (((539360073/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight24Corner1.range
    (RatInterval.point (34933/37500:ℚ)) (RatInterval.point (53033/37500:ℚ))
    (RatInterval.point (53033/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight24Corner2 : MinorBoxPowers := ⟨⟨(30272320190129,30314315619573),(30272320190129,30314315619573)⟩,⟨(7969934857239,7972195738041),(7969934857239,7972195738041)⟩,⟨(30272320190129,30314315619573),(30272320190129,30314315619573)⟩,⟨(13905434835696,13920776227732),(13905434835696,13920776227732)⟩,⟨(257073242207599,257266809857293),(257619468557161,257813574356029)⟩⟩
private theorem minor310Cell24Weight24Corner2Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (539360073/10000000000 : ℝ)≤minorWeight p (53033/37500 : ℝ) (34933/37500 : ℝ) (53033/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight24Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (53033/37500:ℚ))
    (RatInterval.point_contains (34933/37500:ℚ)) (RatInterval.point_contains (53033/37500:ℚ))
  have h0 : (((539360073/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight24Corner2.range
    (RatInterval.point (53033/37500:ℚ)) (RatInterval.point (34933/37500:ℚ))
    (RatInterval.point (53033/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight24Corner3 : MinorBoxPowers := ⟨⟨(30272320190129,30314315619573),(30272320190129,30314315619573)⟩,⟨(30272320190129,30314315619573),(30272320190129,30314315619573)⟩,⟨(30272320190129,30314315619573),(30272320190129,30314315619573)⟩,⟨(22910349084174,22973958170115),(22910349084174,22973958170115)⟩,⟨(413553782750946,413910792035697),(414522146077027,414880216269916)⟩⟩
private theorem minor310Cell24Weight24Corner3Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (539360073/10000000000 : ℝ)≤minorWeight p (53033/37500 : ℝ) (53033/37500 : ℝ) (53033/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight24Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (53033/37500:ℚ))
    (RatInterval.point_contains (53033/37500:ℚ)) (RatInterval.point_contains (53033/37500:ℚ))
  have h0 : (((539360073/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight24Corner3.range
    (RatInterval.point (53033/37500:ℚ)) (RatInterval.point (53033/37500:ℚ))
    (RatInterval.point (53033/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell24Weight24 (p x y z : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(34933/37500:ℚ), (53033/37500:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(34933/37500:ℚ), (53033/37500:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(34933/37500:ℚ), (53033/37500:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (539360073/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(799/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(34933/37500:ℚ), (53033/37500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell24Weight24Corner0Sound p hp) (minor310Cell24Weight24Corner1Sound p hp) (minor310Cell24Weight24Corner2Sound p hp) (minor310Cell24Weight24Corner3Sound p hp)


private def minor310Cell24Weight25Corner0 : MinorBoxPowers := ⟨⟨(3481483776592,3486078563296),(3481483776592,3486078563296)⟩,⟨(7394902553200,7397692752599),(7394902553200,7397692752599)⟩,⟨(13170888931578,13175429861652),(13170888931578,13175429861652)⟩,⟨(6011893959338,6022099691263),(6011893959338,6022099691263)⟩,⟨(43944003772525,43959086960207),(43980777918825,43995882260396)⟩⟩
private theorem minor310Cell24Weight25Corner0Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (590059267/5000000000 : ℝ)≤minorWeight p (8989/12500 : ℝ) (91/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight25Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (8989/12500:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((590059267/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight25Corner0.range
    (RatInterval.point (8989/12500:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight25Corner1 : MinorBoxPowers := ⟨⟨(3481483776592,3486078563296),(3481483776592,3486078563296)⟩,⟨(13170888931578,13175429861652),(13170888931578,13175429861652)⟩,⟨(13170888931578,13175429861652),(13170888931578,13175429861652)⟩,⟨(7465749922532,7473026580289),(7465749922532,7473026580289)⟩,⟨(63186775201095,63213785202617),(63235669949225,63262712195692)⟩⟩
private theorem minor310Cell24Weight25Corner1Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (590059267/5000000000 : ℝ)≤minorWeight p (8989/12500 : ℝ) (109/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight25Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (8989/12500:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((590059267/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight25Corner1.range
    (RatInterval.point (8989/12500:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight25Corner2 : MinorBoxPowers := ⟨⟨(8068178649423,8070343807002),(8068178649423,8070343807002)⟩,⟨(7394902553200,7397692752599),(7394902553200,7397692752599)⟩,⟨(13170888931578,13175429861652),(13170888931578,13175429861652)⟩,⟨(8239303212938,8244623930865),(8239303212938,8244623930865)⟩,⟨(58994150620610,59018429065787),(59027162770616,59051462459940)⟩⟩
private theorem minor310Cell24Weight25Corner2Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (590059267/5000000000 : ℝ)≤minorWeight p (11689/12500 : ℝ) (91/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight25Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (11689/12500:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((590059267/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight25Corner2.range
    (RatInterval.point (11689/12500:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight25Corner3 : MinorBoxPowers := ⟨⟨(8068178649423,8070343807002),(8068178649423,8070343807002)⟩,⟨(13170888931578,13175429861652),(13170888931578,13175429861652)⟩,⟨(13170888931578,13175429861652),(13170888931578,13175429861652)⟩,⟨(10231031855751,10231813425149),(10231031855751,10231813425149)⟩,⟨(80434905186861,80473790642307),(80479264997788,80518182190062)⟩⟩
private theorem minor310Cell24Weight25Corner3Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (590059267/5000000000 : ℝ)≤minorWeight p (11689/12500 : ℝ) (109/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight25Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (11689/12500:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((590059267/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight25Corner3.range
    (RatInterval.point (11689/12500:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell24Weight25 (p x y z : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(8989/12500:ℚ), (11689/12500:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (590059267/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(799/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell24Weight25Corner0Sound p hp) (minor310Cell24Weight25Corner1Sound p hp) (minor310Cell24Weight25Corner2Sound p hp) (minor310Cell24Weight25Corner3Sound p hp)


private def minor310Cell24Weight26Corner0 : MinorBoxPowers := ⟨⟨(7394902553200,7397692752599),(7394902553200,7397692752599)⟩,⟨(7394902553200,7397692752599),(7394902553200,7397692752599)⟩,⟨(8068178649423,8070343807002),(8068178649423,8070343807002)⟩,⟨(7974424334174,7980443191480),(7974424334174,7980443191480)⟩,⟨(40340015881240,40353061525428),(40363080401788,40376138855050)⟩⟩
private theorem minor310Cell24Weight26Corner0Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (1526265971/10000000000 : ℝ)≤minorWeight p (91/100 : ℝ) (91/100 : ℝ) (11689/12500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight26Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (91/100:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (11689/12500:ℚ))
  have h0 : (((1526265971/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight26Corner0.range
    (RatInterval.point (91/100:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (11689/12500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight26Corner1 : MinorBoxPowers := ⟨⟨(7394902553200,7397692752599),(7394902553200,7397692752599)⟩,⟨(13170888931578,13175429861652),(13170888931578,13175429861652)⟩,⟨(8068178649423,8070343807002),(8068178649423,8070343807002)⟩,⟨(9902878902682,9903201067718),(9902878902682,9903201067718)⟩,⟨(58994150620610,59018429065787),(59027162770616,59051462459940)⟩⟩
private theorem minor310Cell24Weight26Corner1Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (1526265971/10000000000 : ℝ)≤minorWeight p (91/100 : ℝ) (109/100 : ℝ) (11689/12500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight26Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (91/100:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (11689/12500:ℚ))
  have h0 : (((1526265971/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight26Corner1.range
    (RatInterval.point (91/100:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (11689/12500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight26Corner2 : MinorBoxPowers := ⟨⟨(13170888931578,13175429861652),(13170888931578,13175429861652)⟩,⟨(7394902553200,7397692752599),(7394902553200,7397692752599)⟩,⟨(8068178649423,8070343807002),(8068178649423,8070343807002)⟩,⟨(9902878902682,9903201067718),(9902878902682,9903201067718)⟩,⟨(58994150620610,59018429065787),(59027162770616,59051462459940)⟩⟩
private theorem minor310Cell24Weight26Corner2Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (1526265971/10000000000 : ℝ)≤minorWeight p (109/100 : ℝ) (91/100 : ℝ) (11689/12500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight26Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (109/100:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (11689/12500:ℚ))
  have h0 : (((1526265971/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight26Corner2.range
    (RatInterval.point (109/100:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (11689/12500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight26Corner3 : MinorBoxPowers := ⟨⟨(13170888931578,13175429861652),(13170888931578,13175429861652)⟩,⟨(13170888931578,13175429861652),(13170888931578,13175429861652)⟩,⟨(8068178649423,8070343807002),(8068178649423,8070343807002)⟩,⟨(12289216154352,12297691526265),(12289216154352,12297691526265)⟩,⟨(80434905186861,80473790642307),(80479264997788,80518182190062)⟩⟩
private theorem minor310Cell24Weight26Corner3Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (1526265971/10000000000 : ℝ)≤minorWeight p (109/100 : ℝ) (109/100 : ℝ) (11689/12500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight26Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (109/100:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (11689/12500:ℚ))
  have h0 : (((1526265971/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight26Corner3.range
    (RatInterval.point (109/100:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (11689/12500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell24Weight26 (p x y z : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(8989/12500:ℚ), (11689/12500:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1526265971/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(799/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(8989/12500:ℚ), (11689/12500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell24Weight26Corner0Sound p hp) (minor310Cell24Weight26Corner1Sound p hp) (minor310Cell24Weight26Corner2Sound p hp) (minor310Cell24Weight26Corner3Sound p hp)


private theorem minor310Cell24Weight27First (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (1159/3125:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(91/50 : ℝ)^p) (1159/3125 : ℝ) := by
  let v0 : ℝ := (91/50 : ℝ)
  have h0 : (⟨(91/50:ℚ), (91/50:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (91/50:ℚ)
  let v2 : ℝ := (1159/3125 : ℝ)
  have h2 : (⟨(1159/3125:ℚ), (1159/3125:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1159/3125:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(299/250:ℚ), (6/5:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1049/250:ℚ), (21/5:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (420020020751/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (1159/3125:ℚ) (418356889851,420020020751)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(13558703122969/2000000000000:ℚ), (67956099185813/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (67793515614845,67956099185813)) (right:=powerIntervalFromScaled (91/50:ℚ) (67793515614845,67956099185813)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(13558703122969/2000000000000:ℚ), (17094029801641/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(40540522337677/5000000000000:ℚ), (82051343047877/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(418356889851/10000000000000:ℚ), (420020020751/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1159/3125:ℚ) (418356889851,420020020751)) (right:=powerIntervalFromScaled (1159/3125:ℚ) (418356889851,420020020751)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(877712754907/5000000000000:ℚ), (352816817431/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(79316960588199/10000000000000:ℚ), (80295917538063/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (79316960588199/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell24Weight27Second (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((1159/3125 : ℝ)^p+(91/50 : ℝ)^p) (1159/3125 : ℝ) := by
  let v0 : ℝ := (1159/3125 : ℝ)
  have h0 : (⟨(1159/3125:ℚ), (1159/3125:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1159/3125:ℚ)
  let v2 : ℝ := (91/50 : ℝ)
  have h2 : (⟨(91/50:ℚ), (91/50:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (91/50:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(299/250:ℚ), (6/5:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1049/250:ℚ), (21/5:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(418356889851/10000000000000:ℚ), (420020020751/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1159/3125:ℚ) (418356889851,420020020751)) (right:=powerIntervalFromScaled (1159/3125:ℚ) (418356889851,420020020751)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(13558703122969/2000000000000:ℚ), (67956099185813/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (67793515614845,67956099185813)) (right:=powerIntervalFromScaled (91/50:ℚ) (67793515614845,67956099185813)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(8526484063087/1250000000000:ℚ), (17094029801641/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(2549418734863/312500000000:ℚ), (82051343047877/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(877712754907/5000000000000:ℚ), (352816817431/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(79817315428461/10000000000000:ℚ), (80295917538063/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (79817315428461/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell24Weight27Data : MinorBoxPowers := ⟨⟨(418356889851,420020020751),(418356889851,420020020751)⟩,⟨(418356889851,420020020751),(418356889851,420020020751)⟩,⟨(67793515614845,67956099185813),(67793515614845,67956099185813)⟩,⟨(925039321909,932408721126),(925039321909,932408721126)⟩,⟨(257805779953681,258000069370411),(258858112226277,259053439347523)⟩⟩

private theorem minor310Cell24Weight27 (p x y z : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (1159/3125:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (1159/3125:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(91/50 : ℝ)^p) : minorWeight p x y z≤(361671/100000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(799/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (1159/3125:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (1159/3125:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(91/50 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell24Weight27First p hp y hy)
  have boundY : minorWeight p (1159/3125 : ℝ) y (91/50 : ℝ)≤minorWeight p (1159/3125 : ℝ) (1159/3125 : ℝ) (91/50 : ℝ) := by
    rw [minorWeight_swap p (1159/3125 : ℝ) y,minorWeight_swap p (1159/3125 : ℝ) (1159/3125 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(1159/3125 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell24Weight27Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell24Weight27Data) (by decide +kernel) hp
    (RatInterval.point_contains (1159/3125:ℚ)) (RatInterval.point_contains (1159/3125:ℚ)) (RatInterval.point_contains (91/50:ℚ))
  have exactUpper : ((minor310Cell24Weight27Data.range (RatInterval.point (1159/3125:ℚ)) (RatInterval.point (1159/3125:ℚ)) (RatInterval.point (91/50:ℚ))).hi:ℝ)≤
      (((361671/100000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell24Weight28First (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (1159/3125 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (1159/3125 : ℝ)
  have h2 : (⟨(1159/3125:ℚ), (1159/3125:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1159/3125:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(299/250:ℚ), (6/5:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1049/250:ℚ), (21/5:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(13558703122969/2000000000000:ℚ), (60538378433827/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (67793515614845,67956099185813)) (right:=powerIntervalFromScaled (109/50:ℚ) (120699912027419,121076756867654)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(13558703122969/2000000000000:ℚ), (15134594608457/1250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(40540522337677/5000000000000:ℚ), (36323027060297/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(418356889851/10000000000000:ℚ), (420020020751/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1159/3125:ℚ) (418356889851,420020020751)) (right:=powerIntervalFromScaled (1159/3125:ℚ) (418356889851,420020020751)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(877712754907/5000000000000:ℚ), (352816817431/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(79316960588199/10000000000000:ℚ), (71768341365687/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (79316960588199/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell24Weight28Second (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((1159/3125 : ℝ)^p+(0 : ℝ)^p) (91/50 : ℝ)≤0 := by
  let v0 : ℝ := (1159/3125 : ℝ)
  have h0 : (⟨(1159/3125:ℚ), (1159/3125:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1159/3125:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (91/50 : ℝ)
  have h4 : (⟨(91/50:ℚ), (91/50:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (91/50:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(299/250:ℚ), (6/5:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1049/250:ℚ), (21/5:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(418356889851/10000000000000:ℚ), (420020020751/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1159/3125:ℚ) (418356889851,420020020751)) (right:=powerIntervalFromScaled (1159/3125:ℚ) (418356889851,420020020751)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(418356889851/10000000000000:ℚ), (420020020753/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(500354840261/10000000000000:ℚ), (63003003113/1250000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(13558703122969/2000000000000:ℚ), (67956099185813/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (67793515614845,67956099185813)) (right:=powerIntervalFromScaled (91/50:ℚ) (67793515614845,67956099185813)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(284461591519889/10000000000000:ℚ), (57083123316083/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-142457630870077/5000000000000:ℚ), (-56791513498997/2000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-56791513498997/2000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell24Weight28Data : MinorBoxPowers := ⟨⟨(418356889851,420020020751),(418356889851,420020020751)⟩,⟨(67793515614845,67956099185813),(67793515614845,67956099185813)⟩,⟨(0,2),(0,2)⟩,⟨(6239729497633,6249547071578),(6239729497633,6249547071578)⟩,⟨(255159984989294,255351669801146),(256197397293151,256390102611638)⟩⟩

private theorem minor310Cell24Weight28 (p x y z : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (1159/3125:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (1159/3125:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(244926613/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(799/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (1159/3125:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell24Weight28First p hp y hy)
  have boundY : minorWeight p (1159/3125 : ℝ) y (0 : ℝ)≤minorWeight p (1159/3125 : ℝ) (91/50 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (1159/3125 : ℝ) y,minorWeight_swap p (1159/3125 : ℝ) (91/50 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(91/50 : ℝ)) (by norm_num : 0≤(1159/3125 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell24Weight28Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell24Weight28Data) (by decide +kernel) hp
    (RatInterval.point_contains (1159/3125:ℚ)) (RatInterval.point_contains (91/50:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell24Weight28Data.range (RatInterval.point (1159/3125:ℚ)) (RatInterval.point (91/50:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((244926613/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell24Weight29Corner0 : MinorBoxPowers := ⟨⟨(6761297006728,6764605529976),(6761297006728,6764605529976)⟩,⟨(6761297006728,6764605529976),(6761297006728,6764605529976)⟩,⟨(33582117814946,33633072161151),(33582117814946,33633072161151)⟩,⟨(7456285184622,7463584177281),(7456285184622,7463584177281)⟩,⟨(136625840897411,136708680879612),(136907679606209,136990755919178)⟩⟩
private theorem minor310Cell24Weight29Corner0Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (231840719/5000000000 : ℝ)≤minorWeight p (11061/12500 : ℝ) (11061/12500 : ℝ) (18261/12500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight29Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (11061/12500:ℚ))
    (RatInterval.point_contains (11061/12500:ℚ)) (RatInterval.point_contains (18261/12500:ℚ))
  have h0 : (((231840719/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight29Corner0.range
    (RatInterval.point (11061/12500:ℚ)) (RatInterval.point (11061/12500:ℚ))
    (RatInterval.point (18261/12500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight29Corner1 : MinorBoxPowers := ⟨⟨(6761297006728,6764605529976),(6761297006728,6764605529976)⟩,⟨(33582117814946,33633072161151),(33582117814946,33633072161151)⟩,⟨(33582117814946,33633072161151),(33582117814946,33633072161151)⟩,⟨(13594170470097,13608138079454),(13594170470097,13608138079454)⟩,⟨(292247535568553,292476283272003),(292949634948473,293179095285549)⟩⟩
private theorem minor310Cell24Weight29Corner1Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (231840719/5000000000 : ℝ)≤minorWeight p (11061/12500 : ℝ) (18261/12500 : ℝ) (18261/12500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight29Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (11061/12500:ℚ))
    (RatInterval.point_contains (18261/12500:ℚ)) (RatInterval.point_contains (18261/12500:ℚ))
  have h0 : (((231840719/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight29Corner1.range
    (RatInterval.point (11061/12500:ℚ)) (RatInterval.point (18261/12500:ℚ))
    (RatInterval.point (18261/12500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight29Corner2 : MinorBoxPowers := ⟨⟨(33582117814946,33633072161151),(33582117814946,33633072161151)⟩,⟨(6761297006728,6764605529976),(6761297006728,6764605529976)⟩,⟨(33582117814946,33633072161151),(33582117814946,33633072161151)⟩,⟨(13594170470097,13608138079454),(13594170470097,13608138079454)⟩,⟨(292247535568553,292476283272003),(292949634948473,293179095285549)⟩⟩
private theorem minor310Cell24Weight29Corner2Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (231840719/5000000000 : ℝ)≤minorWeight p (18261/12500 : ℝ) (11061/12500 : ℝ) (18261/12500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight29Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (18261/12500:ℚ))
    (RatInterval.point_contains (11061/12500:ℚ)) (RatInterval.point_contains (18261/12500:ℚ))
  have h0 : (((231840719/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight29Corner2.range
    (RatInterval.point (18261/12500:ℚ)) (RatInterval.point (11061/12500:ℚ))
    (RatInterval.point (18261/12500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight29Corner3 : MinorBoxPowers := ⟨⟨(33582117814946,33633072161151),(33582117814946,33633072161151)⟩,⟨(33582117814946,33633072161151),(33582117814946,33633072161151)⟩,⟨(33582117814946,33633072161151),(33582117814946,33633072161151)⟩,⟨(24760418906063,24835614170357),(24760418906063,24835614170357)⟩,⟨(492671144883566,493116465174595),(493932971504347,494379725509231)⟩⟩
private theorem minor310Cell24Weight29Corner3Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (231840719/5000000000 : ℝ)≤minorWeight p (18261/12500 : ℝ) (18261/12500 : ℝ) (18261/12500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight29Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (18261/12500:ℚ))
    (RatInterval.point_contains (18261/12500:ℚ)) (RatInterval.point_contains (18261/12500:ℚ))
  have h0 : (((231840719/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight29Corner3.range
    (RatInterval.point (18261/12500:ℚ)) (RatInterval.point (18261/12500:ℚ))
    (RatInterval.point (18261/12500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell24Weight29 (p x y z : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(11061/12500:ℚ), (18261/12500:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(11061/12500:ℚ), (18261/12500:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(11061/12500:ℚ), (18261/12500:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (231840719/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(799/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(11061/12500:ℚ), (18261/12500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell24Weight29Corner0Sound p hp) (minor310Cell24Weight29Corner1Sound p hp) (minor310Cell24Weight29Corner2Sound p hp) (minor310Cell24Weight29Corner3Sound p hp)


private def minor310Cell24Weight30Corner0 : MinorBoxPowers := ⟨⟨(3229802219204,3234368202153),(3229802219204,3234368202153)⟩,⟨(7011867696529,7014979736636),(7011867696529,7014979736636)⟩,⟨(13758967365224,13764463537510),(13758967365224,13764463537510)⟩,⟨(5729656887210,5740303481909),(5729656887210,5740303481909)⟩,⟨(43800313598082,43815314198201),(43840883461450,43855907368497)⟩⟩
private theorem minor310Cell24Weight30Corner0Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (1107695179/10000000000 : ℝ)≤minorWeight p (13171/18750 : ℝ) (179/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight30Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (13171/18750:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((1107695179/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight30Corner0.range
    (RatInterval.point (13171/18750:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight30Corner1 : MinorBoxPowers := ⟨⟨(3229802219204,3234368202153),(3229802219204,3234368202153)⟩,⟨(13758967365224,13764463537510),(13758967365224,13764463537510)⟩,⟨(13758967365224,13764463537510),(13758967365224,13764463537510)⟩,⟨(7378629551045,7386110282267),(7378629551045,7386110282267)⟩,⟨(66526383021180,66555615238009),(66583184842834,66612455198319)⟩⟩
private theorem minor310Cell24Weight30Corner1Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (1107695179/10000000000 : ℝ)≤minorWeight p (13171/18750 : ℝ) (221/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight30Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (13171/18750:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((1107695179/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight30Corner1.range
    (RatInterval.point (13171/18750:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight30Corner2 : MinorBoxPowers := ⟨⟨(8537422475531,8539110127351),(8537422475531,8539110127351)⟩,⟨(7011867696529,7014979736636),(7011867696529,7014979736636)⟩,⟨(13758967365224,13764463537510),(13758967365224,13764463537510)⟩,⟨(8249643517549,8254936401462),(8249643517549,8254936401462)⟩,⟨(61356838974896,61382648547607),(61393207970452,61419041278959)⟩⟩
private theorem minor310Cell24Weight30Corner2Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (1107695179/10000000000 : ℝ)≤minorWeight p (8923/9375 : ℝ) (179/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight30Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (8923/9375:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((1107695179/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight30Corner2.range
    (RatInterval.point (8923/9375:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight30Corner3 : MinorBoxPowers := ⟨⟨(8537422475531,8539110127351),(8537422475531,8539110127351)⟩,⟨(13758967365224,13764463537510),(13758967365224,13764463537510)⟩,⟨(13758967365224,13764463537510),(13758967365224,13764463537510)⟩,⟨(10621715528880,10623858398934),(10621715528880,10623858398934)⟩,⟨(87029943817067,87073608288530),(87081587072442,87125289436001)⟩⟩
private theorem minor310Cell24Weight30Corner3Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (1107695179/10000000000 : ℝ)≤minorWeight p (8923/9375 : ℝ) (221/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight30Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (8923/9375:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((1107695179/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight30Corner3.range
    (RatInterval.point (8923/9375:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell24Weight30 (p x y z : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(13171/18750:ℚ), (8923/9375:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1107695179/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(799/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell24Weight30Corner0Sound p hp) (minor310Cell24Weight30Corner1Sound p hp) (minor310Cell24Weight30Corner2Sound p hp) (minor310Cell24Weight30Corner3Sound p hp)


private def minor310Cell24Weight31Corner0 : MinorBoxPowers := ⟨⟨(7011867696529,7014979736636),(7011867696529,7014979736636)⟩,⟨(7011867696529,7014979736636),(7011867696529,7014979736636)⟩,⟨(8537422475531,8539110127351),(8537422475531,8539110127351)⟩,⟨(7662584640703,7669387838803),(7662584640703,7669387838803)⟩,⟨(39460186336294,39472745660018),(39483535146088,39496107317394)⟩⟩
private theorem minor310Cell24Weight31Corner0Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (364349639/2500000000 : ℝ)≤minorWeight p (179/200 : ℝ) (179/200 : ℝ) (8923/9375 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight31Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (179/200:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (8923/9375:ℚ))
  have h0 : (((364349639/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight31Corner0.range
    (RatInterval.point (179/200:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (8923/9375:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight31Corner1 : MinorBoxPowers := ⟨⟨(7011867696529,7014979736636),(7011867696529,7014979736636)⟩,⟨(13758967365224,13764463537510),(13758967365224,13764463537510)⟩,⟨(8537422475531,8539110127351),(8537422475531,8539110127351)⟩,⟨(9867846291720,9868283890112),(9867846291720,9868283890112)⟩,⟨(61356838974896,61382648547607),(61393207970452,61419041278959)⟩⟩
private theorem minor310Cell24Weight31Corner1Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (364349639/2500000000 : ℝ)≤minorWeight p (179/200 : ℝ) (221/200 : ℝ) (8923/9375 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight31Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (179/200:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (8923/9375:ℚ))
  have h0 : (((364349639/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight31Corner1.range
    (RatInterval.point (179/200:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (8923/9375:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight31Corner2 : MinorBoxPowers := ⟨⟨(13758967365224,13764463537510),(13758967365224,13764463537510)⟩,⟨(7011867696529,7014979736636),(7011867696529,7014979736636)⟩,⟨(8537422475531,8539110127351),(8537422475531,8539110127351)⟩,⟨(9867846291720,9868283890112),(9867846291720,9868283890112)⟩,⟨(61356838974896,61382648547607),(61393207970452,61419041278959)⟩⟩
private theorem minor310Cell24Weight31Corner2Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (364349639/2500000000 : ℝ)≤minorWeight p (221/200 : ℝ) (179/200 : ℝ) (8923/9375 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight31Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (221/200:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (8923/9375:ℚ))
  have h0 : (((364349639/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight31Corner2.range
    (RatInterval.point (221/200:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (8923/9375:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight31Corner3 : MinorBoxPowers := ⟨⟨(13758967365224,13764463537510),(13758967365224,13764463537510)⟩,⟨(13758967365224,13764463537510),(13758967365224,13764463537510)⟩,⟨(8537422475531,8539110127351),(8537422475531,8539110127351)⟩,⟨(12697627109572,12707773551992),(12697627109572,12707773551992)⟩,⟨(87029943817067,87073608288530),(87081587072442,87125289436001)⟩⟩
private theorem minor310Cell24Weight31Corner3Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (364349639/2500000000 : ℝ)≤minorWeight p (221/200 : ℝ) (221/200 : ℝ) (8923/9375 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight31Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (221/200:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (8923/9375:ℚ))
  have h0 : (((364349639/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight31Corner3.range
    (RatInterval.point (221/200:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (8923/9375:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell24Weight31 (p x y z : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(13171/18750:ℚ), (8923/9375:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (364349639/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(799/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(13171/18750:ℚ), (8923/9375:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell24Weight31Corner0Sound p hp) (minor310Cell24Weight31Corner1Sound p hp) (minor310Cell24Weight31Corner2Sound p hp) (minor310Cell24Weight31Corner3Sound p hp)


private theorem minor310Cell24Weight32First (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (30191/75000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(179/100 : ℝ)^p) (30191/75000 : ℝ) := by
  let v0 : ℝ := (179/100 : ℝ)
  have h0 : (⟨(179/100:ℚ), (179/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (179/100:ℚ)
  let v2 : ℝ := (30191/75000 : ℝ)
  have h2 : (⟨(30191/75000:ℚ), (30191/75000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (30191/75000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(299/250:ℚ), (6/5:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1049/250:ℚ), (21/5:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (272874335203/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (30191/75000:ℚ) (543765877602,545748670406)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(64286278738241/10000000000000:ℚ), (64436167107693/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (64286278738241,64436167107693)) (right:=powerIntervalFromScaled (179/100:ℚ) (64286278738241,64436167107693)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(64286278738241/10000000000000:ℚ), (64981915778099/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(9610798671367/1250000000000:ℚ), (77978298933719/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(271882938801/5000000000000:ℚ), (272874335203/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (30191/75000:ℚ) (543765877602,545748670406)) (right:=powerIntervalFromScaled (30191/75000:ℚ) (543765877602,545748670406)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(2281641622417/10000000000000:ℚ), (1146072207853/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(7459424495523/1000000000000:ℚ), (37848328655651/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (7459424495523/1000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell24Weight32Second (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((30191/75000 : ℝ)^p+(179/100 : ℝ)^p) (30191/75000 : ℝ) := by
  let v0 : ℝ := (30191/75000 : ℝ)
  have h0 : (⟨(30191/75000:ℚ), (30191/75000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (30191/75000:ℚ)
  let v2 : ℝ := (179/100 : ℝ)
  have h2 : (⟨(179/100:ℚ), (179/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (179/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(299/250:ℚ), (6/5:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1049/250:ℚ), (21/5:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(271882938801/5000000000000:ℚ), (272874335203/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (30191/75000:ℚ) (543765877602,545748670406)) (right:=powerIntervalFromScaled (30191/75000:ℚ) (543765877602,545748670406)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(64286278738241/10000000000000:ℚ), (64436167107693/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (64286278738241,64436167107693)) (right:=powerIntervalFromScaled (179/100:ℚ) (64286278738241,64436167107693)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(64830044615843/10000000000000:ℚ), (64981915778099/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(19384183340137/2500000000000:ℚ), (77978298933719/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(2281641622417/10000000000000:ℚ), (1146072207853/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(37622294472421/5000000000000:ℚ), (37848328655651/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (37622294472421/5000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell24Weight32Data : MinorBoxPowers := ⟨⟨(543765877602,545748670406),(543765877602,545748670406)⟩,⟨(543765877602,545748670406),(543765877602,545748670406)⟩,⟨(64286278738241,64436167107693),(64286278738241,64436167107693)⟩,⟨(1126053340918,1134280415380),(1126053340918,1134280415380)⟩,⟨(237506224694434,237680696849700),(238450011475227,238625396325175)⟩⟩

private theorem minor310Cell24Weight32 (p x y z : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (30191/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (30191/75000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(179/100 : ℝ)^p) : minorWeight p x y z≤(11939481/2500000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(799/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (30191/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (30191/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(179/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell24Weight32First p hp y hy)
  have boundY : minorWeight p (30191/75000 : ℝ) y (179/100 : ℝ)≤minorWeight p (30191/75000 : ℝ) (30191/75000 : ℝ) (179/100 : ℝ) := by
    rw [minorWeight_swap p (30191/75000 : ℝ) y,minorWeight_swap p (30191/75000 : ℝ) (30191/75000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(30191/75000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell24Weight32Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell24Weight32Data) (by decide +kernel) hp
    (RatInterval.point_contains (30191/75000:ℚ)) (RatInterval.point_contains (30191/75000:ℚ)) (RatInterval.point_contains (179/100:ℚ))
  have exactUpper : ((minor310Cell24Weight32Data.range (RatInterval.point (30191/75000:ℚ)) (RatInterval.point (30191/75000:ℚ)) (RatInterval.point (179/100:ℚ))).hi:ℝ)≤
      (((11939481/2500000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell24Weight33First (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (30191/75000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (30191/75000 : ℝ)
  have h2 : (⟨(30191/75000:ℚ), (30191/75000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (30191/75000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(299/250:ℚ), (6/5:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1049/250:ℚ), (21/5:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(64286278738241/10000000000000:ℚ), (63244866491813/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (64286278738241,64436167107693)) (right:=powerIntervalFromScaled (221/100:ℚ) (126089146996684,126489732983626)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(64286278738241/10000000000000:ℚ), (31622433245907/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(9610798671367/1250000000000:ℚ), (75893839790177/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(271882938801/5000000000000:ℚ), (272874335203/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (30191/75000:ℚ) (543765877602,545748670406)) (right:=powerIntervalFromScaled (30191/75000:ℚ) (543765877602,545748670406)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(2281641622417/10000000000000:ℚ), (1146072207853/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(7459424495523/1000000000000:ℚ), (149506037957937/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (7459424495523/1000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell24Weight33Second (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((30191/75000 : ℝ)^p+(0 : ℝ)^p) (179/100 : ℝ)≤0 := by
  let v0 : ℝ := (30191/75000 : ℝ)
  have h0 : (⟨(30191/75000:ℚ), (30191/75000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (30191/75000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (179/100 : ℝ)
  have h4 : (⟨(179/100:ℚ), (179/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (179/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(299/250:ℚ), (6/5:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1049/250:ℚ), (21/5:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(271882938801/5000000000000:ℚ), (272874335203/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (30191/75000:ℚ) (543765877602,545748670406)) (right:=powerIntervalFromScaled (30191/75000:ℚ) (543765877602,545748670406)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(271882938801/5000000000000:ℚ), (68218583801/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(650343989611/10000000000000:ℚ), (65489840449/1000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(64286278738241/10000000000000:ℚ), (64436167107693/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (64286278738241,64436167107693)) (right:=powerIntervalFromScaled (179/100:ℚ) (64286278738241,64436167107693)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(269745225585659/10000000000000:ℚ), (270631901852311/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-2699815578627/100000000000:ℚ), (-269090327181169/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-269090327181169/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell24Weight33Data : MinorBoxPowers := ⟨⟨(543765877602,545748670406),(543765877602,545748670406)⟩,⟨(64286278738241,64436167107693),(64286278738241,64436167107693)⟩,⟨(0,2),(0,2)⟩,⟨(6748435772614,6757288196094),(6748435772614,6757288196094)⟩,⟨(234182826688086,234354091882488),(235109115572452,235281273509195)⟩⟩

private theorem minor310Cell24Weight33 (p x y z : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (30191/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (30191/75000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(57709511/2000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(799/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (30191/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell24Weight33First p hp y hy)
  have boundY : minorWeight p (30191/75000 : ℝ) y (0 : ℝ)≤minorWeight p (30191/75000 : ℝ) (179/100 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (30191/75000 : ℝ) y,minorWeight_swap p (30191/75000 : ℝ) (179/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(179/100 : ℝ)) (by norm_num : 0≤(30191/75000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell24Weight33Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell24Weight33Data) (by decide +kernel) hp
    (RatInterval.point_contains (30191/75000:ℚ)) (RatInterval.point_contains (179/100:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell24Weight33Data.range (RatInterval.point (30191/75000:ℚ)) (RatInterval.point (179/100:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((57709511/2000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell24Weight34Corner0 : MinorBoxPowers := ⟨⟨(5685054172298,5689068842569),(5685054172298,5689068842569)⟩,⟨(5685054172298,5689068842569),(5685054172298,5689068842569)⟩,⟨(37132429416869,37193448511867),(37132429416869,37193448511867)⟩,⟨(6547129866915,6556380033281),(6547129866915,6556380033281)⟩,⟨(143535497323300,143624169493524),(143880406012537,143969371361494)⟩⟩
private theorem minor310Cell24Weight34Corner0Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (395260991/10000000000 : ℝ)≤minorWeight p (31433/37500 : ℝ) (31433/37500 : ℝ) (56533/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight34Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (31433/37500:ℚ))
    (RatInterval.point_contains (31433/37500:ℚ)) (RatInterval.point_contains (56533/37500:ℚ))
  have h0 : (((395260991/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight34Corner0.range
    (RatInterval.point (31433/37500:ℚ)) (RatInterval.point (31433/37500:ℚ))
    (RatInterval.point (56533/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight34Corner1 : MinorBoxPowers := ⟨⟨(5685054172298,5689068842569),(5685054172298,5689068842569)⟩,⟨(37132429416869,37193448511867),(37132429416869,37193448511867)⟩,⟨(37132429416869,37193448511867),(37132429416869,37193448511867)⟩,⟨(13229514120456,13241902793970),(13229514120456,13241902793970)⟩,⟨(333543331898936,333814630756693),(334431029864121,334703256993121)⟩⟩
private theorem minor310Cell24Weight34Corner1Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (395260991/10000000000 : ℝ)≤minorWeight p (31433/37500 : ℝ) (56533/37500 : ℝ) (56533/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight34Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (31433/37500:ℚ))
    (RatInterval.point_contains (56533/37500:ℚ)) (RatInterval.point_contains (56533/37500:ℚ))
  have h0 : (((395260991/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight34Corner1.range
    (RatInterval.point (31433/37500:ℚ)) (RatInterval.point (56533/37500:ℚ))
    (RatInterval.point (56533/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight34Corner2 : MinorBoxPowers := ⟨⟨(37132429416869,37193448511867),(37132429416869,37193448511867)⟩,⟨(5685054172298,5689068842569),(5685054172298,5689068842569)⟩,⟨(37132429416869,37193448511867),(37132429416869,37193448511867)⟩,⟨(13229514120456,13241902793970),(13229514120456,13241902793970)⟩,⟨(333543331898936,333814630756693),(334431029864121,334703256993121)⟩⟩
private theorem minor310Cell24Weight34Corner2Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (395260991/10000000000 : ℝ)≤minorWeight p (56533/37500 : ℝ) (31433/37500 : ℝ) (56533/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight34Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (56533/37500:ℚ))
    (RatInterval.point_contains (31433/37500:ℚ)) (RatInterval.point_contains (56533/37500:ℚ))
  have h0 : (((395260991/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight34Corner2.range
    (RatInterval.point (56533/37500:ℚ)) (RatInterval.point (31433/37500:ℚ))
    (RatInterval.point (56533/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight34Corner3 : MinorBoxPowers := ⟨⟨(37132429416869,37193448511867),(37132429416869,37193448511867)⟩,⟨(37132429416869,37193448511867),(37132429416869,37193448511867)⟩,⟨(37132429416869,37193448511867),(37132429416869,37193448511867)⟩,⟨(26694615469969,26782421178319),(26694615469969,26782421178319)⟩,⟨(583702390883856,584252957423151),(585321559419921,585874029448576)⟩⟩
private theorem minor310Cell24Weight34Corner3Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (395260991/10000000000 : ℝ)≤minorWeight p (56533/37500 : ℝ) (56533/37500 : ℝ) (56533/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight34Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (56533/37500:ℚ))
    (RatInterval.point_contains (56533/37500:ℚ)) (RatInterval.point_contains (56533/37500:ℚ))
  have h0 : (((395260991/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight34Corner3.range
    (RatInterval.point (56533/37500:ℚ)) (RatInterval.point (56533/37500:ℚ))
    (RatInterval.point (56533/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell24Weight34 (p x y z : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(31433/37500:ℚ), (56533/37500:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(31433/37500:ℚ), (56533/37500:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(31433/37500:ℚ), (56533/37500:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (395260991/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(799/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(31433/37500:ℚ), (56533/37500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell24Weight34Corner0Sound p hp) (minor310Cell24Weight34Corner1Sound p hp) (minor310Cell24Weight34Corner2Sound p hp) (minor310Cell24Weight34Corner3Sound p hp)


private def minor310Cell24Weight35Corner0 : MinorBoxPowers := ⟨⟨(2990920840179,2995436812021),(2990920840179,2995436812021)⟩,⟨(6642698650323,6646096153138),(6642698650323,6646096153138)⟩,⟨(14364840244906,14371353514916),(14364840244906,14371353514916)⟩,⟨(5455141889172,5466172895044),(5455141889172,5466172895044)⟩,⟨(43793609331574,43808606081006),(43838034441267,43853056711299)⟩⟩
private theorem minor310Cell24Weight35Corner0Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (518847411/5000000000 : ℝ)≤minorWeight p (25717/37500 : ℝ) (22/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight35Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (25717/37500:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((518847411/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight35Corner0.range
    (RatInterval.point (25717/37500:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight35Corner1 : MinorBoxPowers := ⟨⟨(2990920840179,2995436812021),(2990920840179,2995436812021)⟩,⟨(14364840244906,14371353514916),(14364840244906,14371353514916)⟩,⟨(14364840244906,14371353514916),(14364840244906,14371353514916)⟩,⟨(7285988337951,7293682320919),(7285988337951,7293682320919)⟩,⟨(70116067527222,70147731697022),(70181500030047,70213208931751)⟩⟩
private theorem minor310Cell24Weight35Corner1Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (518847411/5000000000 : ℝ)≤minorWeight p (25717/37500 : ℝ) (28/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight35Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (25717/37500:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((518847411/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight35Corner1.range
    (RatInterval.point (25717/37500:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight35Corner2 : MinorBoxPowers := ⟨⟨(9025096090581,9026253361937),(9025096090581,9026253361937)⟩,⟨(6642698650323,6646096153138),(6642698650323,6646096153138)⟩,⟨(14364840244906,14371353514916),(14364840244906,14371353514916)⟩,⟨(8254174472611,8259455146527),(8254174472611,8259455146527)⟩,⟨(63936982034442,63964487741591),(63976740322233,64004272357204)⟩⟩
private theorem minor310Cell24Weight35Corner2Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (518847411/5000000000 : ℝ)≤minorWeight p (36317/37500 : ℝ) (22/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight35Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (36317/37500:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((518847411/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight35Corner2.range
    (RatInterval.point (36317/37500:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight35Corner3 : MinorBoxPowers := ⟨⟨(9025096090581,9026253361937),(9025096090581,9026253361937)⟩,⟨(14364840244906,14371353514916),(14364840244906,14371353514916)⟩,⟨(14364840244906,14371353514916),(14364840244906,14371353514916)⟩,⟨(11020844590782,11024427992650),(11020844590782,11024427992650)⟩,⟨(94062047339895,94110935181097),(94121673196344,94170605861837)⟩⟩
private theorem minor310Cell24Weight35Corner3Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (518847411/5000000000 : ℝ)≤minorWeight p (36317/37500 : ℝ) (28/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight35Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (36317/37500:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((518847411/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight35Corner3.range
    (RatInterval.point (36317/37500:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell24Weight35 (p x y z : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(25717/37500:ℚ), (36317/37500:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (518847411/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(799/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell24Weight35Corner0Sound p hp) (minor310Cell24Weight35Corner1Sound p hp) (minor310Cell24Weight35Corner2Sound p hp) (minor310Cell24Weight35Corner3Sound p hp)


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private def minor310Cell24Weight36Corner0 : MinorBoxPowers := ⟨⟨(6642698650323,6646096153138),(6642698650323,6646096153138)⟩,⟨(6642698650323,6646096153138),(6642698650323,6646096153138)⟩,⟨(9025096090581,9026253361937),(9025096090581,9026253361937)⟩,⟨(7357976783248,7365505392062),(7357976783248,7365505392062)⟩,⟨(38723350355015,38735505894196),(38746639392439,38758807644515)⟩⟩
private theorem minor310Cell24Weight36Corner0Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (278512147/2000000000 : ℝ)≤minorWeight p (22/25 : ℝ) (22/25 : ℝ) (36317/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight36Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (22/25:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (36317/37500:ℚ))
  have h0 : (((278512147/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight36Corner0.range
    (RatInterval.point (22/25:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (36317/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight36Corner1 : MinorBoxPowers := ⟨⟨(6642698650323,6646096153138),(6642698650323,6646096153138)⟩,⟨(14364840244906,14371353514916),(14364840244906,14371353514916)⟩,⟨(9025096090581,9026253361937),(9025096090581,9026253361937)⟩,⟨(9827449793756,9828019986601),(9827449793756,9828019986601)⟩,⟨(63936982034442,63964487741591),(63976740322233,64004272357204)⟩⟩
private theorem minor310Cell24Weight36Corner1Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (278512147/2000000000 : ℝ)≤minorWeight p (22/25 : ℝ) (28/25 : ℝ) (36317/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight36Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (22/25:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (36317/37500:ℚ))
  have h0 : (((278512147/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight36Corner1.range
    (RatInterval.point (22/25:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (36317/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight36Corner2 : MinorBoxPowers := ⟨⟨(14364840244906,14371353514916),(14364840244906,14371353514916)⟩,⟨(6642698650323,6646096153138),(6642698650323,6646096153138)⟩,⟨(9025096090581,9026253361937),(9025096090581,9026253361937)⟩,⟨(9827449793756,9828019986601),(9827449793756,9828019986601)⟩,⟨(63936982034442,63964487741591),(63976740322233,64004272357204)⟩⟩
private theorem minor310Cell24Weight36Corner2Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (278512147/2000000000 : ℝ)≤minorWeight p (28/25 : ℝ) (22/25 : ℝ) (36317/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight36Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (28/25:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (36317/37500:ℚ))
  have h0 : (((278512147/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight36Corner2.range
    (RatInterval.point (28/25:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (36317/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight36Corner3 : MinorBoxPowers := ⟨⟨(14364840244906,14371353514916),(14364840244906,14371353514916)⟩,⟨(14364840244906,14371353514916),(14364840244906,14371353514916)⟩,⟨(9025096090581,9026253361937),(9025096090581,9026253361937)⟩,⟨(13113828816297,13125723591395),(13113828816297,13125723591395)⟩,⟨(94062047339895,94110935181097),(94121673196344,94170605861837)⟩⟩
private theorem minor310Cell24Weight36Corner3Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (278512147/2000000000 : ℝ)≤minorWeight p (28/25 : ℝ) (28/25 : ℝ) (36317/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight36Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (28/25:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (36317/37500:ℚ))
  have h0 : (((278512147/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight36Corner3.range
    (RatInterval.point (28/25:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (36317/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell24Weight36 (p x y z : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(25717/37500:ℚ), (36317/37500:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (278512147/2000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(799/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(25717/37500:ℚ), (36317/37500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell24Weight36Corner0Sound p hp) (minor310Cell24Weight36Corner1Sound p hp) (minor310Cell24Weight36Corner2Sound p hp) (minor310Cell24Weight36Corner3Sound p hp)


private theorem minor310Cell24Weight37First (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (16283/37500:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(44/25 : ℝ)^p) (16283/37500 : ℝ) := by
  let v0 : ℝ := (44/25 : ℝ)
  have h0 : (⟨(44/25:ℚ), (44/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44/25:ℚ)
  let v2 : ℝ := (16283/37500 : ℝ)
  have h2 : (⟨(16283/37500:ℚ), (16283/37500:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (16283/37500:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(299/250:ℚ), (6/5:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1049/250:ℚ), (21/5:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (695183224931/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (16283/37500:ℚ) (692867349879,695183224931)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(951652761889/156250000000:ℚ), (61043656098951/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (60905776760896,61043656098951)) (right:=powerIntervalFromScaled (44/25:ℚ) (60905776760896,61043656098951)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(951652761889/156250000000:ℚ), (30869419661941/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(72843309006031/10000000000000:ℚ), (74086607188659/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(692867349879/10000000000000:ℚ), (695183224931/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (16283/37500:ℚ) (692867349879,695183224931)) (right:=powerIntervalFromScaled (16283/37500:ℚ) (692867349879,695183224931)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(726817850023/2500000000000:ℚ), (2919769544711/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(1748088486533/250000000000:ℚ), (71179335788567/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (1748088486533/250000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell24Weight37Second (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((16283/37500 : ℝ)^p+(44/25 : ℝ)^p) (16283/37500 : ℝ) := by
  let v0 : ℝ := (16283/37500 : ℝ)
  have h0 : (⟨(16283/37500:ℚ), (16283/37500:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (16283/37500:ℚ)
  let v2 : ℝ := (44/25 : ℝ)
  have h2 : (⟨(44/25:ℚ), (44/25:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44/25:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(299/250:ℚ), (6/5:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1049/250:ℚ), (21/5:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(692867349879/10000000000000:ℚ), (695183224931/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (16283/37500:ℚ) (692867349879,695183224931)) (right:=powerIntervalFromScaled (16283/37500:ℚ) (692867349879,695183224931)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(951652761889/156250000000:ℚ), (61043656098951/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (60905776760896,61043656098951)) (right:=powerIntervalFromScaled (44/25:ℚ) (60905776760896,61043656098951)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(2463945764431/400000000000:ℚ), (30869419661941/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(36835989178243/5000000000000:ℚ), (74086607188659/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(726817850023/2500000000000:ℚ), (2919769544711/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(2830088352471/400000000000:ℚ), (71179335788567/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (2830088352471/400000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell24Weight37Data : MinorBoxPowers := ⟨⟨(692867349879,695183224931),(692867349879,695183224931)⟩,⟨(692867349879,695183224931),(692867349879,695183224931)⟩,⟨(60905776760896,61043656098951),(60905776760896,61043656098951)⟩,⟨(1350478182411,1359521083768),(1350478182411,1359521083768)⟩,⟨(218921292752908,219077974107687),(219766945450653,219924428598888)⟩⟩

private theorem minor310Cell24Weight37 (p x y z : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (16283/37500:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (16283/37500:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(44/25 : ℝ)^p) : minorWeight p x y z≤(62100907/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(799/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (16283/37500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (16283/37500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(44/25 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell24Weight37First p hp y hy)
  have boundY : minorWeight p (16283/37500 : ℝ) y (44/25 : ℝ)≤minorWeight p (16283/37500 : ℝ) (16283/37500 : ℝ) (44/25 : ℝ) := by
    rw [minorWeight_swap p (16283/37500 : ℝ) y,minorWeight_swap p (16283/37500 : ℝ) (16283/37500 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(16283/37500 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell24Weight37Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell24Weight37Data) (by decide +kernel) hp
    (RatInterval.point_contains (16283/37500:ℚ)) (RatInterval.point_contains (16283/37500:ℚ)) (RatInterval.point_contains (44/25:ℚ))
  have exactUpper : ((minor310Cell24Weight37Data.range (RatInterval.point (16283/37500:ℚ)) (RatInterval.point (16283/37500:ℚ)) (RatInterval.point (44/25:ℚ))).hi:ℝ)≤
      (((62100907/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell24Weight38First (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (16283/37500 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (16283/37500 : ℝ)
  have h2 : (⟨(16283/37500:ℚ), (16283/37500:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (16283/37500:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(299/250:ℚ), (6/5:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1049/250:ℚ), (21/5:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(951652761889/156250000000:ℚ), (132066801133311/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (60905776760896,61043656098951)) (right:=powerIntervalFromScaled (56/25:ℚ) (131641452817290,132066801133311)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(951652761889/156250000000:ℚ), (132066801133313/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(72843309006031/10000000000000:ℚ), (19810020169997/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(692867349879/10000000000000:ℚ), (695183224931/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (16283/37500:ℚ) (692867349879,695183224931)) (right:=powerIntervalFromScaled (16283/37500:ℚ) (692867349879,695183224931)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(726817850023/2500000000000:ℚ), (2919769544711/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(1748088486533/250000000000:ℚ), (38893222489971/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (1748088486533/250000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell24Weight38Second (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((16283/37500 : ℝ)^p+(0 : ℝ)^p) (44/25 : ℝ)≤0 := by
  let v0 : ℝ := (16283/37500 : ℝ)
  have h0 : (⟨(16283/37500:ℚ), (16283/37500:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (16283/37500:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (44/25 : ℝ)
  have h4 : (⟨(44/25:ℚ), (44/25:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44/25:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(299/250:ℚ), (6/5:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1049/250:ℚ), (21/5:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(692867349879/10000000000000:ℚ), (695183224931/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (16283/37500:ℚ) (692867349879,695183224931)) (right:=powerIntervalFromScaled (16283/37500:ℚ) (692867349879,695183224931)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(692867349879/10000000000000:ℚ), (695183224933/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(165733870091/2000000000000:ℚ), (5213874187/62500000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(951652761889/156250000000:ℚ), (61043656098951/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (60905776760896,61043656098951)) (right:=powerIntervalFromScaled (44/25:ℚ) (60905776760896,61043656098951)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(255560639288719/10000000000000:ℚ), (51276671123119/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-12777734313257/500000000000:ℚ), (-254726419418799/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-254726419418799/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell24Weight38Data : MinorBoxPowers := ⟨⟨(692867349879,695183224931),(692867349879,695183224931)⟩,⟨(60905776760896,61043656098951),(60905776760896,61043656098951)⟩,⟨(0,2),(0,2)⟩,⟨(7242007788611,7249801642534),(7242007788611,7249801642534)⟩,⟨(214828802680368,214981614563325),(215654340587319,215807931575346)⟩⟩

private theorem minor310Cell24Weight38 (p x y z : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (16283/37500:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (16283/37500:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(42183599/1250000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(799/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (16283/37500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell24Weight38First p hp y hy)
  have boundY : minorWeight p (16283/37500 : ℝ) y (0 : ℝ)≤minorWeight p (16283/37500 : ℝ) (44/25 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (16283/37500 : ℝ) y,minorWeight_swap p (16283/37500 : ℝ) (44/25 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(44/25 : ℝ)) (by norm_num : 0≤(16283/37500 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell24Weight38Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell24Weight38Data) (by decide +kernel) hp
    (RatInterval.point_contains (16283/37500:ℚ)) (RatInterval.point_contains (44/25:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell24Weight38Data.range (RatInterval.point (16283/37500:ℚ)) (RatInterval.point (44/25:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((42183599/1250000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell24Weight39Corner0 : MinorBoxPowers := ⟨⟨(4732873294040,4737300911572),(4732873294040,4737300911572)⟩,⟨(4732873294040,4737300911572),(4732873294040,4737300911572)⟩,⟨(40932472120312,41004735724442),(40932472120312,41004735724442)⟩,⟨(5706156234239,5716837481503),(5706156234239,5716837481503)⟩,⟨(153126693040764,153223587980476),(153542738323597,153639993168615)⟩⟩
private theorem minor310Cell24Weight39Corner0Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (334443031/10000000000 : ℝ)≤minorWeight p (29683/37500 : ℝ) (29683/37500 : ℝ) (58283/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight39Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (29683/37500:ℚ))
    (RatInterval.point_contains (29683/37500:ℚ)) (RatInterval.point_contains (58283/37500:ℚ))
  have h0 : (((334443031/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight39Corner0.range
    (RatInterval.point (29683/37500:ℚ)) (RatInterval.point (29683/37500:ℚ))
    (RatInterval.point (58283/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight39Corner1 : MinorBoxPowers := ⟨⟨(4732873294040,4737300911572),(4732873294040,4737300911572)⟩,⟨(40932472120312,41004735724442),(40932472120312,41004735724442)⟩,⟨(40932472120312,41004735724442),(40932472120312,41004735724442)⟩,⟨(12812227365998,12822850699708),(12812227365998,12822850699708)⟩,⟨(381659696805884,381982065659960),(382767910633978,383091473042461)⟩⟩
private theorem minor310Cell24Weight39Corner1Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (334443031/10000000000 : ℝ)≤minorWeight p (29683/37500 : ℝ) (58283/37500 : ℝ) (58283/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight39Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (29683/37500:ℚ))
    (RatInterval.point_contains (58283/37500:ℚ)) (RatInterval.point_contains (58283/37500:ℚ))
  have h0 : (((334443031/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight39Corner1.range
    (RatInterval.point (29683/37500:ℚ)) (RatInterval.point (58283/37500:ℚ))
    (RatInterval.point (58283/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight39Corner2 : MinorBoxPowers := ⟨⟨(40932472120312,41004735724442),(40932472120312,41004735724442)⟩,⟨(4732873294040,4737300911572),(4732873294040,4737300911572)⟩,⟨(40932472120312,41004735724442),(40932472120312,41004735724442)⟩,⟨(12812227365998,12822850699708),(12812227365998,12822850699708)⟩,⟨(381659696805884,381982065659960),(382767910633978,383091473042461)⟩⟩
private theorem minor310Cell24Weight39Corner2Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (334443031/10000000000 : ℝ)≤minorWeight p (58283/37500 : ℝ) (29683/37500 : ℝ) (58283/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight39Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (58283/37500:ℚ))
    (RatInterval.point_contains (29683/37500:ℚ)) (RatInterval.point_contains (58283/37500:ℚ))
  have h0 : (((334443031/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight39Corner2.range
    (RatInterval.point (58283/37500:ℚ)) (RatInterval.point (29683/37500:ℚ))
    (RatInterval.point (58283/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight39Corner3 : MinorBoxPowers := ⟨⟨(40932472120312,41004735724442),(40932472120312,41004735724442)⟩,⟨(40932472120312,41004735724442),(40932472120312,41004735724442)⟩,⟨(40932472120312,41004735724442),(40932472120312,41004735724442)⟩,⟨(28713982268905,28815457081306),(28713982268905,28815457081306)⟩,⟨(687987943487715,688663118113975),(690038344771777,690716008121041)⟩⟩
private theorem minor310Cell24Weight39Corner3Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (334443031/10000000000 : ℝ)≤minorWeight p (58283/37500 : ℝ) (58283/37500 : ℝ) (58283/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight39Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (58283/37500:ℚ))
    (RatInterval.point_contains (58283/37500:ℚ)) (RatInterval.point_contains (58283/37500:ℚ))
  have h0 : (((334443031/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight39Corner3.range
    (RatInterval.point (58283/37500:ℚ)) (RatInterval.point (58283/37500:ℚ))
    (RatInterval.point (58283/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell24Weight39 (p x y z : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(29683/37500:ℚ), (58283/37500:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(29683/37500:ℚ), (58283/37500:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(29683/37500:ℚ), (58283/37500:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (334443031/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(799/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(29683/37500:ℚ), (58283/37500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell24Weight39Corner0Sound p hp) (minor310Cell24Weight39Corner1Sound p hp) (minor310Cell24Weight39Corner2Sound p hp) (minor310Cell24Weight39Corner3Sound p hp)


private def minor310Cell24Weight40Corner0 : MinorBoxPowers := ⟨⟨(2764476074527,2768922622713),(2764476074527,2768922622713)⟩,⟨(6287117021222,6290765255298),(6287117021222,6290765255298)⟩,⟨(14988796849892,14996391057399),(14988796849892,14996391057399)⟩,⟨(5188288796963,5199649408036),(5188288796963,5199649408036)⟩,⟨(43922778269212,43937849250425),(43971149121771,43986247923801)⟩⟩
private theorem minor310Cell24Weight40Corner0Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (970328733/10000000000 : ℝ)≤minorWeight p (2091/3125 : ℝ) (173/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight40Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (2091/3125:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((970328733/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight40Corner0.range
    (RatInterval.point (2091/3125:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight40Corner1 : MinorBoxPowers := ⟨⟨(2764476074527,2768922622713),(2764476074527,2768922622713)⟩,⟨(14988796849892,14996391057399),(14988796849892,14996391057399)⟩,⟨(14988796849892,14996391057399),(14988796849892,14996391057399)⟩,⟨(7187863931746,7195779514937),(7187863931746,7195779514937)⟩,⟨(73967361745559,74001682475358),(74042212583085,74076585412669)⟩⟩
private theorem minor310Cell24Weight40Corner1Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (970328733/10000000000 : ℝ)≤minorWeight p (2091/3125 : ℝ) (227/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight40Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (2091/3125:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((970328733/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight40Corner1.range
    (RatInterval.point (2091/3125:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight40Corner2 : MinorBoxPowers := ⟨⟨(9531587432855,9532159033285),(9531587432855,9532159033285)⟩,⟨(6287117021222,6290765255298),(6287117021222,6290765255298)⟩,⟨(14988796849892,14996391057399),(14988796849892,14996391057399)⟩,⟨(8252894482273,8258178606339),(8252894482273,8258178606339)⟩,⟨(66744684134934,66774062987867),(66787871732015,66817279614342)⟩⟩
private theorem minor310Cell24Weight40Corner2Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (970328733/10000000000 : ℝ)≤minorWeight p (6157/6250 : ℝ) (173/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight40Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (6157/6250:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((970328733/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight40Corner2.range
    (RatInterval.point (6157/6250:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight40Corner3 : MinorBoxPowers := ⟨⟨(9531587432855,9532159033285),(9531587432855,9532159033285)⟩,⟨(14988796849892,14996391057399),(14988796849892,14996391057399)⟩,⟨(14988796849892,14996391057399),(14988796849892,14996391057399)⟩,⟨(11428469072228,11433573747160),(11428469072228,11433573747160)⟩,⟨(101553418290878,101608004731198),(101621771007432,101676410048048)⟩⟩
private theorem minor310Cell24Weight40Corner3Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (970328733/10000000000 : ℝ)≤minorWeight p (6157/6250 : ℝ) (227/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight40Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (6157/6250:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((970328733/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight40Corner3.range
    (RatInterval.point (6157/6250:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell24Weight40 (p x y z : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(2091/3125:ℚ), (6157/6250:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (970328733/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(799/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell24Weight40Corner0Sound p hp) (minor310Cell24Weight40Corner1Sound p hp) (minor310Cell24Weight40Corner2Sound p hp) (minor310Cell24Weight40Corner3Sound p hp)


private def minor310Cell24Weight41Corner0 : MinorBoxPowers := ⟨⟨(6287117021222,6290765255298),(6287117021222,6290765255298)⟩,⟨(6287117021222,6290765255298),(6287117021222,6290765255298)⟩,⟨(9531587432855,9532159033285),(9531587432855,9532159033285)⟩,⟨(7060552032872,7068748482818),(7060552032872,7068748482818)⟩,⟨(38125912311235,38137742840340),(38148809277089,38160652222487)⟩⟩
private theorem minor310Cell24Weight41Corner0Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (266293087/2000000000 : ℝ)≤minorWeight p (173/200 : ℝ) (173/200 : ℝ) (6157/6250 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight41Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (173/200:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (6157/6250:ℚ))
  have h0 : (((266293087/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight41Corner0.range
    (RatInterval.point (173/200:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (6157/6250:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight41Corner1 : MinorBoxPowers := ⟨⟨(6287117021222,6290765255298),(6287117021222,6290765255298)⟩,⟨(14988796849892,14996391057399),(14988796849892,14996391057399)⟩,⟨(9531587432855,9532159033285),(9531587432855,9532159033285)⟩,⟨(9781700533902,9782420224390),(9781700533902,9782420224390)⟩,⟨(66744684134934,66774062987867),(66787871732015,66817279614342)⟩⟩
private theorem minor310Cell24Weight41Corner1Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (266293087/2000000000 : ℝ)≤minorWeight p (173/200 : ℝ) (227/200 : ℝ) (6157/6250 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight41Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (173/200:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (6157/6250:ℚ))
  have h0 : (((266293087/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight41Corner1.range
    (RatInterval.point (173/200:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (6157/6250:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight41Corner2 : MinorBoxPowers := ⟨⟨(14988796849892,14996391057399),(14988796849892,14996391057399)⟩,⟨(6287117021222,6290765255298),(6287117021222,6290765255298)⟩,⟨(9531587432855,9532159033285),(9531587432855,9532159033285)⟩,⟨(9781700533902,9782420224390),(9781700533902,9782420224390)⟩,⟨(66744684134934,66774062987867),(66787871732015,66817279614342)⟩⟩
private theorem minor310Cell24Weight41Corner2Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (266293087/2000000000 : ℝ)≤minorWeight p (227/200 : ℝ) (173/200 : ℝ) (6157/6250 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight41Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (227/200:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (6157/6250:ℚ))
  have h0 : (((266293087/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight41Corner2.range
    (RatInterval.point (227/200:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (6157/6250:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight41Corner3 : MinorBoxPowers := ⟨⟨(14988796849892,14996391057399),(14988796849892,14996391057399)⟩,⟨(14988796849892,14996391057399),(14988796849892,14996391057399)⟩,⟨(9531587432855,9532159033285),(9531587432855,9532159033285)⟩,⟨(13537862562111,13551584194761),(13537862562111,13551584194761)⟩,⟨(101553418290878,101608004731198),(101621771007432,101676410048048)⟩⟩
private theorem minor310Cell24Weight41Corner3Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (266293087/2000000000 : ℝ)≤minorWeight p (227/200 : ℝ) (227/200 : ℝ) (6157/6250 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight41Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (227/200:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (6157/6250:ℚ))
  have h0 : (((266293087/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight41Corner3.range
    (RatInterval.point (227/200:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (6157/6250:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell24Weight41 (p x y z : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(2091/3125:ℚ), (6157/6250:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (266293087/2000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(799/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(2091/3125:ℚ), (6157/6250:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell24Weight41Corner0Sound p hp) (minor310Cell24Weight41Corner1Sound p hp) (minor310Cell24Weight41Corner2Sound p hp) (minor310Cell24Weight41Corner3Sound p hp)


private theorem minor310Cell24Weight42First (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (11647/25000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(173/100 : ℝ)^p) (11647/25000 : ℝ) := by
  let v0 : ℝ := (173/100 : ℝ)
  have h0 : (⟨(173/100:ℚ), (173/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (173/100:ℚ)
  let v2 : ℝ := (11647/25000 : ℝ)
  have h2 : (⟨(11647/25000:ℚ), (11647/25000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (11647/25000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(299/250:ℚ), (6/5:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1049/250:ℚ), (21/5:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (435285220781/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (11647/25000:ℚ) (867914639281,870570441562)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(1152989470709/200000000000:ℚ), (7222000979953/1250000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (57649473535450,57776007839624)) (right:=powerIntervalFromScaled (173/100:ℚ) (57649473535450,57776007839624)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(1152989470709/200000000000:ℚ), (29323289140593/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(34474385174199/5000000000000:ℚ), (4398493371089/625000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(867914639281/10000000000000:ℚ), (435285220781/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (11647/25000:ℚ) (867914639281,870570441562)) (right:=powerIntervalFromScaled (11647/25000:ℚ) (867914639281,870570441562)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(3641769826423/10000000000000:ℚ), (3656395854561/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(65292374493837/10000000000000:ℚ), (66734124111001/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (65292374493837/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell24Weight42Second (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((11647/25000 : ℝ)^p+(173/100 : ℝ)^p) (11647/25000 : ℝ) := by
  let v0 : ℝ := (11647/25000 : ℝ)
  have h0 : (⟨(11647/25000:ℚ), (11647/25000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (11647/25000:ℚ)
  let v2 : ℝ := (173/100 : ℝ)
  have h2 : (⟨(173/100:ℚ), (173/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (173/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(299/250:ℚ), (6/5:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1049/250:ℚ), (21/5:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(867914639281/10000000000000:ℚ), (435285220781/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (11647/25000:ℚ) (867914639281,870570441562)) (right:=powerIntervalFromScaled (11647/25000:ℚ) (867914639281,870570441562)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(1152989470709/200000000000:ℚ), (7222000979953/1250000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (57649473535450,57776007839624)) (right:=powerIntervalFromScaled (173/100:ℚ) (57649473535450,57776007839624)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(58517388174731/10000000000000:ℚ), (29323289140593/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(34993398128489/5000000000000:ℚ), (4398493371089/625000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(3641769826423/10000000000000:ℚ), (3656395854561/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(66330400402417/10000000000000:ℚ), (66734124111001/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (66330400402417/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell24Weight42Data : MinorBoxPowers := ⟨⟨(867914639281,870570441562),(867914639281,870570441562)⟩,⟨(867914639281,870570441562),(867914639281,870570441562)⟩,⟨(57649473535450,57776007839624),(57649473535450,57776007839624)⟩,⟨(1599034228795,1608835229943),(1599034228795,1608835229943)⟩,⟨(201967120792218,202107891309844),(202724202103708,202865676266386)⟩⟩

private theorem minor310Cell24Weight42 (p x y z : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (11647/25000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (11647/25000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(173/100 : ℝ)^p) : minorWeight p x y z≤(3186331/400000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(799/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (11647/25000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (11647/25000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(173/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell24Weight42First p hp y hy)
  have boundY : minorWeight p (11647/25000 : ℝ) y (173/100 : ℝ)≤minorWeight p (11647/25000 : ℝ) (11647/25000 : ℝ) (173/100 : ℝ) := by
    rw [minorWeight_swap p (11647/25000 : ℝ) y,minorWeight_swap p (11647/25000 : ℝ) (11647/25000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(11647/25000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell24Weight42Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell24Weight42Data) (by decide +kernel) hp
    (RatInterval.point_contains (11647/25000:ℚ)) (RatInterval.point_contains (11647/25000:ℚ)) (RatInterval.point_contains (173/100:ℚ))
  have exactUpper : ((minor310Cell24Weight42Data.range (RatInterval.point (11647/25000:ℚ)) (RatInterval.point (11647/25000:ℚ)) (RatInterval.point (173/100:ℚ))).hi:ℝ)≤
      (((3186331/400000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell24Weight43First (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (11647/25000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (11647/25000 : ℝ)
  have h2 : (⟨(11647/25000:ℚ), (11647/25000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (11647/25000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(299/250:ℚ), (6/5:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1049/250:ℚ), (21/5:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(1152989470709/200000000000:ℚ), (137810637908201/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (57649473535450,57776007839624)) (right:=powerIntervalFromScaled (227/100:ℚ) (137359480485880,137810637908201)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(1152989470709/200000000000:ℚ), (137810637908203/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(34474385174199/5000000000000:ℚ), (41343191372461/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(867914639281/10000000000000:ℚ), (435285220781/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (11647/25000:ℚ) (867914639281,870570441562)) (right:=powerIntervalFromScaled (11647/25000:ℚ) (867914639281,870570441562)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(3641769826423/10000000000000:ℚ), (3656395854561/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(65292374493837/10000000000000:ℚ), (161730995663421/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (65292374493837/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell24Weight43Second (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((11647/25000 : ℝ)^p+(0 : ℝ)^p) (173/100 : ℝ)≤0 := by
  let v0 : ℝ := (11647/25000 : ℝ)
  have h0 : (⟨(11647/25000:ℚ), (11647/25000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (11647/25000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (173/100 : ℝ)
  have h4 : (⟨(173/100:ℚ), (173/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (173/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(299/250:ℚ), (6/5:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1049/250:ℚ), (21/5:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(867914639281/10000000000000:ℚ), (435285220781/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (11647/25000:ℚ) (867914639281,870570441562)) (right:=powerIntervalFromScaled (11647/25000:ℚ) (867914639281,870570441562)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(867914639281/10000000000000:ℚ), (217642610391/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(51901295429/500000000000:ℚ), (1044684529877/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(1152989470709/200000000000:ℚ), (7222000979953/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (57649473535450,57776007839624)) (right:=powerIntervalFromScaled (173/100:ℚ) (57649473535450,57776007839624)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(60474297738687/2500000000000:ℚ), (242659232926421/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-241621207017841/10000000000000:ℚ), (-240852506424871/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-240852506424871/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell24Weight43Data : MinorBoxPowers := ⟨⟨(867914639281,870570441562),(867914639281,870570441562)⟩,⟨(57649473535450,57776007839624),(57649473535450,57776007839624)⟩,⟨(0,2),(0,2)⟩,⟨(7719411701841,7726075062978),(7719411701841,7726075062978)⟩,⟨(197012249630194,197148431373174),(197746611070767,197883471108160)⟩⟩

private theorem minor310Cell24Weight43 (p x y z : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (11647/25000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (11647/25000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(392162167/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(799/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (11647/25000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell24Weight43First p hp y hy)
  have boundY : minorWeight p (11647/25000 : ℝ) y (0 : ℝ)≤minorWeight p (11647/25000 : ℝ) (173/100 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (11647/25000 : ℝ) y,minorWeight_swap p (11647/25000 : ℝ) (173/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(173/100 : ℝ)) (by norm_num : 0≤(11647/25000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell24Weight43Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell24Weight43Data) (by decide +kernel) hp
    (RatInterval.point_contains (11647/25000:ℚ)) (RatInterval.point_contains (173/100:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell24Weight43Data.range (RatInterval.point (11647/25000:ℚ)) (RatInterval.point (173/100:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((392162167/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell24Weight44Corner0 : MinorBoxPowers := ⟨⟨(3896513665074,3901106964443),(3896513665074,3901106964443)⟩,⟨(3896513665074,3901106964443),(3896513665074,3901106964443)⟩,⟨(44991519157649,45076282567352),(44991519157649,45076282567352)⟩,⟨(4931819264880,4943453600794),(4931819264880,4943453600794)⟩,⟨(165557032501829,165664790570484),(166054478806694,166162676222867)⟩⟩
private theorem minor310Cell24Weight44Corner0Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (2196073/78125000 : ℝ)≤minorWeight p (9311/12500 : ℝ) (9311/12500 : ℝ) (20011/12500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight44Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (9311/12500:ℚ))
    (RatInterval.point_contains (9311/12500:ℚ)) (RatInterval.point_contains (20011/12500:ℚ))
  have h0 : (((2196073/78125000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight44Corner0.range
    (RatInterval.point (9311/12500:ℚ)) (RatInterval.point (9311/12500:ℚ))
    (RatInterval.point (20011/12500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight44Corner1 : MinorBoxPowers := ⟨⟨(3896513665074,3901106964443),(3896513665074,3901106964443)⟩,⟨(44991519157649,45076282567352),(44991519157649,45076282567352)⟩,⟨(44991519157649,45076282567352),(44991519157649,45076282567352)⟩,⟨(12343216049921,12351909787385),(12343216049921,12351909787385)⟩,⟨(437354088288348,437737321949338),(438723489914494,439108241757005)⟩⟩
private theorem minor310Cell24Weight44Corner1Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (2196073/78125000 : ℝ)≤minorWeight p (9311/12500 : ℝ) (20011/12500 : ℝ) (20011/12500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight44Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (9311/12500:ℚ))
    (RatInterval.point_contains (20011/12500:ℚ)) (RatInterval.point_contains (20011/12500:ℚ))
  have h0 : (((2196073/78125000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight44Corner1.range
    (RatInterval.point (9311/12500:ℚ)) (RatInterval.point (20011/12500:ℚ))
    (RatInterval.point (20011/12500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight44Corner2 : MinorBoxPowers := ⟨⟨(44991519157649,45076282567352),(44991519157649,45076282567352)⟩,⟨(3896513665074,3901106964443),(3896513665074,3901106964443)⟩,⟨(44991519157649,45076282567352),(44991519157649,45076282567352)⟩,⟨(12343216049921,12351909787385),(12343216049921,12351909787385)⟩,⟨(437354088288348,437737321949338),(438723489914494,439108241757005)⟩⟩
private theorem minor310Cell24Weight44Corner2Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (2196073/78125000 : ℝ)≤minorWeight p (20011/12500 : ℝ) (9311/12500 : ℝ) (20011/12500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight44Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (20011/12500:ℚ))
    (RatInterval.point_contains (9311/12500:ℚ)) (RatInterval.point_contains (20011/12500:ℚ))
  have h0 : (((2196073/78125000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight44Corner2.range
    (RatInterval.point (20011/12500:ℚ)) (RatInterval.point (9311/12500:ℚ))
    (RatInterval.point (20011/12500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight44Corner3 : MinorBoxPowers := ⟨⟨(44991519157649,45076282567352),(44991519157649,45076282567352)⟩,⟨(44991519157649,45076282567352),(44991519157649,45076282567352)⟩,⟨(44991519157649,45076282567352),(44991519157649,45076282567352)⟩,⟨(30819543331129,30935779922447),(30819543331129,30935779922447)⟩,⟨(806971217224093,807793030728766),(809537827154596,810362851032297)⟩⟩
private theorem minor310Cell24Weight44Corner3Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (2196073/78125000 : ℝ)≤minorWeight p (20011/12500 : ℝ) (20011/12500 : ℝ) (20011/12500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight44Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (20011/12500:ℚ))
    (RatInterval.point_contains (20011/12500:ℚ)) (RatInterval.point_contains (20011/12500:ℚ))
  have h0 : (((2196073/78125000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight44Corner3.range
    (RatInterval.point (20011/12500:ℚ)) (RatInterval.point (20011/12500:ℚ))
    (RatInterval.point (20011/12500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell24Weight44 (p x y z : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(9311/12500:ℚ), (20011/12500:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(9311/12500:ℚ), (20011/12500:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(9311/12500:ℚ), (20011/12500:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (2196073/78125000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(799/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(9311/12500:ℚ), (20011/12500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell24Weight44Corner0Sound p hp) (minor310Cell24Weight44Corner1Sound p hp) (minor310Cell24Weight44Corner2Sound p hp) (minor310Cell24Weight44Corner3Sound p hp)


private def minor310Cell24Weight45Corner0 : MinorBoxPowers := ⟨⟨(2550106120406,2554465583481),(2550106120406,2554465583481)⟩,⟨(5944845363395,5948711219429),(5944845363395,5948711219429)⟩,⟨(15631127219845,15639868209743),(15631127219845,15639868209743)⟩,⟨(4929036747344,4940673813525),(4929036747344,4940673813525)⟩,⟨(44187230083291,44202453316253),(44239667999886,44254921466398)⟩⟩
private theorem minor310Cell24Weight45Corner0Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (452875277/5000000000 : ℝ)≤minorWeight p (24467/37500 : ℝ) (17/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight45Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (24467/37500:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((452875277/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight45Corner0.range
    (RatInterval.point (24467/37500:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight45Corner1 : MinorBoxPowers := ⟨⟨(2550106120406,2554465583481),(2550106120406,2554465583481)⟩,⟨(15631127219845,15639868209743),(15631127219845,15639868209743)⟩,⟨(15631127219845,15639868209743),(15631127219845,15639868209743)⟩,⟨(7084296892107,7092441532907),(7084296892107,7092441532907)⟩,⟨(78092254875938,78129472445321),(78177379120742,78214657013118)⟩⟩
private theorem minor310Cell24Weight45Corner1Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (452875277/5000000000 : ℝ)≤minorWeight p (24467/37500 : ℝ) (23/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight45Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (24467/37500:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((452875277/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight45Corner1.range
    (RatInterval.point (24467/37500:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight45Corner2 : MinorBoxPowers := ⟨⟨(10057213966620,10057285778303),(10057213966620,10057285778303)⟩,⟨(5944845363395,5948711219429),(5944845363395,5948711219429)⟩,⟨(15631127219845,15639868209743),(15631127219845,15639868209743)⟩,⟨(8245803997247,8251107221405),(8245803997247,8251107221405)⟩,⟨(69790386367095,69821828101059),(69837584937182,69869058885326)⟩⟩
private theorem minor310Cell24Weight45Corner2Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (452875277/5000000000 : ℝ)≤minorWeight p (37567/37500 : ℝ) (17/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight45Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (37567/37500:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((452875277/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight45Corner2.range
    (RatInterval.point (37567/37500:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight45Corner3 : MinorBoxPowers := ⟨⟨(10057213966620,10057285778303),(10057213966620,10057285778303)⟩,⟨(15631127219845,15639868209743),(15631127219845,15639868209743)⟩,⟨(15631127219845,15639868209743),(15631127219845,15639868209743)⟩,⟨(11844638557064,11851346748856),(11844638557064,11851346748856)⟩,⟨(109526727705592,109587520110784),(109605240930100,109666095131719)⟩⟩
private theorem minor310Cell24Weight45Corner3Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (452875277/5000000000 : ℝ)≤minorWeight p (37567/37500 : ℝ) (23/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight45Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (37567/37500:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((452875277/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight45Corner3.range
    (RatInterval.point (37567/37500:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell24Weight45 (p x y z : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(24467/37500:ℚ), (37567/37500:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (452875277/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(799/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell24Weight45Corner0Sound p hp) (minor310Cell24Weight45Corner1Sound p hp) (minor310Cell24Weight45Corner2Sound p hp) (minor310Cell24Weight45Corner3Sound p hp)


private def minor310Cell24Weight46Corner0 : MinorBoxPowers := ⟨⟨(5944845363395,5948711219429),(5944845363395,5948711219429)⟩,⟨(5944845363395,5948711219429),(5944845363395,5948711219429)⟩,⟨(10057213966620,10057285778303),(10057213966620,10057285778303)⟩,⟨(6770261159649,6779069249105),(6770261159649,6779069249105)⟩,⟨(37664646024993,37676227106098),(37687242855509,37698836126352)⟩⟩
private theorem minor310Cell24Weight46Corner0Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (159230723/1250000000 : ℝ)≤minorWeight p (17/20 : ℝ) (17/20 : ℝ) (37567/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight46Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (17/20:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (37567/37500:ℚ))
  have h0 : (((159230723/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight46Corner0.range
    (RatInterval.point (17/20:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (37567/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight46Corner1 : MinorBoxPowers := ⟨⟨(5944845363395,5948711219429),(5944845363395,5948711219429)⟩,⟨(15631127219845,15639868209743),(15631127219845,15639868209743)⟩,⟨(10057213966620,10057285778303),(10057213966620,10057285778303)⟩,⟨(9730611182376,9731496980268),(9730611182376,9731496980268)⟩,⟨(69790386367095,69821828101059),(69837584937182,69869058885326)⟩⟩
private theorem minor310Cell24Weight46Corner1Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (159230723/1250000000 : ℝ)≤minorWeight p (17/20 : ℝ) (23/20 : ℝ) (37567/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight46Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (17/20:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (37567/37500:ℚ))
  have h0 : (((159230723/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight46Corner1.range
    (RatInterval.point (17/20:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (37567/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight46Corner2 : MinorBoxPowers := ⟨⟨(15631127219845,15639868209743),(15631127219845,15639868209743)⟩,⟨(5944845363395,5948711219429),(5944845363395,5948711219429)⟩,⟨(10057213966620,10057285778303),(10057213966620,10057285778303)⟩,⟨(9730611182376,9731496980268),(9730611182376,9731496980268)⟩,⟨(69790386367095,69821828101059),(69837584937182,69869058885326)⟩⟩
private theorem minor310Cell24Weight46Corner2Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (159230723/1250000000 : ℝ)≤minorWeight p (23/20 : ℝ) (17/20 : ℝ) (37567/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight46Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (23/20:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (37567/37500:ℚ))
  have h0 : (((159230723/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight46Corner2.range
    (RatInterval.point (23/20:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (37567/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight46Corner3 : MinorBoxPowers := ⟨⟨(15631127219845,15639868209743),(15631127219845,15639868209743)⟩,⟨(15631127219845,15639868209743),(15631127219845,15639868209743)⟩,⟨(10057213966620,10057285778303),(10057213966620,10057285778303)⟩,⟨(13969769299739,13985397571799),(13969769299739,13985397571799)⟩,⟨(109526727705592,109587520110784),(109605240930100,109666095131719)⟩⟩
private theorem minor310Cell24Weight46Corner3Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (159230723/1250000000 : ℝ)≤minorWeight p (23/20 : ℝ) (23/20 : ℝ) (37567/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight46Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (23/20:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (37567/37500:ℚ))
  have h0 : (((159230723/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight46Corner3.range
    (RatInterval.point (23/20:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (37567/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell24Weight46 (p x y z : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(24467/37500:ℚ), (37567/37500:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (159230723/1250000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(799/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(24467/37500:ℚ), (37567/37500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell24Weight46Corner0Sound p hp) (minor310Cell24Weight46Corner1Sound p hp) (minor310Cell24Weight46Corner2Sound p hp) (minor310Cell24Weight46Corner3Sound p hp)


private theorem minor310Cell24Weight47First (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (9329/18750:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(17/10 : ℝ)^p) (9329/18750 : ℝ) := by
  let v0 : ℝ := (17/10 : ℝ)
  have h0 : (⟨(17/10:ℚ), (17/10:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17/10:ℚ)
  let v2 : ℝ := (9329/18750 : ℝ)
  have h2 : (⟨(9329/18750:ℚ), (9329/18750:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (9329/18750:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(299/250:ℚ), (6/5:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1049/250:ℚ), (21/5:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (8392105257/78125000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (9329/18750:ℚ) (1071194236314,1074189472896)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(54514841374139/10000000000000:ℚ), (13657668179291/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (54514841374139,54630672717164)) (right:=powerIntervalFromScaled (17/10:ℚ) (54514841374139,54630672717164)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(54514841374139/10000000000000:ℚ), (2785243109503/500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(6519975028347/1000000000000:ℚ), (8355729328509/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(535597118157/5000000000000:ℚ), (8392105257/78125000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (9329/18750:ℚ) (1071194236314,1074189472896)) (right:=powerIntervalFromScaled (9329/18750:ℚ) (1071194236314,1074189472896)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(4494731015573/10000000000000:ℚ), (1127898946541/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(30344077248653/5000000000000:ℚ), (62351103612499/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (30344077248653/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell24Weight47Second (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((9329/18750 : ℝ)^p+(17/10 : ℝ)^p) (9329/18750 : ℝ) := by
  let v0 : ℝ := (9329/18750 : ℝ)
  have h0 : (⟨(9329/18750:ℚ), (9329/18750:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (9329/18750:ℚ)
  let v2 : ℝ := (17/10 : ℝ)
  have h2 : (⟨(17/10:ℚ), (17/10:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17/10:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(299/250:ℚ), (6/5:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1049/250:ℚ), (21/5:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(535597118157/5000000000000:ℚ), (8392105257/78125000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (9329/18750:ℚ) (1071194236314,1074189472896)) (right:=powerIntervalFromScaled (9329/18750:ℚ) (1071194236314,1074189472896)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(54514841374139/10000000000000:ℚ), (13657668179291/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (54514841374139,54630672717164)) (right:=powerIntervalFromScaled (17/10:ℚ) (54514841374139,54630672717164)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(55586035610453/10000000000000:ℚ), (2785243109503/500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(66480898590101/10000000000000:ℚ), (8355729328509/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(4494731015573/10000000000000:ℚ), (1127898946541/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(61969302803937/10000000000000:ℚ), (62351103612499/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (61969302803937/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell24Weight47Data : MinorBoxPowers := ⟨⟨(1071194236314,1074189472896),(1071194236314,1074189472896)⟩,⟨(1071194236314,1074189472896),(1071194236314,1074189472896)⟩,⟨(54514841374139,54630672717164),(54514841374139,54630672717164)⟩,⟨(1872410942149,1882896724171),(1872410942149,1882896724171)⟩,⟨(186562250490492,186688850061178),(187239513317551,187366729870930)⟩⟩

private theorem minor310Cell24Weight47 (p x y z : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (9329/18750:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (9329/18750:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(17/10 : ℝ)^p) : minorWeight p x y z≤(100925923/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(799/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (9329/18750:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (9329/18750:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(17/10 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell24Weight47First p hp y hy)
  have boundY : minorWeight p (9329/18750 : ℝ) y (17/10 : ℝ)≤minorWeight p (9329/18750 : ℝ) (9329/18750 : ℝ) (17/10 : ℝ) := by
    rw [minorWeight_swap p (9329/18750 : ℝ) y,minorWeight_swap p (9329/18750 : ℝ) (9329/18750 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(9329/18750 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell24Weight47Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell24Weight47Data) (by decide +kernel) hp
    (RatInterval.point_contains (9329/18750:ℚ)) (RatInterval.point_contains (9329/18750:ℚ)) (RatInterval.point_contains (17/10:ℚ))
  have exactUpper : ((minor310Cell24Weight47Data.range (RatInterval.point (9329/18750:ℚ)) (RatInterval.point (9329/18750:ℚ)) (RatInterval.point (17/10:ℚ))).hi:ℝ)≤
      (((100925923/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private theorem minor310Cell24Weight48First (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (9329/18750 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (9329/18750 : ℝ)
  have h2 : (⟨(9329/18750:ℚ), (9329/18750:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (9329/18750:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(299/250:ℚ), (6/5:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1049/250:ℚ), (21/5:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(54514841374139/10000000000000:ℚ), (143723927079207/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (54514841374139,54630672717164)) (right:=powerIntervalFromScaled (23/10:ℚ) (143245887967463,143723927079207)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(54514841374139/10000000000000:ℚ), (143723927079209/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(6519975028347/1000000000000:ℚ), (172468712495051/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(535597118157/5000000000000:ℚ), (8392105257/78125000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (9329/18750:ℚ) (1071194236314,1074189472896)) (right:=powerIntervalFromScaled (9329/18750:ℚ) (1071194236314,1074189472896)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(4494731015573/10000000000000:ℚ), (1127898946541/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(30344077248653/5000000000000:ℚ), (83986990739739/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (30344077248653/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell24Weight48Second (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((9329/18750 : ℝ)^p+(0 : ℝ)^p) (17/10 : ℝ)≤0 := by
  let v0 : ℝ := (9329/18750 : ℝ)
  have h0 : (⟨(9329/18750:ℚ), (9329/18750:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (9329/18750:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (17/10 : ℝ)
  have h4 : (⟨(17/10:ℚ), (17/10:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17/10:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(299/250:ℚ), (6/5:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1049/250:ℚ), (21/5:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(535597118157/5000000000000:ℚ), (8392105257/78125000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (9329/18750:ℚ) (1071194236314,1074189472896)) (right:=powerIntervalFromScaled (9329/18750:ℚ) (1071194236314,1074189472896)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(535597118157/5000000000000:ℚ), (537094736449/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(1281148306631/10000000000000:ℚ), (644513683739/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(54514841374139/10000000000000:ℚ), (13657668179291/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (54514841374139,54630672717164)) (right:=powerIntervalFromScaled (17/10:ℚ) (54514841374139,54630672717164)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(228744274405887/10000000000000:ℚ), (229448825412089/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-114083838552729/5000000000000:ℚ), (-227455247038409/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-227455247038409/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell24Weight48Data : MinorBoxPowers := ⟨⟨(1071194236314,1074189472896),(1071194236314,1074189472896)⟩,⟨(54514841374139,54630672717164),(54514841374139,54630672717164)⟩,⟨(0,2),(0,2)⟩,⟨(8179736071067,8185216289961),(8179736071067,8185216289961)⟩,⟨(180650120056629,180771358165938),(181302120705702,181423947910536)⟩⟩

private theorem minor310Cell24Weight48 (p x y z : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (9329/18750:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (9329/18750:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(1812391/40000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(799/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (9329/18750:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell24Weight48First p hp y hy)
  have boundY : minorWeight p (9329/18750 : ℝ) y (0 : ℝ)≤minorWeight p (9329/18750 : ℝ) (17/10 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (9329/18750 : ℝ) y,minorWeight_swap p (9329/18750 : ℝ) (17/10 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(17/10 : ℝ)) (by norm_num : 0≤(9329/18750 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell24Weight48Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell24Weight48Data) (by decide +kernel) hp
    (RatInterval.point_contains (9329/18750:ℚ)) (RatInterval.point_contains (17/10:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell24Weight48Data.range (RatInterval.point (9329/18750:ℚ)) (RatInterval.point (17/10:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((1812391/40000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell24Weight49Corner0 : MinorBoxPowers := ⟨⟨(3167831271053,3172386470564),(3167831271053,3172386470564)⟩,⟨(3167831271053,3172386470564),(3167831271053,3172386470564)⟩,⟨(49318898509931,49417494133468),(49318898509931,49417494133468)⟩,⟨(4222518210200,4234670525361),(4222518210200,4234670525361)⟩,⟨(181026001929479,181147579588989),(181617443563600,181739555864200)⟩⟩
private theorem minor310Cell24Weight49Corner0Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (116169487/5000000000 : ℝ)≤minorWeight p (26183/37500 : ℝ) (26183/37500 : ℝ) (61783/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight49Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (26183/37500:ℚ))
    (RatInterval.point_contains (26183/37500:ℚ)) (RatInterval.point_contains (61783/37500:ℚ))
  have h0 : (((116169487/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight49Corner0.range
    (RatInterval.point (26183/37500:ℚ)) (RatInterval.point (26183/37500:ℚ))
    (RatInterval.point (61783/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight49Corner1 : MinorBoxPowers := ⟨⟨(3167831271053,3172386470564),(3167831271053,3172386470564)⟩,⟨(49318898509931,49417494133468),(49318898509931,49417494133468)⟩,⟨(49318898509931,49417494133468),(49318898509931,49417494133468)⟩,⟨(11823545634322,11830171358423),(11823545634322,11830171358423)⟩,⟨(501442037595311,501897338967152),(503119657116282,503576871657628)⟩⟩
private theorem minor310Cell24Weight49Corner1Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (116169487/5000000000 : ℝ)≤minorWeight p (26183/37500 : ℝ) (61783/37500 : ℝ) (61783/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight49Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (26183/37500:ℚ))
    (RatInterval.point_contains (61783/37500:ℚ)) (RatInterval.point_contains (61783/37500:ℚ))
  have h0 : (((116169487/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight49Corner1.range
    (RatInterval.point (26183/37500:ℚ)) (RatInterval.point (61783/37500:ℚ))
    (RatInterval.point (61783/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight49Corner2 : MinorBoxPowers := ⟨⟨(49318898509931,49417494133468),(49318898509931,49417494133468)⟩,⟨(3167831271053,3172386470564),(3167831271053,3172386470564)⟩,⟨(49318898509931,49417494133468),(49318898509931,49417494133468)⟩,⟨(11823545634322,11830171358423),(11823545634322,11830171358423)⟩,⟨(501442037595311,501897338967152),(503119657116282,503576871657628)⟩⟩
private theorem minor310Cell24Weight49Corner2Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (116169487/5000000000 : ℝ)≤minorWeight p (61783/37500 : ℝ) (26183/37500 : ℝ) (61783/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight49Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (61783/37500:ℚ))
    (RatInterval.point_contains (26183/37500:ℚ)) (RatInterval.point_contains (61783/37500:ℚ))
  have h0 : (((116169487/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight49Corner2.range
    (RatInterval.point (61783/37500:ℚ)) (RatInterval.point (26183/37500:ℚ))
    (RatInterval.point (61783/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight49Corner3 : MinorBoxPowers := ⟨⟨(49318898509931,49417494133468),(49318898509931,49417494133468)⟩,⟨(49318898509931,49417494133468),(49318898509931,49417494133468)⟩,⟨(49318898509931,49417494133468),(49318898509931,49417494133468)⟩,⟨(33012304152059,33144428846151),(33012304152059,33144428846151)⟩,⟨(942203082523627,943196491614007),(945383103747781,946380604914058)⟩⟩
private theorem minor310Cell24Weight49Corner3Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (116169487/5000000000 : ℝ)≤minorWeight p (61783/37500 : ℝ) (61783/37500 : ℝ) (61783/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight49Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (61783/37500:ℚ))
    (RatInterval.point_contains (61783/37500:ℚ)) (RatInterval.point_contains (61783/37500:ℚ))
  have h0 : (((116169487/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight49Corner3.range
    (RatInterval.point (61783/37500:ℚ)) (RatInterval.point (61783/37500:ℚ))
    (RatInterval.point (61783/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell24Weight49 (p x y z : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(26183/37500:ℚ), (61783/37500:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(26183/37500:ℚ), (61783/37500:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(26183/37500:ℚ), (61783/37500:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (116169487/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(799/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(26183/37500:ℚ), (61783/37500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell24Weight49Corner0Sound p hp) (minor310Cell24Weight49Corner1Sound p hp) (minor310Cell24Weight49Corner2Sound p hp) (minor310Cell24Weight49Corner3Sound p hp)


private def minor310Cell24Weight50Corner0 : MinorBoxPowers := ⟨⟨(2347450974184,2351707397385),(2347450974184,2351707397385)⟩,⟨(5615607191668,5619659157815),(5615607191668,5619659157815)⟩,⟨(16292122146734,16302077789717),(16292122146734,16302077789717)⟩,⟨(4677324161362,4689186198898),(4677324161362,4689186198898)⟩,⟨(44586882125459,44602336144364),(44643539272649,44659026076620)⟩⟩
private theorem minor310Cell24Weight50Corner0Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (844062803/10000000000 : ℝ)≤minorWeight p (11921/18750 : ℝ) (167/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight50Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (11921/18750:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((844062803/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight50Corner0.range
    (RatInterval.point (11921/18750:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight50Corner1 : MinorBoxPowers := ⟨⟨(2347450974184,2351707397385),(2347450974184,2351707397385)⟩,⟨(16292122146734,16302077789717),(16292122146734,16302077789717)⟩,⟨(16292122146734,16302077789717),(16292122146734,16302077789717)⟩,⟨(6975330815989,6983711017279),(6975330815989,6983711017279)⟩,⟨(82503186083037,82543557256001),(82599509718230,82639950379295)⟩⟩
private theorem minor310Cell24Weight50Corner1Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (844062803/10000000000 : ℝ)≤minorWeight p (11921/18750 : ℝ) (233/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight50Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (11921/18750:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((844062803/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight50Corner1.range
    (RatInterval.point (11921/18750:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight50Corner2 : MinorBoxPowers := ⟨⟨(10601806272125,10602581722391),(10601806272125,10602581722391)⟩,⟨(5615607191668,5619659157815),(5615607191668,5619659157815)⟩,⟨(16292122146734,16302077789717),(16292122146734,16302077789717)⟩,⟨(8232905515869,8238243433506),(8232905515869,8238243433506)⟩,⟨(73083260196985,73116966883943),(73139336893398,73173082454417)⟩⟩
private theorem minor310Cell24Weight50Corner2Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (844062803/10000000000 : ℝ)≤minorWeight p (9548/9375 : ℝ) (167/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight50Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (9548/9375:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((844062803/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight50Corner2.range
    (RatInterval.point (9548/9375:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight50Corner3 : MinorBoxPowers := ⟨⟨(10601806272125,10602581722391),(10601806272125,10602581722391)⟩,⟨(16292122146734,16302077789717),(16292122146734,16302077789717)⟩,⟨(16292122146734,16302077789717),(16292122146734,16302077789717)⟩,⟨(12269402192456,12277797640020),(12269402192456,12277797640020)⟩,⟨(118003162307435,118070699874581),(118098542173476,118166156463068)⟩⟩
private theorem minor310Cell24Weight50Corner3Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (844062803/10000000000 : ℝ)≤minorWeight p (9548/9375 : ℝ) (233/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight50Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (9548/9375:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((844062803/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight50Corner3.range
    (RatInterval.point (9548/9375:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell24Weight50 (p x y z : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(11921/18750:ℚ), (9548/9375:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (844062803/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(799/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell24Weight50Corner0Sound p hp) (minor310Cell24Weight50Corner1Sound p hp) (minor310Cell24Weight50Corner2Sound p hp) (minor310Cell24Weight50Corner3Sound p hp)


private def minor310Cell24Weight51Corner0 : MinorBoxPowers := ⟨⟨(5615607191668,5619659157815),(5615607191668,5619659157815)⟩,⟨(5615607191668,5619659157815),(5615607191668,5619659157815)⟩,⟨(10601806272125,10602581722391),(10601806272125,10602581722391)⟩,⟨(6487054418684,6496419321582),(6487054418684,6496419321582)⟩,⟨(37335498008440,37346901889889),(37361118925885,37372536576494)⟩⟩
private theorem minor310Cell24Weight51Corner0Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (304858643/2500000000 : ℝ)≤minorWeight p (167/200 : ℝ) (167/200 : ℝ) (9548/9375 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight51Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (167/200:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (9548/9375:ℚ))
  have h0 : (((304858643/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight51Corner0.range
    (RatInterval.point (167/200:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (9548/9375:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight51Corner1 : MinorBoxPowers := ⟨⟨(5615607191668,5619659157815),(5615607191668,5619659157815)⟩,⟨(16292122146734,16302077789717),(16292122146734,16302077789717)⟩,⟨(10601806272125,10602581722391),(10601806272125,10602581722391)⟩,⟨(9674195978426,9675264164103),(9674195978426,9675264164103)⟩,⟨(73083260196985,73116966883943),(73139336893398,73173082454417)⟩⟩
private theorem minor310Cell24Weight51Corner1Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (304858643/2500000000 : ℝ)≤minorWeight p (167/200 : ℝ) (233/200 : ℝ) (9548/9375 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight51Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (167/200:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (9548/9375:ℚ))
  have h0 : (((304858643/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight51Corner1.range
    (RatInterval.point (167/200:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (9548/9375:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight51Corner2 : MinorBoxPowers := ⟨⟨(16292122146734,16302077789717),(16292122146734,16302077789717)⟩,⟨(5615607191668,5619659157815),(5615607191668,5619659157815)⟩,⟨(10601806272125,10602581722391),(10601806272125,10602581722391)⟩,⟨(9674195978426,9675264164103),(9674195978426,9675264164103)⟩,⟨(73083260196985,73116966883943),(73139336893398,73173082454417)⟩⟩
private theorem minor310Cell24Weight51Corner2Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (304858643/2500000000 : ℝ)≤minorWeight p (233/200 : ℝ) (167/200 : ℝ) (9548/9375 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight51Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (233/200:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (9548/9375:ℚ))
  have h0 : (((304858643/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight51Corner2.range
    (RatInterval.point (233/200:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (9548/9375:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight51Corner3 : MinorBoxPowers := ⟨⟨(16292122146734,16302077789717),(16292122146734,16302077789717)⟩,⟨(16292122146734,16302077789717),(16292122146734,16302077789717)⟩,⟨(10601806272125,10602581722391),(10601806272125,10602581722391)⟩,⟨(14409589654128,14427205598808),(14409589654128,14427205598808)⟩,⟨(118003162307435,118070699874581),(118098542173476,118166156463068)⟩⟩
private theorem minor310Cell24Weight51Corner3Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (304858643/2500000000 : ℝ)≤minorWeight p (233/200 : ℝ) (233/200 : ℝ) (9548/9375 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight51Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (233/200:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (9548/9375:ℚ))
  have h0 : (((304858643/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight51Corner3.range
    (RatInterval.point (233/200:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (9548/9375:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell24Weight51 (p x y z : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(11921/18750:ℚ), (9548/9375:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (304858643/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(799/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(11921/18750:ℚ), (9548/9375:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell24Weight51Corner0Sound p hp) (minor310Cell24Weight51Corner1Sound p hp) (minor310Cell24Weight51Corner2Sound p hp) (minor310Cell24Weight51Corner3Sound p hp)


private theorem minor310Cell24Weight52First (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (39691/75000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(167/100 : ℝ)^p) (39691/75000 : ℝ) := by
  let v0 : ℝ := (167/100 : ℝ)
  have h0 : (⟨(167/100:ℚ), (167/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (167/100:ℚ)
  let v2 : ℝ := (39691/75000 : ℝ)
  have h2 : (⟨(39691/75000:ℚ), (39691/75000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (39691/75000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(299/250:ℚ), (6/5:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1049/250:ℚ), (21/5:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (1308350079179/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (39691/75000:ℚ) (1305023968467,1308350079179)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(10299872233313/2000000000000:ℚ), (25802554973521/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (51499361166565,51605109947042)) (right:=powerIntervalFromScaled (167/100:ℚ) (51499361166565,51605109947042)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(10299872233313/2000000000000:ℚ), (52913460026221/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(61593235955211/10000000000000:ℚ), (31748076015733/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(1305023968467/10000000000000:ℚ), (1308350079179/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (39691/75000:ℚ) (1305023968467,1308350079179)) (right:=powerIntervalFromScaled (39691/75000:ℚ) (1305023968467,1308350079179)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(5475880571687/10000000000000:ℚ), (686883791569/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(56098165622659/10000000000000:ℚ), (58020271459779/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (56098165622659/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell24Weight52Second (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((39691/75000 : ℝ)^p+(167/100 : ℝ)^p) (39691/75000 : ℝ) := by
  let v0 : ℝ := (39691/75000 : ℝ)
  have h0 : (⟨(39691/75000:ℚ), (39691/75000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (39691/75000:ℚ)
  let v2 : ℝ := (167/100 : ℝ)
  have h2 : (⟨(167/100:ℚ), (167/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (167/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(299/250:ℚ), (6/5:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1049/250:ℚ), (21/5:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(1305023968467/10000000000000:ℚ), (1308350079179/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (39691/75000:ℚ) (1305023968467,1308350079179)) (right:=powerIntervalFromScaled (39691/75000:ℚ) (1305023968467,1308350079179)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(10299872233313/2000000000000:ℚ), (25802554973521/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (51499361166565,51605109947042)) (right:=powerIntervalFromScaled (167/100:ℚ) (51499361166565,51605109947042)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(6600548141879/1250000000000:ℚ), (52913460026221/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(31577022310749/5000000000000:ℚ), (31748076015733/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(5475880571687/10000000000000:ℚ), (686883791569/1250000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(28829487144473/5000000000000:ℚ), (58020271459779/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (28829487144473/5000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell24Weight52Data : MinorBoxPowers := ⟨⟨(1305023968467,1308350079179),(1305023968467,1308350079179)⟩,⟨(1305023968467,1308350079179),(1305023968467,1308350079179)⟩,⟨(51499361166565,51605109947042),(51499361166565,51605109947042)⟩,⟨(2171270171247,2182352095172),(2171270171247,2182352095172)⟩,⟨(172627921743539,172741956948665),(173233348078769,173347923910392)⟩⟩

private theorem minor310Cell24Weight52 (p x y z : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (39691/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (39691/75000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(167/100 : ℝ)^p) : minorWeight p x y z≤(15802427/1250000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(799/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (39691/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (39691/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(167/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell24Weight52First p hp y hy)
  have boundY : minorWeight p (39691/75000 : ℝ) y (167/100 : ℝ)≤minorWeight p (39691/75000 : ℝ) (39691/75000 : ℝ) (167/100 : ℝ) := by
    rw [minorWeight_swap p (39691/75000 : ℝ) y,minorWeight_swap p (39691/75000 : ℝ) (39691/75000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(39691/75000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell24Weight52Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell24Weight52Data) (by decide +kernel) hp
    (RatInterval.point_contains (39691/75000:ℚ)) (RatInterval.point_contains (39691/75000:ℚ)) (RatInterval.point_contains (167/100:ℚ))
  have exactUpper : ((minor310Cell24Weight52Data.range (RatInterval.point (39691/75000:ℚ)) (RatInterval.point (39691/75000:ℚ)) (RatInterval.point (167/100:ℚ))).hi:ℝ)≤
      (((15802427/1250000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell24Weight53First (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (39691/75000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (39691/75000 : ℝ)
  have h2 : (⟨(39691/75000:ℚ), (39691/75000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (39691/75000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(299/250:ℚ), (6/5:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1049/250:ℚ), (21/5:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(10299872233313/2000000000000:ℚ), (149809359520641/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (51499361166565,51605109947042)) (right:=powerIntervalFromScaled (233/100:ℚ) (149303340121262,149809359520641)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(10299872233313/2000000000000:ℚ), (149809359520643/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(61593235955211/10000000000000:ℚ), (44942807856193/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(1305023968467/10000000000000:ℚ), (1308350079179/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (39691/75000:ℚ) (1305023968467,1308350079179)) (right:=powerIntervalFromScaled (39691/75000:ℚ) (1305023968467,1308350079179)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(5475880571687/10000000000000:ℚ), (686883791569/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(56098165622659/10000000000000:ℚ), (34859070170617/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (56098165622659/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell24Weight53Second (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((39691/75000 : ℝ)^p+(0 : ℝ)^p) (167/100 : ℝ)≤0 := by
  let v0 : ℝ := (39691/75000 : ℝ)
  have h0 : (⟨(39691/75000:ℚ), (39691/75000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (39691/75000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (167/100 : ℝ)
  have h4 : (⟨(167/100:ℚ), (167/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (167/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(299/250:ℚ), (6/5:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1049/250:ℚ), (21/5:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(1305023968467/10000000000000:ℚ), (1308350079179/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (39691/75000:ℚ) (1305023968467,1308350079179)) (right:=powerIntervalFromScaled (39691/75000:ℚ) (1305023968467,1308350079179)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(1305023968467/10000000000000:ℚ), (1308350079181/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(780404333143/5000000000000:ℚ), (785010047509/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(10299872233313/2000000000000:ℚ), (25802554973521/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (51499361166565,51605109947042)) (right:=powerIntervalFromScaled (167/100:ℚ) (51499361166565,51605109947042)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(108045659727453/5000000000000:ℚ), (216741461777577/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-215180653111291/10000000000000:ℚ), (-13407581209993/625000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-13407581209993/625000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell24Weight53Data : MinorBoxPowers := ⟨⟨(1305023968467,1308350079179),(1305023968467,1308350079179)⟩,⟨(51499361166565,51605109947042),(51499361166565,51605109947042)⟩,⟨(0,2),(0,2)⟩,⟨(8622172322987,8626434109455),(8622172322987,8626434109455)⟩,⟨(165662023503204,165769874271693),(166239758796492,166348119941479)⟩⟩

private theorem minor310Cell24Weight53 (p x y z : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (39691/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (39691/75000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(520724903/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(799/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (39691/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell24Weight53First p hp y hy)
  have boundY : minorWeight p (39691/75000 : ℝ) y (0 : ℝ)≤minorWeight p (39691/75000 : ℝ) (167/100 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (39691/75000 : ℝ) y,minorWeight_swap p (39691/75000 : ℝ) (167/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(167/100 : ℝ)) (by norm_num : 0≤(39691/75000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell24Weight53Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell24Weight53Data) (by decide +kernel) hp
    (RatInterval.point_contains (39691/75000:ℚ)) (RatInterval.point_contains (167/100:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell24Weight53Data.range (RatInterval.point (39691/75000:ℚ)) (RatInterval.point (167/100:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((520724903/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell24Weight54Corner0 : MinorBoxPowers := ⟨⟨(2538783617766,2543137870614),(2538783617766,2543137870614)⟩,⟨(2538783617766,2543137870614),(2538783617766,2543137870614)⟩,⟨(53923991619358,54037830521984),(53923991619358,54037830521984)⟩,⟨(3576590885184,3588869785866),(3576590885184,3588869785866)⟩,⟨(199770169168007,199908901536117),(200470694939243,200610076591183)⟩⟩
private theorem minor310Cell24Weight54Corner0Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (22285713/1250000000 : ℝ)≤minorWeight p (24433/37500 : ℝ) (24433/37500 : ℝ) (63533/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight54Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (24433/37500:ℚ))
    (RatInterval.point_contains (24433/37500:ℚ)) (RatInterval.point_contains (63533/37500:ℚ))
  have h0 : (((22285713/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight54Corner0.range
    (RatInterval.point (24433/37500:ℚ)) (RatInterval.point (24433/37500:ℚ))
    (RatInterval.point (63533/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight54Corner1 : MinorBoxPowers := ⟨⟨(2538783617766,2543137870614),(2538783617766,2543137870614)⟩,⟨(53923991619358,54037830521984),(53923991619358,54037830521984)⟩,⟨(53923991619358,54037830521984),(53923991619358,54037830521984)⟩,⟨(11254460793068,11258909987448),(11254460793068,11258909987448)⟩,⟨(574797089945402,575337206153122),(576836958089228,577379465263617)⟩⟩
private theorem minor310Cell24Weight54Corner1Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (22285713/1250000000 : ℝ)≤minorWeight p (24433/37500 : ℝ) (63533/37500 : ℝ) (63533/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight54Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (24433/37500:ℚ))
    (RatInterval.point_contains (63533/37500:ℚ)) (RatInterval.point_contains (63533/37500:ℚ))
  have h0 : (((22285713/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight54Corner1.range
    (RatInterval.point (24433/37500:ℚ)) (RatInterval.point (63533/37500:ℚ))
    (RatInterval.point (63533/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight54Corner2 : MinorBoxPowers := ⟨⟨(53923991619358,54037830521984),(53923991619358,54037830521984)⟩,⟨(2538783617766,2543137870614),(2538783617766,2543137870614)⟩,⟨(53923991619358,54037830521984),(53923991619358,54037830521984)⟩,⟨(11254460793068,11258909987448),(11254460793068,11258909987448)⟩,⟨(574797089945402,575337206153122),(576836958089228,577379465263617)⟩⟩
private theorem minor310Cell24Weight54Corner2Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (22285713/1250000000 : ℝ)≤minorWeight p (63533/37500 : ℝ) (24433/37500 : ℝ) (63533/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight54Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (63533/37500:ℚ))
    (RatInterval.point_contains (24433/37500:ℚ)) (RatInterval.point_contains (63533/37500:ℚ))
  have h0 : (((22285713/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight54Corner2.range
    (RatInterval.point (63533/37500:ℚ)) (RatInterval.point (24433/37500:ℚ))
    (RatInterval.point (63533/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight54Corner3 : MinorBoxPowers := ⟨⟨(53923991619358,54037830521984),(53923991619358,54037830521984)⟩,⟨(53923991619358,54037830521984),(53923991619358,54037830521984)⟩,⟨(53923991619358,54037830521984),(53923991619358,54037830521984)⟩,⟨(35293252555900,35442424972475),(35293252555900,35442424972475)⟩,⟨(1095346382697287,1096539541909795),(1099250456868286,1100448776443809)⟩⟩
private theorem minor310Cell24Weight54Corner3Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (22285713/1250000000 : ℝ)≤minorWeight p (63533/37500 : ℝ) (63533/37500 : ℝ) (63533/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight54Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (63533/37500:ℚ))
    (RatInterval.point_contains (63533/37500:ℚ)) (RatInterval.point_contains (63533/37500:ℚ))
  have h0 : (((22285713/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight54Corner3.range
    (RatInterval.point (63533/37500:ℚ)) (RatInterval.point (63533/37500:ℚ))
    (RatInterval.point (63533/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell24Weight54 (p x y z : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(24433/37500:ℚ), (63533/37500:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(24433/37500:ℚ), (63533/37500:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(24433/37500:ℚ), (63533/37500:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (22285713/1250000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(799/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(24433/37500:ℚ), (63533/37500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell24Weight54Corner0Sound p hp) (minor310Cell24Weight54Corner1Sound p hp) (minor310Cell24Weight54Corner2Sound p hp) (minor310Cell24Weight54Corner3Sound p hp)


private def minor310Cell24Weight55Corner0 : MinorBoxPowers := ⟨⟨(2156152467109,2160291557232),(2156152467109,2160291557232)⟩,⟨(5299126995061,5303335131966),(5299126995061,5303335131966)⟩,⟨(16972073166928,16983313379996),(16972073166928,16983313379996)⟩,⟨(4433088722676,4445125924842),(4433088722676,4445125924842)⟩,⟨(45122143699289,45137908114600),(45183203267867,45199003185338)⟩⟩
private theorem minor310Cell24Weight55Corner0Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (196330849/2500000000 : ℝ)≤minorWeight p (7739/12500 : ℝ) (41/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight55Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (7739/12500:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((196330849/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight55Corner0.range
    (RatInterval.point (7739/12500:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight55Corner1 : MinorBoxPowers := ⟨⟨(2156152467109,2160291557232),(2156152467109,2160291557232)⟩,⟨(16972073166928,16983313379996),(16972073166928,16983313379996)⟩,⟨(16972073166928,16983313379996),(16972073166928,16983313379996)⟩,⟨(6861012477661,6869633722052),(6861012477661,6869633722052)⟩,⟨(87213038784667,87256837630058),(87321562309544,87365440842769)⟩⟩
private theorem minor310Cell24Weight55Corner1Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (196330849/2500000000 : ℝ)≤minorWeight p (7739/12500 : ℝ) (59/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight55Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (7739/12500:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((196330849/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight55Corner1.range
    (RatInterval.point (7739/12500:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight55Corner2 : MinorBoxPowers := ⟨⟨(11166325327706,11167867162522),(11166325327706,11167867162522)⟩,⟨(5299126995061,5303335131966),(5299126995061,5303335131966)⟩,⟨(16972073166928,16983313379996),(16972073166928,16983313379996)⟩,⟨(8214203589976,8219591691464),(8214203589976,8219591691464)⟩,⟨(76637276017070,76673465868902),(76702984727966,76739220855577)⟩⟩
private theorem minor310Cell24Weight55Corner2Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (196330849/2500000000 : ℝ)≤minorWeight p (12939/12500 : ℝ) (41/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight55Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (12939/12500:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((196330849/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight55Corner2.range
    (RatInterval.point (12939/12500:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight55Corner3 : MinorBoxPowers := ⟨⟨(11166325327706,11167867162522),(11166325327706,11167867162522)⟩,⟨(16972073166928,16983313379996),(16972073166928,16983313379996)⟩,⟨(16972073166928,16983313379996),(16972073166928,16983313379996)⟩,⟨(12702808698762,12712976628823),(12702808698762,12712976628823)⟩,⟨(127009779334822,127084638666453),(127123908391904,127198861476441)⟩⟩
private theorem minor310Cell24Weight55Corner3Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (196330849/2500000000 : ℝ)≤minorWeight p (12939/12500 : ℝ) (59/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight55Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (12939/12500:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((196330849/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight55Corner3.range
    (RatInterval.point (12939/12500:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell24Weight55 (p x y z : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(7739/12500:ℚ), (12939/12500:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (196330849/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(799/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell24Weight55Corner0Sound p hp) (minor310Cell24Weight55Corner1Sound p hp) (minor310Cell24Weight55Corner2Sound p hp) (minor310Cell24Weight55Corner3Sound p hp)


private def minor310Cell24Weight56Corner0 : MinorBoxPowers := ⟨⟨(5299126995061,5303335131966),(5299126995061,5303335131966)⟩,⟨(5299126995061,5303335131966),(5299126995061,5303335131966)⟩,⟨(11166325327706,11167867162522),(11166325327706,11167867162522)⟩,⟨(6210881535493,6220749809065),(6210881535493,6220749809065)⟩,⟨(37138255007700,37149553023828),(37166927104005,37178240494111)⟩⟩
private theorem minor310Cell24Weight56Corner0Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (116804221/1000000000 : ℝ)≤minorWeight p (41/50 : ℝ) (41/50 : ℝ) (12939/12500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight56Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (41/50:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (12939/12500:ℚ))
  have h0 : (((116804221/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight56Corner0.range
    (RatInterval.point (41/50:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (12939/12500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight56Corner1 : MinorBoxPowers := ⟨⟨(5299126995061,5303335131966),(5299126995061,5303335131966)⟩,⟨(16972073166928,16983313379996),(16972073166928,16983313379996)⟩,⟨(11166325327706,11167867162522),(11166325327706,11167867162522)⟩,⟨(9612470757537,9613737245548),(9612470757537,9613737245548)⟩,⟨(76637276017070,76673465868902),(76702984727966,76739220855577)⟩⟩
private theorem minor310Cell24Weight56Corner1Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (116804221/1000000000 : ℝ)≤minorWeight p (41/50 : ℝ) (59/50 : ℝ) (12939/12500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight56Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (41/50:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (12939/12500:ℚ))
  have h0 : (((116804221/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight56Corner1.range
    (RatInterval.point (41/50:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (12939/12500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight56Corner2 : MinorBoxPowers := ⟨⟨(16972073166928,16983313379996),(16972073166928,16983313379996)⟩,⟨(5299126995061,5303335131966),(5299126995061,5303335131966)⟩,⟨(11166325327706,11167867162522),(11166325327706,11167867162522)⟩,⟨(9612470757537,9613737245548),(9612470757537,9613737245548)⟩,⟨(76637276017070,76673465868902),(76702984727966,76739220855577)⟩⟩
private theorem minor310Cell24Weight56Corner2Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (116804221/1000000000 : ℝ)≤minorWeight p (59/50 : ℝ) (41/50 : ℝ) (12939/12500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight56Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (59/50:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (12939/12500:ℚ))
  have h0 : (((116804221/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight56Corner2.range
    (RatInterval.point (59/50:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (12939/12500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight56Corner3 : MinorBoxPowers := ⟨⟨(16972073166928,16983313379996),(16972073166928,16983313379996)⟩,⟨(16972073166928,16983313379996),(16972073166928,16983313379996)⟩,⟨(11166325327706,11167867162522),(11166325327706,11167867162522)⟩,⟨(14857363929303,14877049825614),(14857363929303,14877049825614)⟩,⟨(127009779334822,127084638666453),(127123908391904,127198861476441)⟩⟩
private theorem minor310Cell24Weight56Corner3Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (116804221/1000000000 : ℝ)≤minorWeight p (59/50 : ℝ) (59/50 : ℝ) (12939/12500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight56Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (59/50:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (12939/12500:ℚ))
  have h0 : (((116804221/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight56Corner3.range
    (RatInterval.point (59/50:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (12939/12500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell24Weight56 (p x y z : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(7739/12500:ℚ), (12939/12500:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (116804221/1000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(799/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(7739/12500:ℚ), (12939/12500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell24Weight56Corner0Sound p hp) (minor310Cell24Weight56Corner1Sound p hp) (minor310Cell24Weight56Corner2Sound p hp) (minor310Cell24Weight56Corner3Sound p hp)


private theorem minor310Cell24Weight57First (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (7011/12500:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(41/25 : ℝ)^p) (7011/12500 : ℝ) := by
  let v0 : ℝ := (41/25 : ℝ)
  have h0 : (⟨(41/25:ℚ), (41/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/25:ℚ)
  let v2 : ℝ := (7011/12500 : ℝ)
  have h2 : (⟨(7011/12500:ℚ), (7011/12500:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (7011/12500:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(299/250:ℚ), (6/5:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1049/250:ℚ), (21/5:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (787695524019/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (7011/12500:ℚ) (1571751390127,1575391048038)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(48600522501203/10000000000000:ℚ), (24348393848593/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (48600522501203,48696787697186)) (right:=powerIntervalFromScaled (41/25:ℚ) (48600522501203,48696787697186)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(48600522501203/10000000000000:ℚ), (6284022343153/1250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(29063112455719/5000000000000:ℚ), (60326614494269/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(1571751390127/10000000000000:ℚ), (787695524019/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7011/12500:ℚ) (1571751390127,1575391048038)) (right:=powerIntervalFromScaled (7011/12500:ℚ) (1571751390127,1575391048038)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1648767208243/2500000000000:ℚ), (41354015011/62500000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(25754791254839/5000000000000:ℚ), (53731545661297/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (25754791254839/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell24Weight57Second (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((7011/12500 : ℝ)^p+(41/25 : ℝ)^p) (7011/12500 : ℝ) := by
  let v0 : ℝ := (7011/12500 : ℝ)
  have h0 : (⟨(7011/12500:ℚ), (7011/12500:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (7011/12500:ℚ)
  let v2 : ℝ := (41/25 : ℝ)
  have h2 : (⟨(41/25:ℚ), (41/25:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/25:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(299/250:ℚ), (6/5:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1049/250:ℚ), (21/5:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(1571751390127/10000000000000:ℚ), (787695524019/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7011/12500:ℚ) (1571751390127,1575391048038)) (right:=powerIntervalFromScaled (7011/12500:ℚ) (1571751390127,1575391048038)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(48600522501203/10000000000000:ℚ), (24348393848593/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (48600522501203,48696787697186)) (right:=powerIntervalFromScaled (41/25:ℚ) (48600522501203,48696787697186)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(5017227389133/1000000000000:ℚ), (6284022343153/1250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(6000603957403/1000000000000:ℚ), (60326614494269/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(1648767208243/2500000000000:ℚ), (41354015011/62500000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(5338939717227/1000000000000:ℚ), (53731545661297/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (5338939717227/1000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell24Weight57Data : MinorBoxPowers := ⟨⟨(1571751390127,1575391048038),(1571751390127,1575391048038)⟩,⟨(1571751390127,1575391048038),(1571751390127,1575391048038)⟩,⟨(48600522501203,48696787697186),(48600522501203,48696787697186)⟩,⟨(2496248919237,2507823283579),(2496248919237,2507823283579)⟩,⟨(160088414868960,160191366117757),(160629254237821,160732678967390)⟩⟩

private theorem minor310Cell24Weight57 (p x y z : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (7011/12500:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (7011/12500:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(41/25 : ℝ)^p) : minorWeight p x y z≤(156652391/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(799/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (7011/12500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (7011/12500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(41/25 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell24Weight57First p hp y hy)
  have boundY : minorWeight p (7011/12500 : ℝ) y (41/25 : ℝ)≤minorWeight p (7011/12500 : ℝ) (7011/12500 : ℝ) (41/25 : ℝ) := by
    rw [minorWeight_swap p (7011/12500 : ℝ) y,minorWeight_swap p (7011/12500 : ℝ) (7011/12500 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(7011/12500 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell24Weight57Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell24Weight57Data) (by decide +kernel) hp
    (RatInterval.point_contains (7011/12500:ℚ)) (RatInterval.point_contains (7011/12500:ℚ)) (RatInterval.point_contains (41/25:ℚ))
  have exactUpper : ((minor310Cell24Weight57Data.range (RatInterval.point (7011/12500:ℚ)) (RatInterval.point (7011/12500:ℚ)) (RatInterval.point (41/25:ℚ))).hi:ℝ)≤
      (((156652391/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell24Weight58First (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (7011/12500 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (7011/12500 : ℝ)
  have h2 : (⟨(7011/12500:ℚ), (7011/12500:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (7011/12500:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(299/250:ℚ), (6/5:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1049/250:ℚ), (21/5:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(48600522501203/10000000000000:ℚ), (19508704141999/1250000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (48600522501203,48696787697186)) (right:=powerIntervalFromScaled (59/25:ℚ) (155534508628320,156069633135992)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(48600522501203/10000000000000:ℚ), (78034816567997/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(29063112455719/5000000000000:ℚ), (187283559763193/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(1571751390127/10000000000000:ℚ), (787695524019/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7011/12500:ℚ) (1571751390127,1575391048038)) (right:=powerIntervalFromScaled (7011/12500:ℚ) (1571751390127,1575391048038)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1648767208243/2500000000000:ℚ), (41354015011/62500000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(25754791254839/5000000000000:ℚ), (180688490930221/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (25754791254839/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell24Weight58Second (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((7011/12500 : ℝ)^p+(0 : ℝ)^p) (41/25 : ℝ)≤0 := by
  let v0 : ℝ := (7011/12500 : ℝ)
  have h0 : (⟨(7011/12500:ℚ), (7011/12500:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (7011/12500:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (41/25 : ℝ)
  have h4 : (⟨(41/25:ℚ), (41/25:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/25:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(299/250:ℚ), (6/5:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1049/250:ℚ), (21/5:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(1571751390127/10000000000000:ℚ), (787695524019/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7011/12500:ℚ) (1571751390127,1575391048038)) (right:=powerIntervalFromScaled (7011/12500:ℚ) (1571751390127,1575391048038)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(1571751390127/10000000000000:ℚ), (39384776201/250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(1879814662591/10000000000000:ℚ), (118154328603/625000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(48600522501203/10000000000000:ℚ), (24348393848593/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (48600522501203,48696787697186)) (right:=powerIntervalFromScaled (41/25:ℚ) (48600522501203,48696787697186)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(203927792415047/10000000000000:ℚ), (102263254164091/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-202646693665591/10000000000000:ℚ), (-202037323157399/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-202037323157399/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell24Weight58Data : MinorBoxPowers := ⟨⟨(1571751390127,1575391048038),(1571751390127,1575391048038)⟩,⟨(48600522501203,48696787697186),(48600522501203,48696787697186)⟩,⟨(0,2),(0,2)⟩,⟨(9045999566167,9049023318954),(9045999566167,9049023318954)⟩,⟨(151970284009878,152066179963024),(152481167101568,152577504140227)⟩⟩

private theorem minor310Cell24Weight58 (p x y z : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (7011/12500:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (7011/12500:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(148861723/2500000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(799/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (7011/12500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell24Weight58First p hp y hy)
  have boundY : minorWeight p (7011/12500 : ℝ) y (0 : ℝ)≤minorWeight p (7011/12500 : ℝ) (41/25 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (7011/12500 : ℝ) y,minorWeight_swap p (7011/12500 : ℝ) (41/25 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(41/25 : ℝ)) (by norm_num : 0≤(7011/12500 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell24Weight58Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell24Weight58Data) (by decide +kernel) hp
    (RatInterval.point_contains (7011/12500:ℚ)) (RatInterval.point_contains (41/25:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell24Weight58Data.range (RatInterval.point (7011/12500:ℚ)) (RatInterval.point (41/25:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((148861723/2500000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell24Weight59Corner0 : MinorBoxPowers := ⟨⟨(2001435138040,2005463874803),(2001435138040,2005463874803)⟩,⟨(2001435138040,2005463874803),(2001435138040,2005463874803)⟩,⟨(58816232167776,58946805587797),(58816232167776,58946805587797)⟩,⟨(2992306942057,3004365639203),(2992306942057,3004365639203)⟩,⟨(222058624039358,222218283797165),(222886009946774,223046456897406)⟩⟩
private theorem minor310Cell24Weight59Corner0Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (134156219/10000000000 : ℝ)≤minorWeight p (7561/12500 : ℝ) (7561/12500 : ℝ) (21761/12500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight59Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (7561/12500:ℚ))
    (RatInterval.point_contains (7561/12500:ℚ)) (RatInterval.point_contains (21761/12500:ℚ))
  have h0 : (((134156219/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight59Corner0.range
    (RatInterval.point (7561/12500:ℚ)) (RatInterval.point (7561/12500:ℚ))
    (RatInterval.point (21761/12500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight59Corner1 : MinorBoxPowers := ⟨⟨(2001435138040,2005463874803),(2001435138040,2005463874803)⟩,⟨(58816232167776,58946805587797),(58816232167776,58946805587797)⟩,⟨(58816232167776,58946805587797),(58816232167776,58946805587797)⟩,⟨(10637410545850,10639609123470),(10637410545850,10639609123470)⟩,⟨(658350997590123,658990360251573),(660814825616315,661457153843600)⟩⟩
private theorem minor310Cell24Weight59Corner1Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (134156219/10000000000 : ℝ)≤minorWeight p (7561/12500 : ℝ) (21761/12500 : ℝ) (21761/12500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight59Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (7561/12500:ℚ))
    (RatInterval.point_contains (21761/12500:ℚ)) (RatInterval.point_contains (21761/12500:ℚ))
  have h0 : (((134156219/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight59Corner1.range
    (RatInterval.point (7561/12500:ℚ)) (RatInterval.point (21761/12500:ℚ))
    (RatInterval.point (21761/12500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight59Corner2 : MinorBoxPowers := ⟨⟨(58816232167776,58946805587797),(58816232167776,58946805587797)⟩,⟨(2001435138040,2005463874803),(2001435138040,2005463874803)⟩,⟨(58816232167776,58946805587797),(58816232167776,58946805587797)⟩,⟨(10637410545850,10639609123470),(10637410545850,10639609123470)⟩,⟨(658350997590123,658990360251573),(660814825616315,661457153843600)⟩⟩
private theorem minor310Cell24Weight59Corner2Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (134156219/10000000000 : ℝ)≤minorWeight p (21761/12500 : ℝ) (7561/12500 : ℝ) (21761/12500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight59Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (21761/12500:ℚ))
    (RatInterval.point_contains (7561/12500:ℚ)) (RatInterval.point_contains (21761/12500:ℚ))
  have h0 : (((134156219/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight59Corner2.range
    (RatInterval.point (21761/12500:ℚ)) (RatInterval.point (7561/12500:ℚ))
    (RatInterval.point (21761/12500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell24Weight59Corner3 : MinorBoxPowers := ⟨⟨(58816232167776,58946805587797),(58816232167776,58946805587797)⟩,⟨(58816232167776,58946805587797),(58816232167776,58946805587797)⟩,⟨(58816232167776,58946805587797),(58816232167776,58946805587797)⟩,⟨(37663359494108,37830772207585),(37663359494108,37830772207585)⟩,⟨(1268180502841693,1269605051744259),(1272933995174703,1274364988963083)⟩⟩
private theorem minor310Cell24Weight59Corner3Sound (p : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    (134156219/10000000000 : ℝ)≤minorWeight p (21761/12500 : ℝ) (21761/12500 : ℝ) (21761/12500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell24Weight59Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (21761/12500:ℚ))
    (RatInterval.point_contains (21761/12500:ℚ)) (RatInterval.point_contains (21761/12500:ℚ))
  have h0 : (((134156219/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell24Weight59Corner3.range
    (RatInterval.point (21761/12500:ℚ)) (RatInterval.point (21761/12500:ℚ))
    (RatInterval.point (21761/12500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell24Weight59 (p x y z : ℝ) (hp : (⟨(799/250:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(7561/12500:ℚ), (21761/12500:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(7561/12500:ℚ), (21761/12500:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(7561/12500:ℚ), (21761/12500:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (134156219/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(799/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(7561/12500:ℚ), (21761/12500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell24Weight59Corner0Sound p hp) (minor310Cell24Weight59Corner1Sound p hp) (minor310Cell24Weight59Corner2Sound p hp) (minor310Cell24Weight59Corner3Sound p hp)


end HlawkaSchatten.MiddlePrimal

end

theorem solution : (∀ (p x y z : ℝ) (hp : (((799/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((16/5 : ℚ) : ℝ)))
    (hx : (((7523/9375 : ℚ) : ℝ) ≤ x ∧ x ≤ ((15971/18750 : ℚ) : ℝ))) (hy : (((197/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((203/200 : ℚ) : ℝ))) (hz : (((197/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((203/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (391608207/2500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((799/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((16/5 : ℚ) : ℝ)))
    (hx : (((197/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((203/200 : ℚ) : ℝ))) (hy : (((197/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((203/200 : ℚ) : ℝ))) (hz : (((7523/9375 : ℚ) : ℝ) ≤ z ∧ z ≤ ((15971/18750 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1943118001/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((799/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((16/5 : ℚ) : ℝ)))
    (hx : (((9991/75000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((15941/75000 : ℚ) : ℝ))) (hy : (((9991/75000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((15941/75000 : ℚ) : ℝ))) (hz : (((197/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((203/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(197/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(158587/250000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((799/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((16/5 : ℚ) : ℝ)))
    (hx : (((9991/75000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((15941/75000 : ℚ) : ℝ))) (hy : (((197/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((203/100 : ℚ) : ℝ))) (hz : (((9991/75000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((15941/75000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(9991/75000 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(91060863/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((799/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((16/5 : ℚ) : ℝ)))
    (hx : (((41933/37500 : ℚ) : ℝ) ≤ x ∧ x ≤ ((46033/37500 : ℚ) : ℝ))) (hy : (((41933/37500 : ℚ) : ℝ) ≤ y ∧ y ≤ ((46033/37500 : ℚ) : ℝ))) (hz : (((41933/37500 : ℚ) : ℝ) ≤ z ∧ z ≤ ((46033/37500 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (845340243/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((799/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((16/5 : ℚ) : ℝ)))
    (hx : (((29467/37500 : ℚ) : ℝ) ≤ x ∧ x ≤ ((32567/37500 : ℚ) : ℝ))) (hy : (((97/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((103/100 : ℚ) : ℝ))) (hz : (((97/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((103/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (371867751/2500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((799/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((16/5 : ℚ) : ℝ)))
    (hx : (((97/100 : ℚ) : ℝ) ≤ x ∧ x ≤ ((103/100 : ℚ) : ℝ))) (hy : (((97/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((103/100 : ℚ) : ℝ))) (hz : (((29467/37500 : ℚ) : ℝ) ≤ z ∧ z ≤ ((32567/37500 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (924381081/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((799/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((16/5 : ℚ) : ℝ)))
    (hx : (((952/9375 : ℚ) : ℝ) ≤ x ∧ x ≤ ((4579/18750 : ℚ) : ℝ))) (hy : (((952/9375 : ℚ) : ℝ) ≤ y ∧ y ≤ ((4579/18750 : ℚ) : ℝ))) (hz : (((97/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((103/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(97/50 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(4794613/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((799/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((16/5 : ℚ) : ℝ)))
    (hx : (((952/9375 : ℚ) : ℝ) ≤ x ∧ x ≤ ((4579/18750 : ℚ) : ℝ))) (hy : (((97/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((103/50 : ℚ) : ℝ))) (hz : (((952/9375 : ℚ) : ℝ) ≤ z ∧ z ≤ ((4579/18750 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(952/9375 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(57292821/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((799/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((16/5 : ℚ) : ℝ)))
    (hx : (((40183/37500 : ℚ) : ℝ) ≤ x ∧ x ≤ ((47783/37500 : ℚ) : ℝ))) (hy : (((40183/37500 : ℚ) : ℝ) ≤ y ∧ y ≤ ((47783/37500 : ℚ) : ℝ))) (hz : (((40183/37500 : ℚ) : ℝ) ≤ z ∧ z ≤ ((47783/37500 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (151119151/2000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((799/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((16/5 : ℚ) : ℝ)))
    (hx : (((4807/6250 : ℚ) : ℝ) ≤ x ∧ x ≤ ((2766/3125 : ℚ) : ℝ))) (hy : (((191/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((209/200 : ℚ) : ℝ))) (hz : (((191/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((209/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1408823327/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((799/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((16/5 : ℚ) : ℝ)))
    (hx : (((191/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((209/200 : ℚ) : ℝ))) (hy : (((191/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((209/200 : ℚ) : ℝ))) (hz : (((4807/6250 : ℚ) : ℝ) ≤ z ∧ z ≤ ((2766/3125 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (880165563/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((799/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((16/5 : ℚ) : ℝ)))
    (hx : (((1747/25000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((6897/25000 : ℚ) : ℝ))) (hy : (((1747/25000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((6897/25000 : ℚ) : ℝ))) (hz : (((191/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((209/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(191/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(13927411/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((799/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((16/5 : ℚ) : ℝ)))
    (hx : (((1747/25000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((6897/25000 : ℚ) : ℝ))) (hy : (((191/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((209/100 : ℚ) : ℝ))) (hz : (((1747/25000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((6897/25000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(1747/25000 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(1104473/78125000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((799/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((16/5 : ℚ) : ℝ)))
    (hx : (((12811/12500 : ℚ) : ℝ) ≤ x ∧ x ≤ ((16511/12500 : ℚ) : ℝ))) (hy : (((12811/12500 : ℚ) : ℝ) ≤ y ∧ y ≤ ((16511/12500 : ℚ) : ℝ))) (hz : (((12811/12500 : ℚ) : ℝ) ≤ z ∧ z ≤ ((16511/12500 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (135622229/2000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((799/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((16/5 : ℚ) : ℝ)))
    (hx : (((28217/37500 : ℚ) : ℝ) ≤ x ∧ x ≤ ((33817/37500 : ℚ) : ℝ))) (hy : (((47/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((53/50 : ℚ) : ℝ))) (hz : (((47/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((53/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (665532129/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((799/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((16/5 : ℚ) : ℝ)))
    (hx : (((47/50 : ℚ) : ℝ) ≤ x ∧ x ≤ ((53/50 : ℚ) : ℝ))) (hy : (((47/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((53/50 : ℚ) : ℝ))) (hz : (((28217/37500 : ℚ) : ℝ) ≤ z ∧ z ≤ ((33817/37500 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (335474621/2000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((799/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((16/5 : ℚ) : ℝ)))
    (hx : (((1433/37500 : ℚ) : ℝ) ≤ x ∧ x ≤ ((11533/37500 : ℚ) : ℝ))) (hy : (((1433/37500 : ℚ) : ℝ) ≤ y ∧ y ≤ ((11533/37500 : ℚ) : ℝ))) (hz : (((47/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((53/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(47/25 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(9802343/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((799/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((16/5 : ℚ) : ℝ)))
    (hx : (((1433/37500 : ℚ) : ℝ) ≤ x ∧ x ≤ ((11533/37500 : ℚ) : ℝ))) (hy : (((47/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((53/25 : ℚ) : ℝ))) (hz : (((1433/37500 : ℚ) : ℝ) ≤ z ∧ z ≤ ((11533/37500 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(1433/37500 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(171765899/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((799/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((16/5 : ℚ) : ℝ)))
    (hx : (((36683/37500 : ℚ) : ℝ) ≤ x ∧ x ≤ ((51283/37500 : ℚ) : ℝ))) (hy : (((36683/37500 : ℚ) : ℝ) ≤ y ∧ y ≤ ((51283/37500 : ℚ) : ℝ))) (hz : (((36683/37500 : ℚ) : ℝ) ≤ z ∧ z ≤ ((51283/37500 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (305431541/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((799/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((16/5 : ℚ) : ℝ)))
    (hx : (((6898/9375 : ℚ) : ℝ) ≤ x ∧ x ≤ ((17221/18750 : ℚ) : ℝ))) (hy : (((37/40 : ℚ) : ℝ) ≤ y ∧ y ≤ ((43/40 : ℚ) : ℝ))) (hz : (((37/40 : ℚ) : ℝ) ≤ z ∧ z ≤ ((43/40 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (627344881/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((799/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((16/5 : ℚ) : ℝ)))
    (hx : (((37/40 : ℚ) : ℝ) ≤ x ∧ x ≤ ((43/40 : ℚ) : ℝ))) (hy : (((37/40 : ℚ) : ℝ) ≤ y ∧ y ≤ ((43/40 : ℚ) : ℝ))) (hz : (((6898/9375 : ℚ) : ℝ) ≤ z ∧ z ≤ ((17221/18750 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (799738263/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((799/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((16/5 : ℚ) : ℝ)))
    (hx : (((491/75000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((25441/75000 : ℚ) : ℝ))) (hy : (((491/75000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((25441/75000 : ℚ) : ℝ))) (hz : (((37/20 : ℚ) : ℝ) ≤ z ∧ z ≤ ((43/20 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(37/20 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(26907853/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((799/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((16/5 : ℚ) : ℝ)))
    (hx : (((491/75000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((25441/75000 : ℚ) : ℝ))) (hy : (((37/20 : ℚ) : ℝ) ≤ y ∧ y ≤ ((43/20 : ℚ) : ℝ))) (hz : (((491/75000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((25441/75000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(491/75000 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(206145983/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((799/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((16/5 : ℚ) : ℝ)))
    (hx : (((34933/37500 : ℚ) : ℝ) ≤ x ∧ x ≤ ((53033/37500 : ℚ) : ℝ))) (hy : (((34933/37500 : ℚ) : ℝ) ≤ y ∧ y ≤ ((53033/37500 : ℚ) : ℝ))) (hz : (((34933/37500 : ℚ) : ℝ) ≤ z ∧ z ≤ ((53033/37500 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (539360073/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((799/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((16/5 : ℚ) : ℝ)))
    (hx : (((8989/12500 : ℚ) : ℝ) ≤ x ∧ x ≤ ((11689/12500 : ℚ) : ℝ))) (hy : (((91/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((109/100 : ℚ) : ℝ))) (hz : (((91/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((109/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (590059267/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((799/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((16/5 : ℚ) : ℝ)))
    (hx : (((91/100 : ℚ) : ℝ) ≤ x ∧ x ≤ ((109/100 : ℚ) : ℝ))) (hy : (((91/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((109/100 : ℚ) : ℝ))) (hz : (((8989/12500 : ℚ) : ℝ) ≤ z ∧ z ≤ ((11689/12500 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1526265971/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((799/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((16/5 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((1159/3125 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((1159/3125 : ℚ) : ℝ))) (hz : (((91/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((109/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(91/50 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(361671/100000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((799/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((16/5 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((1159/3125 : ℚ) : ℝ))) (hy : (((91/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((109/50 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((1159/3125 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(244926613/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((799/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((16/5 : ℚ) : ℝ)))
    (hx : (((11061/12500 : ℚ) : ℝ) ≤ x ∧ x ≤ ((18261/12500 : ℚ) : ℝ))) (hy : (((11061/12500 : ℚ) : ℝ) ≤ y ∧ y ≤ ((18261/12500 : ℚ) : ℝ))) (hz : (((11061/12500 : ℚ) : ℝ) ≤ z ∧ z ≤ ((18261/12500 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (231840719/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((799/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((16/5 : ℚ) : ℝ)))
    (hx : (((13171/18750 : ℚ) : ℝ) ≤ x ∧ x ≤ ((8923/9375 : ℚ) : ℝ))) (hy : (((179/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((221/200 : ℚ) : ℝ))) (hz : (((179/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((221/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1107695179/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((799/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((16/5 : ℚ) : ℝ)))
    (hx : (((179/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((221/200 : ℚ) : ℝ))) (hy : (((179/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((221/200 : ℚ) : ℝ))) (hz : (((13171/18750 : ℚ) : ℝ) ≤ z ∧ z ≤ ((8923/9375 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (364349639/2500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((799/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((16/5 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((30191/75000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((30191/75000 : ℚ) : ℝ))) (hz : (((179/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((221/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(179/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(11939481/2500000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((799/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((16/5 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((30191/75000 : ℚ) : ℝ))) (hy : (((179/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((221/100 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((30191/75000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(57709511/2000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((799/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((16/5 : ℚ) : ℝ)))
    (hx : (((31433/37500 : ℚ) : ℝ) ≤ x ∧ x ≤ ((56533/37500 : ℚ) : ℝ))) (hy : (((31433/37500 : ℚ) : ℝ) ≤ y ∧ y ≤ ((56533/37500 : ℚ) : ℝ))) (hz : (((31433/37500 : ℚ) : ℝ) ≤ z ∧ z ≤ ((56533/37500 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (395260991/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((799/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((16/5 : ℚ) : ℝ)))
    (hx : (((25717/37500 : ℚ) : ℝ) ≤ x ∧ x ≤ ((36317/37500 : ℚ) : ℝ))) (hy : (((22/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((28/25 : ℚ) : ℝ))) (hz : (((22/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((28/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (518847411/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((799/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((16/5 : ℚ) : ℝ)))
    (hx : (((22/25 : ℚ) : ℝ) ≤ x ∧ x ≤ ((28/25 : ℚ) : ℝ))) (hy : (((22/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((28/25 : ℚ) : ℝ))) (hz : (((25717/37500 : ℚ) : ℝ) ≤ z ∧ z ≤ ((36317/37500 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (278512147/2000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((799/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((16/5 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((16283/37500 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((16283/37500 : ℚ) : ℝ))) (hz : (((44/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((56/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(44/25 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(62100907/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((799/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((16/5 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((16283/37500 : ℚ) : ℝ))) (hy : (((44/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((56/25 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((16283/37500 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(42183599/1250000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((799/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((16/5 : ℚ) : ℝ)))
    (hx : (((29683/37500 : ℚ) : ℝ) ≤ x ∧ x ≤ ((58283/37500 : ℚ) : ℝ))) (hy : (((29683/37500 : ℚ) : ℝ) ≤ y ∧ y ≤ ((58283/37500 : ℚ) : ℝ))) (hz : (((29683/37500 : ℚ) : ℝ) ≤ z ∧ z ≤ ((58283/37500 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (334443031/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((799/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((16/5 : ℚ) : ℝ)))
    (hx : (((2091/3125 : ℚ) : ℝ) ≤ x ∧ x ≤ ((6157/6250 : ℚ) : ℝ))) (hy : (((173/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((227/200 : ℚ) : ℝ))) (hz : (((173/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((227/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (970328733/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((799/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((16/5 : ℚ) : ℝ)))
    (hx : (((173/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((227/200 : ℚ) : ℝ))) (hy : (((173/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((227/200 : ℚ) : ℝ))) (hz : (((2091/3125 : ℚ) : ℝ) ≤ z ∧ z ≤ ((6157/6250 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (266293087/2000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((799/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((16/5 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((11647/25000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((11647/25000 : ℚ) : ℝ))) (hz : (((173/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((227/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(173/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(3186331/400000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((799/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((16/5 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((11647/25000 : ℚ) : ℝ))) (hy : (((173/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((227/100 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((11647/25000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(392162167/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((799/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((16/5 : ℚ) : ℝ)))
    (hx : (((9311/12500 : ℚ) : ℝ) ≤ x ∧ x ≤ ((20011/12500 : ℚ) : ℝ))) (hy : (((9311/12500 : ℚ) : ℝ) ≤ y ∧ y ≤ ((20011/12500 : ℚ) : ℝ))) (hz : (((9311/12500 : ℚ) : ℝ) ≤ z ∧ z ≤ ((20011/12500 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (2196073/78125000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((799/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((16/5 : ℚ) : ℝ)))
    (hx : (((24467/37500 : ℚ) : ℝ) ≤ x ∧ x ≤ ((37567/37500 : ℚ) : ℝ))) (hy : (((17/20 : ℚ) : ℝ) ≤ y ∧ y ≤ ((23/20 : ℚ) : ℝ))) (hz : (((17/20 : ℚ) : ℝ) ≤ z ∧ z ≤ ((23/20 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (452875277/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((799/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((16/5 : ℚ) : ℝ)))
    (hx : (((17/20 : ℚ) : ℝ) ≤ x ∧ x ≤ ((23/20 : ℚ) : ℝ))) (hy : (((17/20 : ℚ) : ℝ) ≤ y ∧ y ≤ ((23/20 : ℚ) : ℝ))) (hz : (((24467/37500 : ℚ) : ℝ) ≤ z ∧ z ≤ ((37567/37500 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (159230723/1250000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((799/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((16/5 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((9329/18750 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((9329/18750 : ℚ) : ℝ))) (hz : (((17/10 : ℚ) : ℝ) ≤ z ∧ z ≤ ((23/10 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(17/10 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(100925923/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((799/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((16/5 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((9329/18750 : ℚ) : ℝ))) (hy : (((17/10 : ℚ) : ℝ) ≤ y ∧ y ≤ ((23/10 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((9329/18750 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(1812391/40000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((799/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((16/5 : ℚ) : ℝ)))
    (hx : (((26183/37500 : ℚ) : ℝ) ≤ x ∧ x ≤ ((61783/37500 : ℚ) : ℝ))) (hy : (((26183/37500 : ℚ) : ℝ) ≤ y ∧ y ≤ ((61783/37500 : ℚ) : ℝ))) (hz : (((26183/37500 : ℚ) : ℝ) ≤ z ∧ z ≤ ((61783/37500 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (116169487/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((799/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((16/5 : ℚ) : ℝ)))
    (hx : (((11921/18750 : ℚ) : ℝ) ≤ x ∧ x ≤ ((9548/9375 : ℚ) : ℝ))) (hy : (((167/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((233/200 : ℚ) : ℝ))) (hz : (((167/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((233/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (844062803/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((799/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((16/5 : ℚ) : ℝ)))
    (hx : (((167/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((233/200 : ℚ) : ℝ))) (hy : (((167/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((233/200 : ℚ) : ℝ))) (hz : (((11921/18750 : ℚ) : ℝ) ≤ z ∧ z ≤ ((9548/9375 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (304858643/2500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((799/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((16/5 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((39691/75000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((39691/75000 : ℚ) : ℝ))) (hz : (((167/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((233/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(167/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(15802427/1250000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((799/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((16/5 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((39691/75000 : ℚ) : ℝ))) (hy : (((167/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((233/100 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((39691/75000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(520724903/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((799/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((16/5 : ℚ) : ℝ)))
    (hx : (((24433/37500 : ℚ) : ℝ) ≤ x ∧ x ≤ ((63533/37500 : ℚ) : ℝ))) (hy : (((24433/37500 : ℚ) : ℝ) ≤ y ∧ y ≤ ((63533/37500 : ℚ) : ℝ))) (hz : (((24433/37500 : ℚ) : ℝ) ≤ z ∧ z ≤ ((63533/37500 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (22285713/1250000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((799/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((16/5 : ℚ) : ℝ)))
    (hx : (((7739/12500 : ℚ) : ℝ) ≤ x ∧ x ≤ ((12939/12500 : ℚ) : ℝ))) (hy : (((41/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((59/50 : ℚ) : ℝ))) (hz : (((41/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((59/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (196330849/2500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((799/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((16/5 : ℚ) : ℝ)))
    (hx : (((41/50 : ℚ) : ℝ) ≤ x ∧ x ≤ ((59/50 : ℚ) : ℝ))) (hy : (((41/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((59/50 : ℚ) : ℝ))) (hz : (((7739/12500 : ℚ) : ℝ) ≤ z ∧ z ≤ ((12939/12500 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (116804221/1000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((799/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((16/5 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((7011/12500 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((7011/12500 : ℚ) : ℝ))) (hz : (((41/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((59/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(41/25 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(156652391/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((799/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((16/5 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((7011/12500 : ℚ) : ℝ))) (hy : (((41/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((59/25 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((7011/12500 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(148861723/2500000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((799/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((16/5 : ℚ) : ℝ)))
    (hx : (((7561/12500 : ℚ) : ℝ) ≤ x ∧ x ≤ ((21761/12500 : ℚ) : ℝ))) (hy : (((7561/12500 : ℚ) : ℝ) ≤ y ∧ y ≤ ((21761/12500 : ℚ) : ℝ))) (hz : (((7561/12500 : ℚ) : ℝ) ≤ z ∧ z ≤ ((21761/12500 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (134156219/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) := by
  exact ⟨HlawkaSchatten.MiddlePrimal.minor310Cell24Weight0,
    HlawkaSchatten.MiddlePrimal.minor310Cell24Weight1,
    HlawkaSchatten.MiddlePrimal.minor310Cell24Weight2,
    HlawkaSchatten.MiddlePrimal.minor310Cell24Weight3,
    HlawkaSchatten.MiddlePrimal.minor310Cell24Weight4,
    HlawkaSchatten.MiddlePrimal.minor310Cell24Weight5,
    HlawkaSchatten.MiddlePrimal.minor310Cell24Weight6,
    HlawkaSchatten.MiddlePrimal.minor310Cell24Weight7,
    HlawkaSchatten.MiddlePrimal.minor310Cell24Weight8,
    HlawkaSchatten.MiddlePrimal.minor310Cell24Weight9,
    HlawkaSchatten.MiddlePrimal.minor310Cell24Weight10,
    HlawkaSchatten.MiddlePrimal.minor310Cell24Weight11,
    HlawkaSchatten.MiddlePrimal.minor310Cell24Weight12,
    HlawkaSchatten.MiddlePrimal.minor310Cell24Weight13,
    HlawkaSchatten.MiddlePrimal.minor310Cell24Weight14,
    HlawkaSchatten.MiddlePrimal.minor310Cell24Weight15,
    HlawkaSchatten.MiddlePrimal.minor310Cell24Weight16,
    HlawkaSchatten.MiddlePrimal.minor310Cell24Weight17,
    HlawkaSchatten.MiddlePrimal.minor310Cell24Weight18,
    HlawkaSchatten.MiddlePrimal.minor310Cell24Weight19,
    HlawkaSchatten.MiddlePrimal.minor310Cell24Weight20,
    HlawkaSchatten.MiddlePrimal.minor310Cell24Weight21,
    HlawkaSchatten.MiddlePrimal.minor310Cell24Weight22,
    HlawkaSchatten.MiddlePrimal.minor310Cell24Weight23,
    HlawkaSchatten.MiddlePrimal.minor310Cell24Weight24,
    HlawkaSchatten.MiddlePrimal.minor310Cell24Weight25,
    HlawkaSchatten.MiddlePrimal.minor310Cell24Weight26,
    HlawkaSchatten.MiddlePrimal.minor310Cell24Weight27,
    HlawkaSchatten.MiddlePrimal.minor310Cell24Weight28,
    HlawkaSchatten.MiddlePrimal.minor310Cell24Weight29,
    HlawkaSchatten.MiddlePrimal.minor310Cell24Weight30,
    HlawkaSchatten.MiddlePrimal.minor310Cell24Weight31,
    HlawkaSchatten.MiddlePrimal.minor310Cell24Weight32,
    HlawkaSchatten.MiddlePrimal.minor310Cell24Weight33,
    HlawkaSchatten.MiddlePrimal.minor310Cell24Weight34,
    HlawkaSchatten.MiddlePrimal.minor310Cell24Weight35,
    HlawkaSchatten.MiddlePrimal.minor310Cell24Weight36,
    HlawkaSchatten.MiddlePrimal.minor310Cell24Weight37,
    HlawkaSchatten.MiddlePrimal.minor310Cell24Weight38,
    HlawkaSchatten.MiddlePrimal.minor310Cell24Weight39,
    HlawkaSchatten.MiddlePrimal.minor310Cell24Weight40,
    HlawkaSchatten.MiddlePrimal.minor310Cell24Weight41,
    HlawkaSchatten.MiddlePrimal.minor310Cell24Weight42,
    HlawkaSchatten.MiddlePrimal.minor310Cell24Weight43,
    HlawkaSchatten.MiddlePrimal.minor310Cell24Weight44,
    HlawkaSchatten.MiddlePrimal.minor310Cell24Weight45,
    HlawkaSchatten.MiddlePrimal.minor310Cell24Weight46,
    HlawkaSchatten.MiddlePrimal.minor310Cell24Weight47,
    HlawkaSchatten.MiddlePrimal.minor310Cell24Weight48,
    HlawkaSchatten.MiddlePrimal.minor310Cell24Weight49,
    HlawkaSchatten.MiddlePrimal.minor310Cell24Weight50,
    HlawkaSchatten.MiddlePrimal.minor310Cell24Weight51,
    HlawkaSchatten.MiddlePrimal.minor310Cell24Weight52,
    HlawkaSchatten.MiddlePrimal.minor310Cell24Weight53,
    HlawkaSchatten.MiddlePrimal.minor310Cell24Weight54,
    HlawkaSchatten.MiddlePrimal.minor310Cell24Weight55,
    HlawkaSchatten.MiddlePrimal.minor310Cell24Weight56,
    HlawkaSchatten.MiddlePrimal.minor310Cell24Weight57,
    HlawkaSchatten.MiddlePrimal.minor310Cell24Weight58,
    HlawkaSchatten.MiddlePrimal.minor310Cell24Weight59⟩

#print axioms solution
