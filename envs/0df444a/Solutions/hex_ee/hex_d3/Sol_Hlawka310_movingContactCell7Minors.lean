-- Prove2me | solution 1 for Hlawka310.movingContactCell7Minors
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T15:54:27.263525+00:00
-- url     : https://prove2.me/submissions/4501a5a5-9736-4a4f-bda8-7a5bae1e1997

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

private def minor310Cell7Weight0Corner0 : MinorBoxPowers := ⟨⟨(5301949336849,5306247556762),(5301949336849,5306247556762)⟩,⟨(9537669604603,9538246217571),(9537669604603,9538246217571)⟩,⟨(10476730686975,10477354641491),(10476730686975,10477354641491)⟩,⟨(7815782283143,7822591330992),(7815782283143,7822591330992)⟩,⟨(47625289479335,47643354739816),(47642672456881,47660748537295)⟩⟩
private theorem minor310Cell7Weight0Corner0Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (1594790087/10000000000 : ℝ)≤minorWeight p (30623/37500 : ℝ) (197/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight0Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (30623/37500:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((1594790087/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight0Corner0.range
    (RatInterval.point (30623/37500:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight0Corner1 : MinorBoxPowers := ⟨⟨(5301949336849,5306247556762),(5301949336849,5306247556762)⟩,⟨(10476730686975,10477354641491),(10476730686975,10477354641491)⟩,⟨(10476730686975,10477354641491),(10476730686975,10477354641491)⟩,⟨(8085785199875,8091858318026),(8085785199875,8091858318026)⟩,⟨(50630972810961,50650931398646),(50648945258884,50668915300824)⟩⟩
private theorem minor310Cell7Weight0Corner1Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (1594790087/10000000000 : ℝ)≤minorWeight p (30623/37500 : ℝ) (203/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight0Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (30623/37500:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((1594790087/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight0Corner1.range
    (RatInterval.point (30623/37500:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight0Corner2 : MinorBoxPowers := ⟨⟨(6371215069026,6374884210983),(6371215069026,6374884210983)⟩,⟨(9537669604603,9538246217571),(9537669604603,9538246217571)⟩,⟨(10476730686975,10477354641491),(10476730686975,10477354641491)⟩,⟨(8352371231475,8357686553496),(8352371231475,8357686553496)⟩,⟨(51053587081999,51073815420921),(51069420619630,51089659081544)⟩⟩
private theorem minor310Cell7Weight0Corner2Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (1594790087/10000000000 : ℝ)≤minorWeight p (32473/37500 : ℝ) (197/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight0Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (32473/37500:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((1594790087/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight0Corner2.range
    (RatInterval.point (32473/37500:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight0Corner3 : MinorBoxPowers := ⟨⟨(6371215069026,6374884210983),(6371215069026,6374884210983)⟩,⟨(10476730686975,10477354641491),(10476730686975,10477354641491)⟩,⟨(10476730686975,10477354641491),(10476730686975,10477354641491)⟩,⟨(8640911074631,8645372434251),(8640911074631,8645372434251)⟩,⟨(54143512692504,54165738713964),(54159885053285,54182121776137)⟩⟩
private theorem minor310Cell7Weight0Corner3Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (1594790087/10000000000 : ℝ)≤minorWeight p (32473/37500 : ℝ) (203/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight0Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (32473/37500:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((1594790087/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight0Corner3.range
    (RatInterval.point (32473/37500:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell7Weight0 (p x y z : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(30623/37500:ℚ), (32473/37500:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1594790087/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(391/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell7Weight0Corner0Sound p hp) (minor310Cell7Weight0Corner1Sound p hp) (minor310Cell7Weight0Corner2Sound p hp) (minor310Cell7Weight0Corner3Sound p hp)


private def minor310Cell7Weight1Corner0 : MinorBoxPowers := ⟨⟨(9537669604603,9538246217571),(9537669604603,9538246217571)⟩,⟨(9537669604603,9538246217571),(9537669604603,9538246217571)⟩,⟨(6371215069026,6374884210983),(6371215069026,6374884210983)⟩,⟨(9663615146589,9664783636266),(9663615146589,9664783636266)⟩,⟨(48037586641084,48055908947918),(48052884446886,48071216307726)⟩⟩
private theorem minor310Cell7Weight1Corner0Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (381734471/2000000000 : ℝ)≤minorWeight p (197/200 : ℝ) (197/200 : ℝ) (32473/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight1Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (197/200:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (32473/37500:ℚ))
  have h0 : (((381734471/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight1Corner0.range
    (RatInterval.point (197/200:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (32473/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight1Corner1 : MinorBoxPowers := ⟨⟨(9537669604603,9538246217571),(9537669604603,9538246217571)⟩,⟨(10476730686975,10477354641491),(10476730686975,10477354641491)⟩,⟨(6371215069026,6374884210983),(6371215069026,6374884210983)⟩,⟨(9997453037824,9997462036551),(9997453037824,9997462036551)⟩,⟨(51053587081999,51073815420921),(51069420619630,51089659081544)⟩⟩
private theorem minor310Cell7Weight1Corner1Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (381734471/2000000000 : ℝ)≤minorWeight p (197/200 : ℝ) (203/200 : ℝ) (32473/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight1Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (197/200:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (32473/37500:ℚ))
  have h0 : (((381734471/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight1Corner1.range
    (RatInterval.point (197/200:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (32473/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight1Corner2 : MinorBoxPowers := ⟨⟨(10476730686975,10477354641491),(10476730686975,10477354641491)⟩,⟨(9537669604603,9538246217571),(9537669604603,9538246217571)⟩,⟨(6371215069026,6374884210983),(6371215069026,6374884210983)⟩,⟨(9997453037824,9997462036551),(9997453037824,9997462036551)⟩,⟨(51053587081999,51073815420921),(51069420619630,51089659081544)⟩⟩
private theorem minor310Cell7Weight1Corner2Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (381734471/2000000000 : ℝ)≤minorWeight p (203/200 : ℝ) (197/200 : ℝ) (32473/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight1Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (203/200:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (32473/37500:ℚ))
  have h0 : (((381734471/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight1Corner2.range
    (RatInterval.point (203/200:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (32473/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight1Corner3 : MinorBoxPowers := ⟨⟨(10476730686975,10477354641491),(10476730686975,10477354641491)⟩,⟨(10476730686975,10477354641491),(10476730686975,10477354641491)⟩,⟨(6371215069026,6374884210983),(6371215069026,6374884210983)⟩,⟨(10341591796965,10342823645952),(10341591796965,10342823645952)⟩,⟨(54143512692504,54165738713964),(54159885053285,54182121776137)⟩⟩
private theorem minor310Cell7Weight1Corner3Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (381734471/2000000000 : ℝ)≤minorWeight p (203/200 : ℝ) (203/200 : ℝ) (32473/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight1Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (203/200:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (32473/37500:ℚ))
  have h0 : (((381734471/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight1Corner3.range
    (RatInterval.point (203/200:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (32473/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell7Weight1 (p x y z : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(30623/37500:ℚ), (32473/37500:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (381734471/2000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(391/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(30623/37500:ℚ), (32473/37500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell7Weight1Corner0Sound p hp) (minor310Cell7Weight1Corner1Sound p hp) (minor310Cell7Weight1Corner2Sound p hp) (minor310Cell7Weight1Corner3Sound p hp)


private theorem minor310Cell7Weight2First (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(8929/75000:ℚ), (14879/75000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(197/100 : ℝ)^p) (14879/75000 : ℝ) := by
  let v0 : ℝ := (197/100 : ℝ)
  have h0 : (⟨(197/100:ℚ), (197/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (197/100:ℚ)
  let v2 : ℝ := (14879/75000 : ℝ)
  have h2 : (⟨(14879/75000:ℚ), (14879/75000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (14879/75000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(141/125:ℚ), (283/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(516/125:ℚ), (1033/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(3185389713/2500000000000:ℚ), (1269547733/200000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8929/75000:ℚ) (12741558852,12850487349)) (right:=powerIntervalFromScaled (14879/75000:ℚ) (63068004297,63477386650)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(83385465092989/10000000000000:ℚ), (83611924617729/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (83385465092989,83611924617729)) (right:=powerIntervalFromScaled (197/100:ℚ) (83385465092989,83611924617729)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(83398206651841/10000000000000:ℚ), (83675402004379/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(23518294275819/2500000000000:ℚ), (47360277534479/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(63068004297/10000000000000:ℚ), (1269547733/200000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (14879/75000:ℚ) (63068004297,63477386650)) (right:=powerIntervalFromScaled (14879/75000:ℚ) (63068004297,63477386650)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(130172360869/5000000000000:ℚ), (131144280819/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(46905444270819/5000000000000:ℚ), (4723010517361/500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (46905444270819/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell7Weight2Second (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((14879/75000 : ℝ)^p+(197/100 : ℝ)^p) (14879/75000 : ℝ) := by
  let v0 : ℝ := (14879/75000 : ℝ)
  have h0 : (⟨(14879/75000:ℚ), (14879/75000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (14879/75000:ℚ)
  let v2 : ℝ := (197/100 : ℝ)
  have h2 : (⟨(197/100:ℚ), (197/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (197/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(141/125:ℚ), (283/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(516/125:ℚ), (1033/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(63068004297/10000000000000:ℚ), (1269547733/200000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (14879/75000:ℚ) (63068004297,63477386650)) (right:=powerIntervalFromScaled (14879/75000:ℚ) (63068004297,63477386650)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(83385465092989/10000000000000:ℚ), (83611924617729/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (83385465092989,83611924617729)) (right:=powerIntervalFromScaled (197/100:ℚ) (83385465092989,83611924617729)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(41724266548643/5000000000000:ℚ), (83675402004379/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(47064972666869/5000000000000:ℚ), (47360277534479/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(130172360869/5000000000000:ℚ), (131144280819/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(938676567721/100000000000:ℚ), (4723010517361/500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (938676567721/100000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell7Weight2Data : MinorBoxPowers := ⟨⟨(63068004297,63477386650),(63068004297,63477386650)⟩,⟨(63068004297,63477386650),(63068004297,63477386650)⟩,⟨(83385465092989,83611924617729),(83385465092989,83611924617729)⟩,⟨(256784174939,260128631232),(256784174939,260128631232)⟩,⟨(353848639461908,354155403566746),(355468281434459,355776844458441)⟩⟩

private theorem minor310Cell7Weight2 (p x y z : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(8929/75000:ℚ), (14879/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(8929/75000:ℚ), (14879/75000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(197/100 : ℝ)^p) : minorWeight p x y z≤(735141/1000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(391/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(8929/75000:ℚ), (14879/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(8929/75000:ℚ), (14879/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(197/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell7Weight2First p hp y hy)
  have boundY : minorWeight p (14879/75000 : ℝ) y (197/100 : ℝ)≤minorWeight p (14879/75000 : ℝ) (14879/75000 : ℝ) (197/100 : ℝ) := by
    rw [minorWeight_swap p (14879/75000 : ℝ) y,minorWeight_swap p (14879/75000 : ℝ) (14879/75000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(14879/75000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell7Weight2Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell7Weight2Data) (by decide +kernel) hp
    (RatInterval.point_contains (14879/75000:ℚ)) (RatInterval.point_contains (14879/75000:ℚ)) (RatInterval.point_contains (197/100:ℚ))
  have exactUpper : ((minor310Cell7Weight2Data.range (RatInterval.point (14879/75000:ℚ)) (RatInterval.point (14879/75000:ℚ)) (RatInterval.point (197/100:ℚ))).hi:ℝ)≤
      (((735141/1000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell7Weight3First (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(8929/75000 : ℝ)^p) (14879/75000 : ℝ) := by
  let v0 : ℝ := (8929/75000 : ℝ)
  have h0 : (⟨(8929/75000:ℚ), (8929/75000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (8929/75000:ℚ)
  let v2 : ℝ := (14879/75000 : ℝ)
  have h2 : (⟨(14879/75000:ℚ), (14879/75000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (14879/75000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(141/125:ℚ), (283/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(516/125:ℚ), (1033/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(83385465092989/10000000000000:ℚ), (91849667979117/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (83385465092989,83611924617729)) (right:=powerIntervalFromScaled (203/100:ℚ) (91589904586267,91849667979117)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(3185389713/2500000000000:ℚ), (12850487349/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8929/75000:ℚ) (12741558852,12850487349)) (right:=powerIntervalFromScaled (8929/75000:ℚ) (12741558852,12850487349)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(83398206651841/10000000000000:ℚ), (45931259233233/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(23518294275819/2500000000000:ℚ), (2599709272601/250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(63068004297/10000000000000:ℚ), (1269547733/200000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (14879/75000:ℚ) (63068004297,63477386650)) (right:=powerIntervalFromScaled (14879/75000:ℚ) (63068004297,63477386650)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(130172360869/5000000000000:ℚ), (131144280819/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(46905444270819/5000000000000:ℚ), (51864013091151/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (46905444270819/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell7Weight3Second (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((14879/75000 : ℝ)^p+(8929/75000 : ℝ)^p) (197/100 : ℝ)≤0 := by
  let v0 : ℝ := (14879/75000 : ℝ)
  have h0 : (⟨(14879/75000:ℚ), (14879/75000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (14879/75000:ℚ)
  let v2 : ℝ := (8929/75000 : ℝ)
  have h2 : (⟨(8929/75000:ℚ), (8929/75000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (8929/75000:ℚ)
  let v4 : ℝ := (197/100 : ℝ)
  have h4 : (⟨(197/100:ℚ), (197/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (197/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(141/125:ℚ), (283/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(516/125:ℚ), (1033/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(63068004297/10000000000000:ℚ), (1269547733/200000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (14879/75000:ℚ) (63068004297,63477386650)) (right:=powerIntervalFromScaled (14879/75000:ℚ) (63068004297,63477386650)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(3185389713/2500000000000:ℚ), (12850487349/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8929/75000:ℚ) (12741558852,12850487349)) (right:=powerIntervalFromScaled (8929/75000:ℚ) (12741558852,12850487349)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(75809563149/10000000000000:ℚ), (76327873999/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(2672287101/312500000000:ℚ), (86403153367/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(83385465092989/10000000000000:ℚ), (83611924617729/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (83385465092989,83611924617729)) (right:=powerIntervalFromScaled (197/100:ℚ) (83385465092989,83611924617729)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(172107599951929/5000000000000:ℚ), (345484472520457/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-13815958373329/400000000000:ℚ), (-344128796750491/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-344128796750491/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell7Weight3Data : MinorBoxPowers := ⟨⟨(63068004297,63477386650),(63068004297,63477386650)⟩,⟨(83385465092989,83611924617729),(83385465092989,83611924617729)⟩,⟨(12741558852,12850487349),(12741558852,12850487349)⟩,⟨(3452390364231,3465388908044),(3452390364231,3465388908044)⟩,⟨(353490405669893,353796772131520),(355107242263209,355415404129046)⟩⟩

private theorem minor310Cell7Weight3 (p x y z : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(8929/75000:ℚ), (14879/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(8929/75000:ℚ), (14879/75000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(8929/75000 : ℝ)^p) : minorWeight p x y z≤(19606693/2000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(391/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(8929/75000:ℚ), (14879/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(8929/75000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell7Weight3First p hp y hy)
  have boundY : minorWeight p (14879/75000 : ℝ) y (8929/75000 : ℝ)≤minorWeight p (14879/75000 : ℝ) (197/100 : ℝ) (8929/75000 : ℝ) := by
    rw [minorWeight_swap p (14879/75000 : ℝ) y,minorWeight_swap p (14879/75000 : ℝ) (197/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(197/100 : ℝ)) (by norm_num : 0≤(14879/75000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell7Weight3Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell7Weight3Data) (by decide +kernel) hp
    (RatInterval.point_contains (14879/75000:ℚ)) (RatInterval.point_contains (197/100:ℚ)) (RatInterval.point_contains (8929/75000:ℚ))
  have exactUpper : ((minor310Cell7Weight3Data.range (RatInterval.point (14879/75000:ℚ)) (RatInterval.point (197/100:ℚ)) (RatInterval.point (8929/75000:ℚ))).hi:ℝ)≤
      (((19606693/2000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell7Weight4Corner0 : MinorBoxPowers := ⟨⟨(13629279150672,13634676773495),(13629279150672,13634676773495)⟩,⟨(13629279150672,13634676773495),(13629279150672,13634676773495)⟩,⟨(18312580848832,18326754067559),(18312580848832,18326754067559)⟩,⟨(12502174613150,12512079082016),(12502174613150,12512079082016)⟩,⟨(127879568455235,127958782796421),(127997321636652,128076637562828)⟩⟩
private theorem minor310Cell7Weight4Corner0Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (440956157/5000000000 : ℝ)≤minorWeight p (20701/18750 : ℝ) (20701/18750 : ℝ) (22751/18750 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight4Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (20701/18750:ℚ))
    (RatInterval.point_contains (20701/18750:ℚ)) (RatInterval.point_contains (22751/18750:ℚ))
  have h0 : (((440956157/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight4Corner0.range
    (RatInterval.point (20701/18750:ℚ)) (RatInterval.point (20701/18750:ℚ))
    (RatInterval.point (22751/18750:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight4Corner1 : MinorBoxPowers := ⟨⟨(13629279150672,13634676773495),(13629279150672,13634676773495)⟩,⟨(18312580848832,18326754067559),(18312580848832,18326754067559)⟩,⟨(18312580848832,18326754067559),(18312580848832,18326754067559)⟩,⟨(13907334435735,13923610170890),(13907334435735,13923610170890)⟩,⟨(150726030631503,150825421085413),(150896128527661,150995672528203)⟩⟩
private theorem minor310Cell7Weight4Corner1Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (440956157/5000000000 : ℝ)≤minorWeight p (20701/18750 : ℝ) (22751/18750 : ℝ) (22751/18750 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight4Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (20701/18750:ℚ))
    (RatInterval.point_contains (22751/18750:ℚ)) (RatInterval.point_contains (22751/18750:ℚ))
  have h0 : (((440956157/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight4Corner1.range
    (RatInterval.point (20701/18750:ℚ)) (RatInterval.point (22751/18750:ℚ))
    (RatInterval.point (22751/18750:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight4Corner2 : MinorBoxPowers := ⟨⟨(18312580848832,18326754067559),(18312580848832,18326754067559)⟩,⟨(13629279150672,13634676773495),(13629279150672,13634676773495)⟩,⟨(18312580848832,18326754067559),(18312580848832,18326754067559)⟩,⟨(13907334435735,13923610170890),(13907334435735,13923610170890)⟩,⟨(150726030631503,150825421085413),(150896128527661,150995672528203)⟩⟩
private theorem minor310Cell7Weight4Corner2Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (440956157/5000000000 : ℝ)≤minorWeight p (22751/18750 : ℝ) (20701/18750 : ℝ) (22751/18750 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight4Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (22751/18750:ℚ))
    (RatInterval.point_contains (20701/18750:ℚ)) (RatInterval.point_contains (22751/18750:ℚ))
  have h0 : (((440956157/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight4Corner2.range
    (RatInterval.point (22751/18750:ℚ)) (RatInterval.point (20701/18750:ℚ))
    (RatInterval.point (22751/18750:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight4Corner3 : MinorBoxPowers := ⟨⟨(18312580848832,18326754067559),(18312580848832,18326754067559)⟩,⟨(18312580848832,18326754067559),(18312580848832,18326754067559)⟩,⟨(18312580848832,18326754067559),(18312580848832,18326754067559)⟩,⟨(15470424713468,15494380983377),(15470424713468,15494380983377)⟩,⟨(175069314325439,175191130275614),(175297050429877,175419080253780)⟩⟩
private theorem minor310Cell7Weight4Corner3Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (440956157/5000000000 : ℝ)≤minorWeight p (22751/18750 : ℝ) (22751/18750 : ℝ) (22751/18750 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight4Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (22751/18750:ℚ))
    (RatInterval.point_contains (22751/18750:ℚ)) (RatInterval.point_contains (22751/18750:ℚ))
  have h0 : (((440956157/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight4Corner3.range
    (RatInterval.point (22751/18750:ℚ)) (RatInterval.point (22751/18750:ℚ))
    (RatInterval.point (22751/18750:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell7Weight4 (p x y z : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(20701/18750:ℚ), (22751/18750:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(20701/18750:ℚ), (22751/18750:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(20701/18750:ℚ), (22751/18750:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (440956157/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(391/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(20701/18750:ℚ), (22751/18750:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell7Weight4Corner0Sound p hp) (minor310Cell7Weight4Corner1Sound p hp) (minor310Cell7Weight4Corner2Sound p hp) (minor310Cell7Weight4Corner3Sound p hp)


private def minor310Cell7Weight5Corner0 : MinorBoxPowers := ⟨⟨(4970352103220,4974791818457),(4970352103220,4974791818457)⟩,⟨(9090108598537,9091216176026),(9090108598537,9091216176026)⟩,⟨(10968691928732,10969988890989),(10968691928732,10969988890989)⟩,⟨(7503963149051,7511581117442),(7503963149051,7511581117442)⟩,⟨(46720965790304,46738470300743),(46742435236948,46759953011093)⟩⟩
private theorem minor310Cell7Weight5Corner0Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (190114391/1250000000 : ℝ)≤minorWeight p (14999/18750 : ℝ) (97/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight5Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (14999/18750:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((190114391/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight5Corner0.range
    (RatInterval.point (14999/18750:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight5Corner1 : MinorBoxPowers := ⟨⟨(4970352103220,4974791818457),(4970352103220,4974791818457)⟩,⟨(10968691928732,10969988890989),(10968691928732,10969988890989)⟩,⟨(10968691928732,10969988890989),(10968691928732,10969988890989)⟩,⟨(8031503034667,8037726692604),(8031503034667,8037726692604)⟩,⟨(52762523190111,52783850931574),(52785700111322,52807042856596)⟩⟩
private theorem minor310Cell7Weight5Corner1Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (190114391/1250000000 : ℝ)≤minorWeight p (14999/18750 : ℝ) (103/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight5Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (14999/18750:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((190114391/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight5Corner1.range
    (RatInterval.point (14999/18750:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight5Corner2 : MinorBoxPowers := ⟨⟨(6763214406135,6766593288162),(6763214406135,6766593288162)⟩,⟨(9090108598537,9091216176026),(9090108598537,9091216176026)⟩,⟨(10968691928732,10969988890989),(10968691928732,10969988890989)⟩,⟨(8387601543830,8392814456511),(8387601543830,8392814456511)⟩,⟨(52480390543060,52501535841950),(52499406184836,52520563768723)⟩⟩
private theorem minor310Cell7Weight5Corner2Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (190114391/1250000000 : ℝ)≤minorWeight p (16549/18750 : ℝ) (97/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight5Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (16549/18750:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((190114391/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight5Corner2.range
    (RatInterval.point (16549/18750:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight5Corner3 : MinorBoxPowers := ⟨⟨(6763214406135,6766593288162),(6763214406135,6766593288162)⟩,⟨(10968691928732,10969988890989),(10968691928732,10969988890989)⟩,⟨(10968691928732,10969988890989),(10968691928732,10969988890989)⟩,⟨(8977262536447,8980685654386),(8977262536447,8980685654386)⟩,⟨(58802707712427,58828026333368),(58823271550556,58848604025417)⟩⟩
private theorem minor310Cell7Weight5Corner3Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (190114391/1250000000 : ℝ)≤minorWeight p (16549/18750 : ℝ) (103/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight5Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (16549/18750:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((190114391/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight5Corner3.range
    (RatInterval.point (16549/18750:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell7Weight5 (p x y z : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(14999/18750:ℚ), (16549/18750:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (190114391/1250000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(391/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell7Weight5Corner0Sound p hp) (minor310Cell7Weight5Corner1Sound p hp) (minor310Cell7Weight5Corner2Sound p hp) (minor310Cell7Weight5Corner3Sound p hp)


private def minor310Cell7Weight6Corner0 : MinorBoxPowers := ⟨⟨(9090108598537,9091216176026),(9090108598537,9091216176026)⟩,⟨(9090108598537,9091216176026),(9090108598537,9091216176026)⟩,⟨(6763214406135,6766593288162),(6763214406135,6766593288162)⟩,⟨(9333643445405,9335918085590),(9333643445405,9335918085590)⟩,⟨(46452409565949,46469748366848),(46469916057583,46487265649184)⟩⟩
private theorem minor310Cell7Weight6Corner0Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (454113719/2500000000 : ℝ)≤minorWeight p (97/100 : ℝ) (97/100 : ℝ) (16549/18750 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight6Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (97/100:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (16549/18750:ℚ))
  have h0 : (((454113719/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight6Corner0.range
    (RatInterval.point (97/100:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (16549/18750:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight6Corner1 : MinorBoxPowers := ⟨⟨(9090108598537,9091216176026),(9090108598537,9091216176026)⟩,⟨(10968691928732,10969988890989),(10968691928732,10969988890989)⟩,⟨(6763214406135,6766593288162),(6763214406135,6766593288162)⟩,⟨(9989812605323,9989848584910),(9989812605323,9989848584910)⟩,⟨(52480390543060,52501535841950),(52499406184836,52520563768723)⟩⟩
private theorem minor310Cell7Weight6Corner1Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (454113719/2500000000 : ℝ)≤minorWeight p (97/100 : ℝ) (103/100 : ℝ) (16549/18750 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight6Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (97/100:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (16549/18750:ℚ))
  have h0 : (((454113719/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight6Corner1.range
    (RatInterval.point (97/100:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (16549/18750:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight6Corner2 : MinorBoxPowers := ⟨⟨(10968691928732,10969988890989),(10968691928732,10969988890989)⟩,⟨(9090108598537,9091216176026),(9090108598537,9091216176026)⟩,⟨(6763214406135,6766593288162),(6763214406135,6766593288162)⟩,⟨(9989812605323,9989848584910),(9989812605323,9989848584910)⟩,⟨(52480390543060,52501535841950),(52499406184836,52520563768723)⟩⟩
private theorem minor310Cell7Weight6Corner2Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (454113719/2500000000 : ℝ)≤minorWeight p (103/100 : ℝ) (97/100 : ℝ) (16549/18750 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight6Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (103/100:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (16549/18750:ℚ))
  have h0 : (((454113719/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight6Corner2.range
    (RatInterval.point (103/100:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (16549/18750:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight6Corner3 : MinorBoxPowers := ⟨⟨(10968691928732,10969988890989),(10968691928732,10969988890989)⟩,⟨(10968691928732,10969988890989),(10968691928732,10969988890989)⟩,⟨(6763214406135,6766593288162),(6763214406135,6766593288162)⟩,⟨(10689583374069,10692111443215),(10689583374069,10692111443215)⟩,⟨(58802707712427,58828026333368),(58823271550556,58848604025417)⟩⟩
private theorem minor310Cell7Weight6Corner3Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (454113719/2500000000 : ℝ)≤minorWeight p (103/100 : ℝ) (103/100 : ℝ) (16549/18750 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight6Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (103/100:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (16549/18750:ℚ))
  have h0 : (((454113719/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight6Corner3.range
    (RatInterval.point (103/100:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (16549/18750:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell7Weight6 (p x y z : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(14999/18750:ℚ), (16549/18750:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (454113719/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(391/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(14999/18750:ℚ), (16549/18750:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell7Weight6Corner0Sound p hp) (minor310Cell7Weight6Corner1Sound p hp) (minor310Cell7Weight6Corner2Sound p hp) (minor310Cell7Weight6Corner3Sound p hp)


private theorem minor310Cell7Weight7First (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(3277/37500:ℚ), (8627/37500:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(97/50 : ℝ)^p) (8627/37500 : ℝ) := by
  let v0 : ℝ := (97/50 : ℝ)
  have h0 : (⟨(97/50:ℚ), (97/50:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97/50:ℚ)
  let v2 : ℝ := (8627/37500 : ℝ)
  have h2 : (⟨(8627/37500:ℚ), (8627/37500:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (8627/37500:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(141/125:ℚ), (283/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(516/125:ℚ), (1033/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(4837336327/10000000000000:ℚ), (3152460579/312500000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3277/37500:ℚ) (4837336327,4884729324)) (right:=powerIntervalFromScaled (8627/37500:ℚ) (100287535034,100878738528)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(79477429268109/10000000000000:ℚ), (39844191842263/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (79477429268109,79688383684526)) (right:=powerIntervalFromScaled (97/50:ℚ) (79477429268109,79688383684526)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(19870566651109/2500000000000:ℚ), (39894631211527/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(89655996729803/10000000000000:ℚ), (45160722531449/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(50143767517/5000000000000:ℚ), (3152460579/312500000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8627/37500:ℚ) (100287535034,100878738528)) (right:=powerIntervalFromScaled (8627/37500:ℚ) (100287535034,100878738528)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(20699347231/500000000000:ℚ), (208415473799/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(17847833156441/2000000000000:ℚ), (44953729059139/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (17847833156441/2000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell7Weight7Second (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((8627/37500 : ℝ)^p+(97/50 : ℝ)^p) (8627/37500 : ℝ) := by
  let v0 : ℝ := (8627/37500 : ℝ)
  have h0 : (⟨(8627/37500:ℚ), (8627/37500:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (8627/37500:ℚ)
  let v2 : ℝ := (97/50 : ℝ)
  have h2 : (⟨(97/50:ℚ), (97/50:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97/50:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(141/125:ℚ), (283/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(516/125:ℚ), (1033/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(50143767517/5000000000000:ℚ), (3152460579/312500000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8627/37500:ℚ) (100287535034,100878738528)) (right:=powerIntervalFromScaled (8627/37500:ℚ) (100287535034,100878738528)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(79477429268109/10000000000000:ℚ), (39844191842263/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (79477429268109,79688383684526)) (right:=powerIntervalFromScaled (97/50:ℚ) (79477429268109,79688383684526)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(79577716803143/10000000000000:ℚ), (39894631211527/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(17952732910789/2000000000000:ℚ), (45160722531449/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(20699347231/500000000000:ℚ), (208415473799/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(89346833606347/10000000000000:ℚ), (44953729059139/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (89346833606347/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell7Weight7Data : MinorBoxPowers := ⟨⟨(100287535034,100878738528),(100287535034,100878738528)⟩,⟨(100287535034,100878738528),(100287535034,100878738528)⟩,⟨(79477429268109,79688383684526),(79477429268109,79688383684526)⟩,⟨(359070554711,363316535646),(359070554711,363316535646)⟩,⟨(326983033209494,327260227522091),(328447179481291,328725971865201)⟩⟩

private theorem minor310Cell7Weight7 (p x y z : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(3277/37500:ℚ), (8627/37500:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(3277/37500:ℚ), (8627/37500:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(97/50 : ℝ)^p) : minorWeight p x y z≤(5555587/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(391/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(3277/37500:ℚ), (8627/37500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(3277/37500:ℚ), (8627/37500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(97/50 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell7Weight7First p hp y hy)
  have boundY : minorWeight p (8627/37500 : ℝ) y (97/50 : ℝ)≤minorWeight p (8627/37500 : ℝ) (8627/37500 : ℝ) (97/50 : ℝ) := by
    rw [minorWeight_swap p (8627/37500 : ℝ) y,minorWeight_swap p (8627/37500 : ℝ) (8627/37500 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(8627/37500 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell7Weight7Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell7Weight7Data) (by decide +kernel) hp
    (RatInterval.point_contains (8627/37500:ℚ)) (RatInterval.point_contains (8627/37500:ℚ)) (RatInterval.point_contains (97/50:ℚ))
  have exactUpper : ((minor310Cell7Weight7Data.range (RatInterval.point (8627/37500:ℚ)) (RatInterval.point (8627/37500:ℚ)) (RatInterval.point (97/50:ℚ))).hi:ℝ)≤
      (((5555587/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell7Weight8First (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(3277/37500 : ℝ)^p) (8627/37500 : ℝ) := by
  let v0 : ℝ := (3277/37500 : ℝ)
  have h0 : (⟨(3277/37500:ℚ), (3277/37500:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3277/37500:ℚ)
  let v2 : ℝ := (8627/37500 : ℝ)
  have h2 : (⟨(8627/37500:ℚ), (8627/37500:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (8627/37500:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(141/125:ℚ), (283/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(516/125:ℚ), (1033/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(79477429268109/10000000000000:ℚ), (48084171618179/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (79477429268109,79688383684526)) (right:=powerIntervalFromScaled (103/50:ℚ) (95890738934208,96168343236358)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(4837336327/10000000000000:ℚ), (1221182331/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3277/37500:ℚ) (4837336327,4884729324)) (right:=powerIntervalFromScaled (3277/37500:ℚ) (4837336327,4884729324)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(19870566651109/2500000000000:ℚ), (48086613982841/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(89655996729803/10000000000000:ℚ), (108868094057153/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(50143767517/5000000000000:ℚ), (3152460579/312500000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8627/37500:ℚ) (100287535034,100878738528)) (right:=powerIntervalFromScaled (8627/37500:ℚ) (100287535034,100878738528)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(20699347231/500000000000:ℚ), (208415473799/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(17847833156441/2000000000000:ℚ), (108454107112533/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (17847833156441/2000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell7Weight8Second (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((8627/37500 : ℝ)^p+(3277/37500 : ℝ)^p) (97/50 : ℝ)≤0 := by
  let v0 : ℝ := (8627/37500 : ℝ)
  have h0 : (⟨(8627/37500:ℚ), (8627/37500:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (8627/37500:ℚ)
  let v2 : ℝ := (3277/37500 : ℝ)
  have h2 : (⟨(3277/37500:ℚ), (3277/37500:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3277/37500:ℚ)
  let v4 : ℝ := (97/50 : ℝ)
  have h4 : (⟨(97/50:ℚ), (97/50:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97/50:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(141/125:ℚ), (283/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(516/125:ℚ), (1033/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(50143767517/5000000000000:ℚ), (3152460579/312500000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8627/37500:ℚ) (100287535034,100878738528)) (right:=powerIntervalFromScaled (8627/37500:ℚ) (100287535034,100878738528)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(4837336327/10000000000000:ℚ), (1221182331/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3277/37500:ℚ) (4837336327,4884729324)) (right:=powerIntervalFromScaled (3277/37500:ℚ) (4837336327,4884729324)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(105124871361/10000000000000:ℚ), (26440866963/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(23716170979/2000000000000:ℚ), (119724245609/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(79477429268109/10000000000000:ℚ), (39844191842263/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (79477429268109,79688383684526)) (right:=powerIntervalFromScaled (97/50:ℚ) (79477429268109,79688383684526)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(328082828018753/10000000000000:ℚ), (164636200692231/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-329153820529567/10000000000000:ℚ), (-40995387971643/1250000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-40995387971643/1250000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell7Weight8Data : MinorBoxPowers := ⟨⟨(100287535034,100878738528),(100287535034,100878738528)⟩,⟨(79477429268109,79688383684526),(79477429268109,79688383684526)⟩,⟨(4837336327,4884729324),(4837336327,4884729324)⟩,⟨(4012189662286,4025158010200),(4012189662286,4025158010200)⟩,⟨(326325110023996,326601586752258),(327784310759303,328062379444968)⟩⟩

private theorem minor310Cell7Weight8 (p x y z : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(3277/37500:ℚ), (8627/37500:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(3277/37500:ℚ), (8627/37500:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(3277/37500 : ℝ)^p) : minorWeight p x y z≤(61674047/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(391/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(3277/37500:ℚ), (8627/37500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(3277/37500 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell7Weight8First p hp y hy)
  have boundY : minorWeight p (8627/37500 : ℝ) y (3277/37500 : ℝ)≤minorWeight p (8627/37500 : ℝ) (97/50 : ℝ) (3277/37500 : ℝ) := by
    rw [minorWeight_swap p (8627/37500 : ℝ) y,minorWeight_swap p (8627/37500 : ℝ) (97/50 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(97/50 : ℝ)) (by norm_num : 0≤(8627/37500 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell7Weight8Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell7Weight8Data) (by decide +kernel) hp
    (RatInterval.point_contains (8627/37500:ℚ)) (RatInterval.point_contains (97/50:ℚ)) (RatInterval.point_contains (3277/37500:ℚ))
  have exactUpper : ((minor310Cell7Weight8Data.range (RatInterval.point (8627/37500:ℚ)) (RatInterval.point (97/50:ℚ)) (RatInterval.point (3277/37500:ℚ))).hi:ℝ)≤
      (((61674047/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell7Weight9Corner0 : MinorBoxPowers := ⟨⟨(11907029224251,11909687191477),(11907029224251,11909687191477)⟩,⟨(11907029224251,11909687191477),(11907029224251,11909687191477)⟩,⟨(20607085139684,20626147595656),(20607085139684,20626147595656)⟩,⟨(11341526711849,11346590740893),(11341526711849,11346590740893)⟩,⟨(122503783914079,122578389071575),(122616772472875,122691473924858)⟩⟩
private theorem minor310Cell7Weight9Corner0Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (157454529/2000000000 : ℝ)≤minorWeight p (9913/9375 : ℝ) (9913/9375 : ℝ) (11813/9375 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight9Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (9913/9375:ℚ))
    (RatInterval.point_contains (9913/9375:ℚ)) (RatInterval.point_contains (11813/9375:ℚ))
  have h0 : (((157454529/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight9Corner0.range
    (RatInterval.point (9913/9375:ℚ)) (RatInterval.point (9913/9375:ℚ))
    (RatInterval.point (11813/9375:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight9Corner1 : MinorBoxPowers := ⟨⟨(11907029224251,11909687191477),(11907029224251,11909687191477)⟩,⟨(20607085139684,20626147595656),(20607085139684,20626147595656)⟩,⟨(20607085139684,20626147595656),(20607085139684,20626147595656)⟩,⟨(13822113991221,13837988371351),(13822113991221,13837988371351)⟩,⟨(165452226304234,165565077536812),(165665719789776,165778768586439)⟩⟩
private theorem minor310Cell7Weight9Corner1Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (157454529/2000000000 : ℝ)≤minorWeight p (9913/9375 : ℝ) (11813/9375 : ℝ) (11813/9375 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight9Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (9913/9375:ℚ))
    (RatInterval.point_contains (11813/9375:ℚ)) (RatInterval.point_contains (11813/9375:ℚ))
  have h0 : (((157454529/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight9Corner1.range
    (RatInterval.point (9913/9375:ℚ)) (RatInterval.point (11813/9375:ℚ))
    (RatInterval.point (11813/9375:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight9Corner2 : MinorBoxPowers := ⟨⟨(20607085139684,20626147595656),(20607085139684,20626147595656)⟩,⟨(11907029224251,11909687191477),(11907029224251,11909687191477)⟩,⟨(20607085139684,20626147595656),(20607085139684,20626147595656)⟩,⟨(13822113991221,13837988371351),(13822113991221,13837988371351)⟩,⟨(165452226304234,165565077536812),(165665719789776,165778768586439)⟩⟩
private theorem minor310Cell7Weight9Corner2Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (157454529/2000000000 : ℝ)≤minorWeight p (11813/9375 : ℝ) (9913/9375 : ℝ) (11813/9375 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight9Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (11813/9375:ℚ))
    (RatInterval.point_contains (9913/9375:ℚ)) (RatInterval.point_contains (11813/9375:ℚ))
  have h0 : (((157454529/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight9Corner2.range
    (RatInterval.point (11813/9375:ℚ)) (RatInterval.point (9913/9375:ℚ))
    (RatInterval.point (11813/9375:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight9Corner3 : MinorBoxPowers := ⟨⟨(20607085139684,20626147595656),(20607085139684,20626147595656)⟩,⟨(20607085139684,20626147595656),(20607085139684,20626147595656)⟩,⟨(20607085139684,20626147595656),(20607085139684,20626147595656)⟩,⟨(16845248443202,16876428042434),(16845248443202,16876428042434)⟩,⟨(213478598160028,213637436444835),(213810524610249,213969690640731)⟩⟩
private theorem minor310Cell7Weight9Corner3Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (157454529/2000000000 : ℝ)≤minorWeight p (11813/9375 : ℝ) (11813/9375 : ℝ) (11813/9375 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight9Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (11813/9375:ℚ))
    (RatInterval.point_contains (11813/9375:ℚ)) (RatInterval.point_contains (11813/9375:ℚ))
  have h0 : (((157454529/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight9Corner3.range
    (RatInterval.point (11813/9375:ℚ)) (RatInterval.point (11813/9375:ℚ))
    (RatInterval.point (11813/9375:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell7Weight9 (p x y z : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(9913/9375:ℚ), (11813/9375:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(9913/9375:ℚ), (11813/9375:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(9913/9375:ℚ), (11813/9375:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (157454529/2000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(391/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(9913/9375:ℚ), (11813/9375:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell7Weight9Corner0Sound p hp) (minor310Cell7Weight9Corner1Sound p hp) (minor310Cell7Weight9Corner2Sound p hp) (minor310Cell7Weight9Corner3Sound p hp)


private def minor310Cell7Weight10Corner0 : MinorBoxPowers := ⟨⟨(4653161880661,4657710521690),(4653161880661,4657710521690)⟩,⟨(8657062636858,8658657204735),(8657062636858,8658657204735)⟩,⟨(11476137855801,11478158609074),(11476137855801,11478158609074)⟩,⟨(7199094976020,7207459679643),(7199094976020,7207459679643)⟩,⟨(45961953727332,45978990873872),(45987394127335,46004446889793)⟩⟩
private theorem minor310Cell7Weight10Corner0Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (722953301/5000000000 : ℝ)≤minorWeight p (9791/12500 : ℝ) (191/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight10Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (9791/12500:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((722953301/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight10Corner0.range
    (RatInterval.point (9791/12500:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight10Corner1 : MinorBoxPowers := ⟨⟨(4653161880661,4657710521690),(4653161880661,4657710521690)⟩,⟨(11476137855801,11478158609074),(11476137855801,11478158609074)⟩,⟨(11476137855801,11478158609074),(11476137855801,11478158609074)⟩,⟨(7971751043678,7978138915653),(7971751043678,7978138915653)⟩,⟨(55081572697584,55104413788973),(55110376306001,55133236345233)⟩⟩
private theorem minor310Cell7Weight10Corner1Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (722953301/5000000000 : ℝ)≤minorWeight p (9791/12500 : ℝ) (209/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight10Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (9791/12500:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((722953301/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight10Corner1.range
    (RatInterval.point (9791/12500:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight10Corner2 : MinorBoxPowers := ⟨⟨(7171317254053,7174363152855),(7171317254053,7174363152855)⟩,⟨(8657062636858,8658657204735),(8657062636858,8658657204735)⟩,⟨(11476137855801,11478158609074),(11476137855801,11478158609074)⟩,⟨(8417301487381,8422427661576),(8417301487381,8422427661576)⟩,⟨(54076411004341,54098593179012),(54098580293764,54120776952452)⟩⟩
private theorem minor310Cell7Weight10Corner2Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (722953301/5000000000 : ℝ)≤minorWeight p (11241/12500 : ℝ) (191/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight10Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (11241/12500:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((722953301/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight10Corner2.range
    (RatInterval.point (11241/12500:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight10Corner3 : MinorBoxPowers := ⟨⟨(7171317254053,7174363152855),(7171317254053,7174363152855)⟩,⟨(11476137855801,11478158609074),(11476137855801,11478158609074)⟩,⟨(11476137855801,11478158609074),(11476137855801,11478158609074)⟩,⟨(9320703802422,9323020991831),(9320703802422,9323020991831)⟩,⟨(63783794793718,63812518884059),(63809013001679,63837754580333)⟩⟩
private theorem minor310Cell7Weight10Corner3Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (722953301/5000000000 : ℝ)≤minorWeight p (11241/12500 : ℝ) (209/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight10Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (11241/12500:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((722953301/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight10Corner3.range
    (RatInterval.point (11241/12500:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell7Weight10 (p x y z : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(9791/12500:ℚ), (11241/12500:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (722953301/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(391/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell7Weight10Corner0Sound p hp) (minor310Cell7Weight10Corner1Sound p hp) (minor310Cell7Weight10Corner2Sound p hp) (minor310Cell7Weight10Corner3Sound p hp)


private def minor310Cell7Weight11Corner0 : MinorBoxPowers := ⟨⟨(8657062636858,8658657204735),(8657062636858,8658657204735)⟩,⟨(8657062636858,8658657204735),(8657062636858,8658657204735)⟩,⟨(7171317254053,7174363152855),(7171317254053,7174363152855)⟩,⟨(9010058967097,9013378447238),(9010058967097,9013378447238)⟩,⟨(45028214523938,45044680903982),(45047482755672,45063960866564)⟩⟩
private theorem minor310Cell7Weight11Corner0Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (1730010537/10000000000 : ℝ)≤minorWeight p (191/200 : ℝ) (191/200 : ℝ) (11241/12500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight11Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (191/200:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (11241/12500:ℚ))
  have h0 : (((1730010537/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight11Corner0.range
    (RatInterval.point (191/200:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (11241/12500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight11Corner1 : MinorBoxPowers := ⟨⟨(8657062636858,8658657204735),(8657062636858,8658657204735)⟩,⟨(11476137855801,11478158609074),(11476137855801,11478158609074)⟩,⟨(7171317254053,7174363152855),(7171317254053,7174363152855)⟩,⟨(9977080065454,9977160962069),(9977080065454,9977160962069)⟩,⟨(54076411004341,54098593179012),(54098580293764,54120776952452)⟩⟩
private theorem minor310Cell7Weight11Corner1Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (1730010537/10000000000 : ℝ)≤minorWeight p (191/200 : ℝ) (209/200 : ℝ) (11241/12500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight11Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (191/200:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (11241/12500:ℚ))
  have h0 : (((1730010537/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight11Corner1.range
    (RatInterval.point (191/200:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (11241/12500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight11Corner2 : MinorBoxPowers := ⟨⟨(11476137855801,11478158609074),(11476137855801,11478158609074)⟩,⟨(8657062636858,8658657204735),(8657062636858,8658657204735)⟩,⟨(7171317254053,7174363152855),(7171317254053,7174363152855)⟩,⟨(9977080065454,9977160962069),(9977080065454,9977160962069)⟩,⟨(54076411004341,54098593179012),(54098580293764,54120776952452)⟩⟩
private theorem minor310Cell7Weight11Corner2Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (1730010537/10000000000 : ℝ)≤minorWeight p (209/200 : ℝ) (191/200 : ℝ) (11241/12500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight11Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (209/200:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (11241/12500:ℚ))
  have h0 : (((1730010537/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight11Corner2.range
    (RatInterval.point (209/200:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (11241/12500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight11Corner3 : MinorBoxPowers := ⟨⟨(11476137855801,11478158609074),(11476137855801,11478158609074)⟩,⟨(11476137855801,11478158609074),(11476137855801,11478158609074)⟩,⟨(7171317254053,7174363152855),(7171317254053,7174363152855)⟩,⟨(11043998811956,11047888476204),(11043998811956,11047888476204)⟩,⟨(63783794793718,63812518884059),(63809013001679,63837754580333)⟩⟩
private theorem minor310Cell7Weight11Corner3Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (1730010537/10000000000 : ℝ)≤minorWeight p (209/200 : ℝ) (209/200 : ℝ) (11241/12500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight11Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (209/200:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (11241/12500:ℚ))
  have h0 : (((1730010537/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight11Corner3.range
    (RatInterval.point (209/200:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (11241/12500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell7Weight11 (p x y z : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(9791/12500:ℚ), (11241/12500:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1730010537/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(391/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(9791/12500:ℚ), (11241/12500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell7Weight11Corner0Sound p hp) (minor310Cell7Weight11Corner1Sound p hp) (minor310Cell7Weight11Corner2Sound p hp) (minor310Cell7Weight11Corner3Sound p hp)


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private theorem minor310Cell7Weight12First (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(1393/25000:ℚ), (6543/25000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(191/100 : ℝ)^p) (6543/25000 : ℝ) := by
  let v0 : ℝ := (191/100 : ℝ)
  have h0 : (⟨(191/100:ℚ), (191/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (191/100:ℚ)
  let v2 : ℝ := (6543/25000 : ℝ)
  have h2 : (⟨(6543/25000:ℚ), (6543/25000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (6543/25000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(141/125:ℚ), (283/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(516/125:ℚ), (1033/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(236339757/2000000000000:ℚ), (3020117607/200000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1393/25000:ℚ) (1181698785,1195426133)) (right:=powerIntervalFromScaled (6543/25000:ℚ) (150198365717,151005880350)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(9461987843839/1250000000000:ℚ), (75892088802763/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (75695902750712,75892088802763)) (right:=powerIntervalFromScaled (191/100:ℚ) (75695902750712,75892088802763)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(75697084449497/10000000000000:ℚ), (76043094683113/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(10673288907379/1250000000000:ℚ), (21520195795321/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(150198365717/10000000000000:ℚ), (3020117607/200000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6543/25000:ℚ) (150198365717,151005880350)) (right:=powerIntervalFromScaled (6543/25000:ℚ) (150198365717,151005880350)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(620018853679/10000000000000:ℚ), (623956297607/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(3390494198457/400000000000:ℚ), (17092152865521/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (3390494198457/400000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell7Weight12Second (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((6543/25000 : ℝ)^p+(191/100 : ℝ)^p) (6543/25000 : ℝ) := by
  let v0 : ℝ := (6543/25000 : ℝ)
  have h0 : (⟨(6543/25000:ℚ), (6543/25000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (6543/25000:ℚ)
  let v2 : ℝ := (191/100 : ℝ)
  have h2 : (⟨(191/100:ℚ), (191/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (191/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(141/125:ℚ), (283/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(516/125:ℚ), (1033/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(150198365717/10000000000000:ℚ), (3020117607/200000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6543/25000:ℚ) (150198365717,151005880350)) (right:=powerIntervalFromScaled (6543/25000:ℚ) (150198365717,151005880350)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(9461987843839/1250000000000:ℚ), (75892088802763/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (75695902750712,75892088802763)) (right:=powerIntervalFromScaled (191/100:ℚ) (75695902750712,75892088802763)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(75846101116429/10000000000000:ℚ), (76043094683113/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(85554402059331/10000000000000:ℚ), (21520195795321/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(620018853679/10000000000000:ℚ), (623956297607/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(21232611440431/2500000000000:ℚ), (17092152865521/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (21232611440431/2500000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell7Weight12Data : MinorBoxPowers := ⟨⟨(150198365717,151005880350),(150198365717,151005880350)⟩,⟨(150198365717,151005880350),(150198365717,151005880350)⟩,⟨(75695902750712,75892088802763),(75695902750712,75892088802763)⟩,⟨(480820269926,486004256202),(480820269926,486004256202)⟩,⟨(301996304389341,302246478413635),(303318241148132,303569832448269)⟩⟩

private theorem minor310Cell7Weight12 (p x y z : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(1393/25000:ℚ), (6543/25000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(1393/25000:ℚ), (6543/25000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(191/100 : ℝ)^p) : minorWeight p x y z≤(8046527/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(391/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(1393/25000:ℚ), (6543/25000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(1393/25000:ℚ), (6543/25000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(191/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell7Weight12First p hp y hy)
  have boundY : minorWeight p (6543/25000 : ℝ) y (191/100 : ℝ)≤minorWeight p (6543/25000 : ℝ) (6543/25000 : ℝ) (191/100 : ℝ) := by
    rw [minorWeight_swap p (6543/25000 : ℝ) y,minorWeight_swap p (6543/25000 : ℝ) (6543/25000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(6543/25000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell7Weight12Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell7Weight12Data) (by decide +kernel) hp
    (RatInterval.point_contains (6543/25000:ℚ)) (RatInterval.point_contains (6543/25000:ℚ)) (RatInterval.point_contains (191/100:ℚ))
  have exactUpper : ((minor310Cell7Weight12Data.range (RatInterval.point (6543/25000:ℚ)) (RatInterval.point (6543/25000:ℚ)) (RatInterval.point (191/100:ℚ))).hi:ℝ)≤
      (((8046527/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell7Weight13First (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(1393/25000 : ℝ)^p) (6543/25000 : ℝ) := by
  let v0 : ℝ := (1393/25000 : ℝ)
  have h0 : (⟨(1393/25000:ℚ), (1393/25000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1393/25000:ℚ)
  let v2 : ℝ := (6543/25000 : ℝ)
  have h2 : (⟨(6543/25000:ℚ), (6543/25000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (6543/25000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(141/125:ℚ), (283/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(516/125:ℚ), (1033/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(9461987843839/1250000000000:ℚ), (25155802521949/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (75695902750712,75892088802763)) (right:=powerIntervalFromScaled (209/100:ℚ) (100326943837399,100623210087796)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(236339757/2000000000000:ℚ), (1195426133/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1393/25000:ℚ) (1181698785,1195426133)) (right:=powerIntervalFromScaled (1393/25000:ℚ) (1181698785,1195426133)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(75697084449497/10000000000000:ℚ), (100624405513929/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(10673288907379/1250000000000:ℚ), (14238353380221/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(150198365717/10000000000000:ℚ), (3020117607/200000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6543/25000:ℚ) (150198365717,151005880350)) (right:=powerIntervalFromScaled (6543/25000:ℚ) (150198365717,151005880350)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(620018853679/10000000000000:ℚ), (623956297607/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(3390494198457/400000000000:ℚ), (113286808188089/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (3390494198457/400000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell7Weight13Second (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((6543/25000 : ℝ)^p+(1393/25000 : ℝ)^p) (191/100 : ℝ)≤0 := by
  let v0 : ℝ := (6543/25000 : ℝ)
  have h0 : (⟨(6543/25000:ℚ), (6543/25000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (6543/25000:ℚ)
  let v2 : ℝ := (1393/25000 : ℝ)
  have h2 : (⟨(1393/25000:ℚ), (1393/25000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1393/25000:ℚ)
  let v4 : ℝ := (191/100 : ℝ)
  have h4 : (⟨(191/100:ℚ), (191/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (191/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(141/125:ℚ), (283/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(516/125:ℚ), (1033/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(150198365717/10000000000000:ℚ), (3020117607/200000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6543/25000:ℚ) (150198365717,151005880350)) (right:=powerIntervalFromScaled (6543/25000:ℚ) (150198365717,151005880350)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(236339757/2000000000000:ℚ), (1195426133/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1393/25000:ℚ) (1181698785,1195426133)) (right:=powerIntervalFromScaled (1393/25000:ℚ) (1181698785,1195426133)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(75690032251/5000000000000:ℚ), (152201306483/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(85378356379/5000000000000:ℚ), (172291878939/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(9461987843839/1250000000000:ℚ), (75892088802763/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (75695902750712,75892088802763)) (right:=powerIntervalFromScaled (191/100:ℚ) (75695902750712,75892088802763)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(312472686554939/10000000000000:ℚ), (313586110933017/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-313415354220259/10000000000000:ℚ), (-78075098669/2500000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-78075098669/2500000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell7Weight13Data : MinorBoxPowers := ⟨⟨(150198365717,151005880350),(150198365717,151005880350)⟩,⟨(75695902750712,75892088802763),(75695902750712,75892088802763)⟩,⟨(1181698785,1195426133),(1181698785,1195426133)⟩,⟨(4561641548983,4574310855878),(4561641548983,4574310855878)⟩,⟨(301001946292731,301251055172317),(302316818748731,302567336274092)⟩⟩

private theorem minor310Cell7Weight13 (p x y z : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(1393/25000:ℚ), (6543/25000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(1393/25000:ℚ), (6543/25000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(1393/25000 : ℝ)^p) : minorWeight p x y z≤(75984739/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(391/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(1393/25000:ℚ), (6543/25000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(1393/25000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell7Weight13First p hp y hy)
  have boundY : minorWeight p (6543/25000 : ℝ) y (1393/25000 : ℝ)≤minorWeight p (6543/25000 : ℝ) (191/100 : ℝ) (1393/25000 : ℝ) := by
    rw [minorWeight_swap p (6543/25000 : ℝ) y,minorWeight_swap p (6543/25000 : ℝ) (191/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(191/100 : ℝ)) (by norm_num : 0≤(6543/25000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell7Weight13Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell7Weight13Data) (by decide +kernel) hp
    (RatInterval.point_contains (6543/25000:ℚ)) (RatInterval.point_contains (191/100:ℚ)) (RatInterval.point_contains (1393/25000:ℚ))
  have exactUpper : ((minor310Cell7Weight13Data.range (RatInterval.point (6543/25000:ℚ)) (RatInterval.point (191/100:ℚ)) (RatInterval.point (1393/25000:ℚ))).hi:ℝ)≤
      (((75984739/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell7Weight14Corner0 : MinorBoxPowers := ⟨⟨(10339161726587,10339602719777),(10339161726587,10339602719777)⟩,⟨(10339161726587,10339602719777),(10339161726587,10339602719777)⟩,⟨(23089736651541,23114457758054),(23089736651541,23114457758054)⟩,⟨(10243472813524,10244346655755),(10243472813524,10244346655755)⟩,⟨(119492606778653,119564655073082),(119610083328556,119682231032209)⟩⟩
private theorem minor310Cell7Weight14Corner0Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (44106033/625000000 : ℝ)≤minorWeight p (6317/6250 : ℝ) (6317/6250 : ℝ) (8167/6250 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight14Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (6317/6250:ℚ))
    (RatInterval.point_contains (6317/6250:ℚ)) (RatInterval.point_contains (8167/6250:ℚ))
  have h0 : (((44106033/625000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight14Corner0.range
    (RatInterval.point (6317/6250:ℚ)) (RatInterval.point (6317/6250:ℚ))
    (RatInterval.point (8167/6250:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight14Corner1 : MinorBoxPowers := ⟨⟨(10339161726587,10339602719777),(10339161726587,10339602719777)⟩,⟨(23089736651541,23114457758054),(23089736651541,23114457758054)⟩,⟨(23089736651541,23114457758054),(23089736651541,23114457758054)⟩,⟨(13686030790053,13701268157505),(13686030790053,13701268157505)⟩,⟨(183616983500480,183746875413623),(183889375599959,184019526488794)⟩⟩
private theorem minor310Cell7Weight14Corner1Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (44106033/625000000 : ℝ)≤minorWeight p (6317/6250 : ℝ) (8167/6250 : ℝ) (8167/6250 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight14Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (6317/6250:ℚ))
    (RatInterval.point_contains (8167/6250:ℚ)) (RatInterval.point_contains (8167/6250:ℚ))
  have h0 : (((44106033/625000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight14Corner1.range
    (RatInterval.point (6317/6250:ℚ)) (RatInterval.point (8167/6250:ℚ))
    (RatInterval.point (8167/6250:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight14Corner2 : MinorBoxPowers := ⟨⟨(23089736651541,23114457758054),(23089736651541,23114457758054)⟩,⟨(10339161726587,10339602719777),(10339161726587,10339602719777)⟩,⟨(23089736651541,23114457758054),(23089736651541,23114457758054)⟩,⟨(13686030790053,13701268157505),(13686030790053,13701268157505)⟩,⟨(183616983500480,183746875413623),(183889375599959,184019526488794)⟩⟩
private theorem minor310Cell7Weight14Corner2Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (44106033/625000000 : ℝ)≤minorWeight p (8167/6250 : ℝ) (6317/6250 : ℝ) (8167/6250 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight14Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (8167/6250:ℚ))
    (RatInterval.point_contains (6317/6250:ℚ)) (RatInterval.point_contains (8167/6250:ℚ))
  have h0 : (((44106033/625000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight14Corner2.range
    (RatInterval.point (8167/6250:ℚ)) (RatInterval.point (6317/6250:ℚ))
    (RatInterval.point (8167/6250:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight14Corner3 : MinorBoxPowers := ⟨⟨(23089736651541,23114457758054),(23089736651541,23114457758054)⟩,⟨(23089736651541,23114457758054),(23089736651541,23114457758054)⟩,⟨(23089736651541,23114457758054),(23089736651541,23114457758054)⟩,⟨(18285540675129,18324716590725),(18285540675129,18324716590725)⟩,⟨(258443467941266,258647774756267),(258908583872940,259113371583307)⟩⟩
private theorem minor310Cell7Weight14Corner3Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (44106033/625000000 : ℝ)≤minorWeight p (8167/6250 : ℝ) (8167/6250 : ℝ) (8167/6250 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight14Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (8167/6250:ℚ))
    (RatInterval.point_contains (8167/6250:ℚ)) (RatInterval.point_contains (8167/6250:ℚ))
  have h0 : (((44106033/625000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight14Corner3.range
    (RatInterval.point (8167/6250:ℚ)) (RatInterval.point (8167/6250:ℚ))
    (RatInterval.point (8167/6250:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell7Weight14 (p x y z : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(6317/6250:ℚ), (8167/6250:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(6317/6250:ℚ), (8167/6250:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(6317/6250:ℚ), (8167/6250:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (44106033/625000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(391/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(6317/6250:ℚ), (8167/6250:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell7Weight14Corner0Sound p hp) (minor310Cell7Weight14Corner1Sound p hp) (minor310Cell7Weight14Corner2Sound p hp) (minor310Cell7Weight14Corner3Sound p hp)


private def minor310Cell7Weight15Corner0 : MinorBoxPowers := ⟨⟨(4350039354531,4354666300929),(4350039354531,4354666300929)⟩,⟨(8238277893310,8240317132742),(8238277893310,8240317132742)⟩,⟨(11999323072906,12002120148676),(11999323072906,12002120148676)⟩,⟨(6901145427489,6910195946740),(6901145427489,6910195946740)⟩,⟨(45344458871764,45361118040008),(45373787630358,45390464705167)⟩⟩
private theorem minor310Cell7Weight15Corner0Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (1371338269/10000000000 : ℝ)≤minorWeight p (7187/9375 : ℝ) (47/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight15Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (7187/9375:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((1371338269/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight15Corner0.range
    (RatInterval.point (7187/9375:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight15Corner1 : MinorBoxPowers := ⟨⟨(4350039354531,4354666300929),(4350039354531,4354666300929)⟩,⟨(11999323072906,12002120148676),(11999323072906,12002120148676)⟩,⟨(11999323072906,12002120148676),(11999323072906,12002120148676)⟩,⟨(7906543935230,7913109211940),(7906543935230,7913109211940)⟩,⟨(57596248962969,57620757870449),(57631146975457,57655679219013)⟩⟩
private theorem minor310Cell7Weight15Corner1Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (1371338269/10000000000 : ℝ)≤minorWeight p (7187/9375 : ℝ) (53/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight15Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (7187/9375:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((1371338269/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight15Corner1.range
    (RatInterval.point (7187/9375:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight15Corner2 : MinorBoxPowers := ⟨⟨(7595868264045,7598536314557),(7595868264045,7598536314557)⟩,⟨(8238277893310,8240317132742),(8238277893310,8240317132742)⟩,⟨(11999323072906,12002120148676),(11999323072906,12002120148676)⟩,⟨(8441464169132,8446519503939),(8441464169132,8446519503939)⟩,⟨(55848250547258,55871597224047),(55873554284053,55896917691201)⟩⟩
private theorem minor310Cell7Weight15Corner2Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (1371338269/10000000000 : ℝ)≤minorWeight p (8587/9375 : ℝ) (47/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight15Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (8587/9375:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((1371338269/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight15Corner2.range
    (RatInterval.point (8587/9375:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight15Corner3 : MinorBoxPowers := ⟨⟨(7595868264045,7598536314557),(7595868264045,7598536314557)⟩,⟨(11999323072906,12002120148676),(11999323072906,12002120148676)⟩,⟨(11999323072906,12002120148676),(11999323072906,12002120148676)⟩,⟨(9671265159122,9672407528035),(9671265159122,9672407528035)⟩,⟨(69103646347967,69136111895476),(69134014078124,69166501276731)⟩⟩
private theorem minor310Cell7Weight15Corner3Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (1371338269/10000000000 : ℝ)≤minorWeight p (8587/9375 : ℝ) (53/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight15Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (8587/9375:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((1371338269/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight15Corner3.range
    (RatInterval.point (8587/9375:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell7Weight15 (p x y z : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(7187/9375:ℚ), (8587/9375:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1371338269/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(391/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell7Weight15Corner0Sound p hp) (minor310Cell7Weight15Corner1Sound p hp) (minor310Cell7Weight15Corner2Sound p hp) (minor310Cell7Weight15Corner3Sound p hp)


private def minor310Cell7Weight16Corner0 : MinorBoxPowers := ⟨⟨(8238277893310,8240317132742),(8238277893310,8240317132742)⟩,⟨(8238277893310,8240317132742),(8238277893310,8240317132742)⟩,⟨(7595868264045,7598536314557),(7595868264045,7598536314557)⟩,⟨(8692835485482,8697139532296),(8692835485482,8697139532296)⟩,⟨(43759303084847,43775001383161),(43779912278407,43795622980844)⟩⟩
private theorem minor310Cell7Weight16Corner0Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (1648899643/10000000000 : ℝ)≤minorWeight p (47/50 : ℝ) (47/50 : ℝ) (8587/9375 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight16Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (47/50:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (8587/9375:ℚ))
  have h0 : (((1648899643/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight16Corner0.range
    (RatInterval.point (47/50:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (8587/9375:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight16Corner1 : MinorBoxPowers := ⟨⟨(8238277893310,8240317132742),(8238277893310,8240317132742)⟩,⟨(11999323072906,12002120148676),(11999323072906,12002120148676)⟩,⟨(7595868264045,7598536314557),(7595868264045,7598536314557)⟩,⟨(9959257692776,9959401365891),(9959257692776,9959401365891)⟩,⟨(55848250547258,55871597224047),(55873554284053,55896917691201)⟩⟩
private theorem minor310Cell7Weight16Corner1Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (1648899643/10000000000 : ℝ)≤minorWeight p (47/50 : ℝ) (53/50 : ℝ) (8587/9375 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight16Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (47/50:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (8587/9375:ℚ))
  have h0 : (((1648899643/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight16Corner1.range
    (RatInterval.point (47/50:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (8587/9375:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight16Corner2 : MinorBoxPowers := ⟨⟨(11999323072906,12002120148676),(11999323072906,12002120148676)⟩,⟨(8238277893310,8240317132742),(8238277893310,8240317132742)⟩,⟨(7595868264045,7598536314557),(7595868264045,7598536314557)⟩,⟨(9959257692776,9959401365891),(9959257692776,9959401365891)⟩,⟨(55848250547258,55871597224047),(55873554284053,55896917691201)⟩⟩
private theorem minor310Cell7Weight16Corner2Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (1648899643/10000000000 : ℝ)≤minorWeight p (53/50 : ℝ) (47/50 : ℝ) (8587/9375 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight16Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (53/50:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (8587/9375:ℚ))
  have h0 : (((1648899643/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight16Corner2.range
    (RatInterval.point (53/50:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (8587/9375:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight16Corner3 : MinorBoxPowers := ⟨⟨(11999323072906,12002120148676),(11999323072906,12002120148676)⟩,⟨(11999323072906,12002120148676),(11999323072906,12002120148676)⟩,⟨(7595868264045,7598536314557),(7595868264045,7598536314557)⟩,⟨(11404861931738,11410179561871),(11404861931738,11410179561871)⟩,⟨(69103646347967,69136111895476),(69134014078124,69166501276731)⟩⟩
private theorem minor310Cell7Weight16Corner3Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (1648899643/10000000000 : ℝ)≤minorWeight p (53/50 : ℝ) (53/50 : ℝ) (8587/9375 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight16Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (53/50:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (8587/9375:ℚ))
  have h0 : (((1648899643/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight16Corner3.range
    (RatInterval.point (53/50:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (8587/9375:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell7Weight16 (p x y z : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(7187/9375:ℚ), (8587/9375:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1648899643/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(391/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(7187/9375:ℚ), (8587/9375:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell7Weight16Corner0Sound p hp) (minor310Cell7Weight16Corner1Sound p hp) (minor310Cell7Weight16Corner2Sound p hp) (minor310Cell7Weight16Corner3Sound p hp)


private theorem minor310Cell7Weight17First (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(451/18750:ℚ), (5501/18750:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(47/25 : ℝ)^p) (5501/18750 : ℝ) := by
  let v0 : ℝ := (47/25 : ℝ)
  have h0 : (⟨(47/25:ℚ), (47/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47/25:ℚ)
  let v2 : ℝ := (5501/18750 : ℝ)
  have h2 : (⟨(5501/18750:ℚ), (5501/18750:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5501/18750:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(141/125:ℚ), (283/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(516/125:ℚ), (1033/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(21270659/2500000000000:ℚ), (215850712419/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (451/18750:ℚ) (85082636,86360719)) (right:=powerIntervalFromScaled (5501/18750:ℚ) (214794545103,215850712419)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(9004835125791/1250000000000:ℚ), (18055203701513/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (72038681006328,72220814806052)) (right:=powerIntervalFromScaled (47/25:ℚ) (72038681006328,72220814806052)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(18009691522241/2500000000000:ℚ), (72436665518471/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(81259728148351/10000000000000:ℚ), (8199830536691/1000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(214794545103/10000000000000:ℚ), (215850712419/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5501/18750:ℚ) (214794545103,215850712419)) (right:=powerIntervalFromScaled (5501/18750:ℚ) (214794545103,215850712419)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(177334376437/2000000000000:ℚ), (222973785929/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(16073566600927/2000000000000:ℚ), (3244465339389/400000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (16073566600927/2000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell7Weight17Second (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((5501/18750 : ℝ)^p+(47/25 : ℝ)^p) (5501/18750 : ℝ) := by
  let v0 : ℝ := (5501/18750 : ℝ)
  have h0 : (⟨(5501/18750:ℚ), (5501/18750:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5501/18750:ℚ)
  let v2 : ℝ := (47/25 : ℝ)
  have h2 : (⟨(47/25:ℚ), (47/25:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47/25:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(141/125:ℚ), (283/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(516/125:ℚ), (1033/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(214794545103/10000000000000:ℚ), (215850712419/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5501/18750:ℚ) (214794545103,215850712419)) (right:=powerIntervalFromScaled (5501/18750:ℚ) (214794545103,215850712419)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(9004835125791/1250000000000:ℚ), (18055203701513/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (72038681006328,72220814806052)) (right:=powerIntervalFromScaled (47/25:ℚ) (72038681006328,72220814806052)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(72253475551431/10000000000000:ℚ), (72436665518471/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(40750960211007/5000000000000:ℚ), (8199830536691/1000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(177334376437/2000000000000:ℚ), (222973785929/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(40305012639149/5000000000000:ℚ), (3244465339389/400000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (40305012639149/5000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell7Weight17Data : MinorBoxPowers := ⟨⟨(214794545103,215850712419),(214794545103,215850712419)⟩,⟨(214794545103,215850712419),(214794545103,215850712419)⟩,⟨(72038681006328,72220814806052),(72038681006328,72220814806052)⟩,⟨(622708801553,628847706373),(622708801553,628847706373)⟩,⟨(278812632171129,279038185046066),(280004771104039,280231578918948)⟩⟩

private theorem minor310Cell7Weight17 (p x y z : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(451/18750:ℚ), (5501/18750:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(451/18750:ℚ), (5501/18750:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(47/25 : ℝ)^p) : minorWeight p x y z≤(5638623/2500000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(391/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(451/18750:ℚ), (5501/18750:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(451/18750:ℚ), (5501/18750:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(47/25 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell7Weight17First p hp y hy)
  have boundY : minorWeight p (5501/18750 : ℝ) y (47/25 : ℝ)≤minorWeight p (5501/18750 : ℝ) (5501/18750 : ℝ) (47/25 : ℝ) := by
    rw [minorWeight_swap p (5501/18750 : ℝ) y,minorWeight_swap p (5501/18750 : ℝ) (5501/18750 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(5501/18750 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell7Weight17Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell7Weight17Data) (by decide +kernel) hp
    (RatInterval.point_contains (5501/18750:ℚ)) (RatInterval.point_contains (5501/18750:ℚ)) (RatInterval.point_contains (47/25:ℚ))
  have exactUpper : ((minor310Cell7Weight17Data.range (RatInterval.point (5501/18750:ℚ)) (RatInterval.point (5501/18750:ℚ)) (RatInterval.point (47/25:ℚ))).hi:ℝ)≤
      (((5638623/2500000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell7Weight18First (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(451/18750 : ℝ)^p) (5501/18750 : ℝ) := by
  let v0 : ℝ := (451/18750 : ℝ)
  have h0 : (⟨(451/18750:ℚ), (451/18750:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (451/18750:ℚ)
  let v2 : ℝ := (5501/18750 : ℝ)
  have h2 : (⟨(5501/18750:ℚ), (5501/18750:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5501/18750:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(141/125:ℚ), (283/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(516/125:ℚ), (1033/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(9004835125791/1250000000000:ℚ), (105216515849897/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (72038681006328,72220814806052)) (right:=powerIntervalFromScaled (53/25:ℚ) (104900745106831,105216515849897)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(21270659/2500000000000:ℚ), (86360719/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (451/18750:ℚ) (85082636,86360719)) (right:=powerIntervalFromScaled (451/18750:ℚ) (85082636,86360719)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(18009691522241/2500000000000:ℚ), (13152075276327/1250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(81259728148351/10000000000000:ℚ), (59552596851209/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(214794545103/10000000000000:ℚ), (215850712419/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5501/18750:ℚ) (214794545103,215850712419)) (right:=powerIntervalFromScaled (5501/18750:ℚ) (214794545103,215850712419)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(177334376437/2000000000000:ℚ), (222973785929/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(16073566600927/2000000000000:ℚ), (118218521820233/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (16073566600927/2000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell7Weight18Second (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((5501/18750 : ℝ)^p+(451/18750 : ℝ)^p) (47/25 : ℝ)≤0 := by
  let v0 : ℝ := (5501/18750 : ℝ)
  have h0 : (⟨(5501/18750:ℚ), (5501/18750:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5501/18750:ℚ)
  let v2 : ℝ := (451/18750 : ℝ)
  have h2 : (⟨(451/18750:ℚ), (451/18750:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (451/18750:ℚ)
  let v4 : ℝ := (47/25 : ℝ)
  have h4 : (⟨(47/25:ℚ), (47/25:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47/25:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(141/125:ℚ), (283/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(516/125:ℚ), (1033/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(214794545103/10000000000000:ℚ), (215850712419/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5501/18750:ℚ) (214794545103,215850712419)) (right:=powerIntervalFromScaled (5501/18750:ℚ) (214794545103,215850712419)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(21270659/2500000000000:ℚ), (86360719/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (451/18750:ℚ) (85082636,86360719)) (right:=powerIntervalFromScaled (451/18750:ℚ) (85082636,86360719)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(214879627739/10000000000000:ℚ), (107968536569/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(242384220089/10000000000000:ℚ), (244440766793/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(9004835125791/1250000000000:ℚ), (18055203701513/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (72038681006328,72220814806052)) (right:=powerIntervalFromScaled (47/25:ℚ) (72038681006328,72220814806052)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(297375675194121/10000000000000:ℚ), (298416406778607/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-149087011279259/5000000000000:ℚ), (-4642675537927/156250000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-4642675537927/156250000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell7Weight18Data : MinorBoxPowers := ⟨⟨(214794545103,215850712419),(214794545103,215850712419)⟩,⟨(72038681006328,72220814806052),(72038681006328,72220814806052)⟩,⟨(85082636,86360719),(85082636,86360719)⟩,⟨(5099049024355,5111199052138),(5099049024355,5111199052138)⟩,⟨(277425983933637,277650078672889),(278608904250461,278834242789136)⟩⟩

private theorem minor310Cell7Weight18 (p x y z : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(451/18750:ℚ), (5501/18750:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(451/18750:ℚ), (5501/18750:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(451/18750 : ℝ)^p) : minorWeight p x y z≤(92118247/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(391/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(451/18750:ℚ), (5501/18750:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(451/18750 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell7Weight18First p hp y hy)
  have boundY : minorWeight p (5501/18750 : ℝ) y (451/18750 : ℝ)≤minorWeight p (5501/18750 : ℝ) (47/25 : ℝ) (451/18750 : ℝ) := by
    rw [minorWeight_swap p (5501/18750 : ℝ) y,minorWeight_swap p (5501/18750 : ℝ) (47/25 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(47/25 : ℝ)) (by norm_num : 0≤(5501/18750 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell7Weight18Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell7Weight18Data) (by decide +kernel) hp
    (RatInterval.point_contains (5501/18750:ℚ)) (RatInterval.point_contains (47/25:ℚ)) (RatInterval.point_contains (451/18750:ℚ))
  have exactUpper : ((minor310Cell7Weight18Data.range (RatInterval.point (5501/18750:ℚ)) (RatInterval.point (47/25:ℚ)) (RatInterval.point (451/18750:ℚ))).hi:ℝ)≤
      (((92118247/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell7Weight19Corner0 : MinorBoxPowers := ⟨⟨(8916707527237,8918013337733),(8916707527237,8918013337733)⟩,⟨(8916707527237,8918013337733),(8916707527237,8918013337733)⟩,⟨(25768413630786,25799623644093),(25768413630786,25799623644093)⟩,⟨(9204597475118,9207293613809),(9204597475118,9207293613809)⟩,⟨(118731012268002,118802416779990),(118885807376832,118957342642517)⟩⟩
private theorem minor310Cell7Weight19Corner0Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (101601/1600000 : ℝ)≤minorWeight p (9038/9375 : ℝ) (9038/9375 : ℝ) (12688/9375 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight19Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (9038/9375:ℚ))
    (RatInterval.point_contains (9038/9375:ℚ)) (RatInterval.point_contains (12688/9375:ℚ))
  have h0 : (((101601/1600000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight19Corner0.range
    (RatInterval.point (9038/9375:ℚ)) (RatInterval.point (9038/9375:ℚ))
    (RatInterval.point (12688/9375:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight19Corner1 : MinorBoxPowers := ⟨⟨(8916707527237,8918013337733),(8916707527237,8918013337733)⟩,⟨(25768413630786,25799623644093),(25768413630786,25799623644093)⟩,⟨(25768413630786,25799623644093),(25768413630786,25799623644093)⟩,⟨(13499257831384,13513628763074),(13499257831384,13513628763074)⟩,⟨(205602446414299,205753545021622),(205966752492548,206118207495954)⟩⟩
private theorem minor310Cell7Weight19Corner1Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (101601/1600000 : ℝ)≤minorWeight p (9038/9375 : ℝ) (12688/9375 : ℝ) (12688/9375 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight19Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (9038/9375:ℚ))
    (RatInterval.point_contains (12688/9375:ℚ)) (RatInterval.point_contains (12688/9375:ℚ))
  have h0 : (((101601/1600000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight19Corner1.range
    (RatInterval.point (9038/9375:ℚ)) (RatInterval.point (12688/9375:ℚ))
    (RatInterval.point (12688/9375:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight19Corner2 : MinorBoxPowers := ⟨⟨(25768413630786,25799623644093),(25768413630786,25799623644093)⟩,⟨(8916707527237,8918013337733),(8916707527237,8918013337733)⟩,⟨(25768413630786,25799623644093),(25768413630786,25799623644093)⟩,⟨(13499257831384,13513628763074),(13499257831384,13513628763074)⟩,⟨(205602446414299,205753545021622),(205966752492548,206118207495954)⟩⟩
private theorem minor310Cell7Weight19Corner2Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (101601/1600000 : ℝ)≤minorWeight p (12688/9375 : ℝ) (9038/9375 : ℝ) (12688/9375 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight19Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (12688/9375:ℚ))
    (RatInterval.point_contains (9038/9375:ℚ)) (RatInterval.point_contains (12688/9375:ℚ))
  have h0 : (((101601/1600000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight19Corner2.range
    (RatInterval.point (12688/9375:ℚ)) (RatInterval.point (9038/9375:ℚ))
    (RatInterval.point (12688/9375:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight19Corner3 : MinorBoxPowers := ⟨⟨(25768413630786,25799623644093),(25768413630786,25799623644093)⟩,⟨(25768413630786,25799623644093),(25768413630786,25799623644093)⟩,⟨(25768413630786,25799623644093),(25768413630786,25799623644093)⟩,⟨(19791913850225,19839885757064),(19791913850225,19839885757064)⟩,⟨(310787549126524,311047174581204),(311420306707845,311680614791880)⟩⟩
private theorem minor310Cell7Weight19Corner3Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (101601/1600000 : ℝ)≤minorWeight p (12688/9375 : ℝ) (12688/9375 : ℝ) (12688/9375 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight19Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (12688/9375:ℚ))
    (RatInterval.point_contains (12688/9375:ℚ)) (RatInterval.point_contains (12688/9375:ℚ))
  have h0 : (((101601/1600000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight19Corner3.range
    (RatInterval.point (12688/9375:ℚ)) (RatInterval.point (12688/9375:ℚ))
    (RatInterval.point (12688/9375:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell7Weight19 (p x y z : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(9038/9375:ℚ), (12688/9375:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(9038/9375:ℚ), (12688/9375:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(9038/9375:ℚ), (12688/9375:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (101601/1600000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(391/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(9038/9375:ℚ), (12688/9375:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell7Weight19Corner0Sound p hp) (minor310Cell7Weight19Corner1Sound p hp) (minor310Cell7Weight19Corner2Sound p hp) (minor310Cell7Weight19Corner3Sound p hp)


private def minor310Cell7Weight20Corner0 : MinorBoxPowers := ⟨⟨(4060646162013,4065322708365),(4060646162013,4065322708365)⟩,⟨(7833501067387,7835944295600),(7833501067387,7835944295600)⟩,⟨(12538502653019,12542130348940),(12538502653019,12542130348940)⟩,⟨(6610081749886,6619758442967),(6610081749886,6619758442967)⟩,⟨(44865202325619,44881569541202),(44898368769337,44914756149258)⟩⟩
private theorem minor310Cell7Weight20Corner0Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (162212429/1250000000 : ℝ)≤minorWeight p (28123/37500 : ℝ) (37/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight20Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (28123/37500:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((162212429/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight20Corner0.range
    (RatInterval.point (28123/37500:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight20Corner1 : MinorBoxPowers := ⟨⟨(4060646162013,4065322708365),(4060646162013,4065322708365)⟩,⟨(12538502653019,12542130348940),(12538502653019,12542130348940)⟩,⟨(12538502653019,12542130348940),(12538502653019,12542130348940)⟩,⟨(7835897938052,7842653277375),(7835897938052,7842653277375)⟩,⟨(60315117439443,60341459600244),(60356625431839,60382995814711)⟩⟩
private theorem minor310Cell7Weight20Corner1Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (162212429/1250000000 : ℝ)≤minorWeight p (28123/37500 : ℝ) (43/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight20Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (28123/37500:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((162212429/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight20Corner1.range
    (RatInterval.point (28123/37500:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight20Corner2 : MinorBoxPowers := ⟨⟨(8037212931651,8039456096336),(8037212931651,8039456096336)⟩,⟨(7833501067387,7835944295600),(7833501067387,7835944295600)⟩,⟨(12538502653019,12542130348940),(12538502653019,12542130348940)⟩,⟨(8460084006228,8465084585709),(8460084006228,8465084585709)⟩,⟨(57803045884430,57827693150606),(57831473338491,57856139638300)⟩⟩
private theorem minor310Cell7Weight20Corner2Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (162212429/1250000000 : ℝ)≤minorWeight p (34973/37500 : ℝ) (37/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight20Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (34973/37500:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((162212429/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight20Corner2.range
    (RatInterval.point (34973/37500:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight20Corner3 : MinorBoxPowers := ⟨⟨(8037212931651,8039456096336),(8037212931651,8039456096336)⟩,⟨(12538502653019,12542130348940),(12538502653019,12542130348940)⟩,⟨(12538502653019,12542130348940),(12538502653019,12542130348940)⟩,⟨(10028874005196,10028976543491),(10028874005196,10028976543491)⟩,⟨(74779742685129,74816309974729),(74815788766144,74852382447396)⟩⟩
private theorem minor310Cell7Weight20Corner3Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (162212429/1250000000 : ℝ)≤minorWeight p (34973/37500 : ℝ) (43/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight20Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (34973/37500:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((162212429/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight20Corner3.range
    (RatInterval.point (34973/37500:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell7Weight20 (p x y z : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(28123/37500:ℚ), (34973/37500:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (162212429/1250000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(391/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell7Weight20Corner0Sound p hp) (minor310Cell7Weight20Corner1Sound p hp) (minor310Cell7Weight20Corner2Sound p hp) (minor310Cell7Weight20Corner3Sound p hp)


private def minor310Cell7Weight21Corner0 : MinorBoxPowers := ⟨⟨(7833501067387,7835944295600),(7833501067387,7835944295600)⟩,⟨(7833501067387,7835944295600),(7833501067387,7835944295600)⟩,⟨(8037212931651,8039456096336),(8037212931651,8039456096336)⟩,⟨(8381946469396,8387175855732),(8381946469396,8387175855732)⟩,⟨(42640472491152,42655500966820),(42662024905174,42677066217034)⟩⟩
private theorem minor310Cell7Weight21Corner0Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (1572721657/10000000000 : ℝ)≤minorWeight p (37/40 : ℝ) (37/40 : ℝ) (34973/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight21Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (37/40:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (34973/37500:ℚ))
  have h0 : (((1572721657/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight21Corner0.range
    (RatInterval.point (37/40:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (34973/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight21Corner1 : MinorBoxPowers := ⟨⟨(7833501067387,7835944295600),(7833501067387,7835944295600)⟩,⟨(12538502653019,12542130348940),(12538502653019,12542130348940)⟩,⟨(8037212931651,8039456096336),(8037212931651,8039456096336)⟩,⟨(9936348677917,9936572879447),(9936348677917,9936572879447)⟩,⟨(57803045884430,57827693150606),(57831473338491,57856139638300)⟩⟩
private theorem minor310Cell7Weight21Corner1Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (1572721657/10000000000 : ℝ)≤minorWeight p (37/40 : ℝ) (43/40 : ℝ) (34973/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight21Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (37/40:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (34973/37500:ℚ))
  have h0 : (((1572721657/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight21Corner1.range
    (RatInterval.point (37/40:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (34973/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight21Corner2 : MinorBoxPowers := ⟨⟨(12538502653019,12542130348940),(12538502653019,12542130348940)⟩,⟨(7833501067387,7835944295600),(7833501067387,7835944295600)⟩,⟨(8037212931651,8039456096336),(8037212931651,8039456096336)⟩,⟨(9936348677917,9936572879447),(9936348677917,9936572879447)⟩,⟨(57803045884430,57827693150606),(57831473338491,57856139638300)⟩⟩
private theorem minor310Cell7Weight21Corner2Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (1572721657/10000000000 : ℝ)≤minorWeight p (43/40 : ℝ) (37/40 : ℝ) (34973/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight21Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (43/40:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (34973/37500:ℚ))
  have h0 : (((1572721657/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight21Corner2.range
    (RatInterval.point (43/40:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (34973/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight21Corner3 : MinorBoxPowers := ⟨⟨(12538502653019,12542130348940),(12538502653019,12542130348940)⟩,⟨(12538502653019,12542130348940),(12538502653019,12542130348940)⟩,⟨(8037212931651,8039456096336),(8037212931651,8039456096336)⟩,⟨(11772196301459,11779009256340),(11772196301459,11779009256340)⟩,⟨(74779742685129,74816309974729),(74815788766144,74852382447396)⟩⟩
private theorem minor310Cell7Weight21Corner3Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (1572721657/10000000000 : ℝ)≤minorWeight p (43/40 : ℝ) (43/40 : ℝ) (34973/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight21Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (43/40:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (34973/37500:ℚ))
  have h0 : (((1572721657/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight21Corner3.range
    (RatInterval.point (43/40:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (34973/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell7Weight21 (p x y z : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(28123/37500:ℚ), (34973/37500:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1572721657/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(391/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(28123/37500:ℚ), (34973/37500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell7Weight21Corner0Sound p hp) (minor310Cell7Weight21Corner1Sound p hp) (minor310Cell7Weight21Corner2Sound p hp) (minor310Cell7Weight21Corner3Sound p hp)


private theorem minor310Cell7Weight22First (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (24379/75000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(37/20 : ℝ)^p) (24379/75000 : ℝ) := by
  let v0 : ℝ := (37/20 : ℝ)
  have h0 : (⟨(37/20:ℚ), (37/20:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37/20:ℚ)
  let v2 : ℝ := (24379/75000 : ℝ)
  have h2 : (⟨(24379/75000:ℚ), (24379/75000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (24379/75000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(141/125:ℚ), (283/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(516/125:ℚ), (1033/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (297436364231/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (24379/75000:ℚ) (296102369168,297436364231)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(17125890982129/2500000000000:ℚ), (17168085284251/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (68503563928516,68672341137004)) (right:=powerIntervalFromScaled (37/20:ℚ) (68503563928516,68672341137004)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(17125890982129/2500000000000:ℚ), (13793955500247/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(38636010055683/5000000000000:ℚ), (78073788131399/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(18506398073/625000000000:ℚ), (297436364231/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (24379/75000:ℚ) (296102369168,297436364231)) (right:=powerIntervalFromScaled (24379/75000:ℚ) (296102369168,297436364231)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(48892423197/400000000000:ℚ), (1229007057003/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(76043013054363/10000000000000:ℚ), (38425738775737/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (76043013054363/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell7Weight22Second (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((24379/75000 : ℝ)^p+(37/20 : ℝ)^p) (24379/75000 : ℝ) := by
  let v0 : ℝ := (24379/75000 : ℝ)
  have h0 : (⟨(24379/75000:ℚ), (24379/75000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (24379/75000:ℚ)
  let v2 : ℝ := (37/20 : ℝ)
  have h2 : (⟨(37/20:ℚ), (37/20:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37/20:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(141/125:ℚ), (283/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(516/125:ℚ), (1033/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(18506398073/625000000000:ℚ), (297436364231/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (24379/75000:ℚ) (296102369168,297436364231)) (right:=powerIntervalFromScaled (24379/75000:ℚ) (296102369168,297436364231)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(17125890982129/2500000000000:ℚ), (17168085284251/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (68503563928516,68672341137004)) (right:=powerIntervalFromScaled (37/20:ℚ) (68503563928516,68672341137004)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(17199916574421/2500000000000:ℚ), (13793955500247/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(77606023583787/10000000000000:ℚ), (78073788131399/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(48892423197/400000000000:ℚ), (1229007057003/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(1193390883231/156250000000:ℚ), (38425738775737/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (1193390883231/156250000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell7Weight22Data : MinorBoxPowers := ⟨⟨(296102369168,297436364231),(296102369168,297436364231)⟩,⟨(296102369168,297436364231),(296102369168,297436364231)⟩,⟨(68503563928516,68672341137004),(68503563928516,68672341137004)⟩,⟨(785353653919,792445916249),(785353653919,792445916249)⟩,⟨(257357051619095,257560235954076),(258430954129547,258635248009006)⟩⟩

private theorem minor310Cell7Weight22 (p x y z : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (24379/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (24379/75000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(37/20 : ℝ)^p) : minorWeight p x y z≤(30791693/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(391/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (24379/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (24379/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(37/20 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell7Weight22First p hp y hy)
  have boundY : minorWeight p (24379/75000 : ℝ) y (37/20 : ℝ)≤minorWeight p (24379/75000 : ℝ) (24379/75000 : ℝ) (37/20 : ℝ) := by
    rw [minorWeight_swap p (24379/75000 : ℝ) y,minorWeight_swap p (24379/75000 : ℝ) (24379/75000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(24379/75000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell7Weight22Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell7Weight22Data) (by decide +kernel) hp
    (RatInterval.point_contains (24379/75000:ℚ)) (RatInterval.point_contains (24379/75000:ℚ)) (RatInterval.point_contains (37/20:ℚ))
  have exactUpper : ((minor310Cell7Weight22Data.range (RatInterval.point (24379/75000:ℚ)) (RatInterval.point (24379/75000:ℚ)) (RatInterval.point (37/20:ℚ))).hi:ℝ)≤
      (((30791693/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell7Weight23First (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (24379/75000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (24379/75000 : ℝ)
  have h2 : (⟨(24379/75000:ℚ), (24379/75000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (24379/75000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(141/125:ℚ), (283/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(516/125:ℚ), (1033/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(17125890982129/2500000000000:ℚ), (109950512101501/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (68503563928516,68672341137004)) (right:=powerIntervalFromScaled (43/20:ℚ) (109614372647032,109950512101501)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(17125890982129/2500000000000:ℚ), (109950512101503/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(38636010055683/5000000000000:ℚ), (62231989849451/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(18506398073/625000000000:ℚ), (297436364231/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (24379/75000:ℚ) (296102369168,297436364231)) (right:=powerIntervalFromScaled (24379/75000:ℚ) (296102369168,297436364231)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(48892423197/400000000000:ℚ), (1229007057003/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(76043013054363/10000000000000:ℚ), (123241669118977/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (76043013054363/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell7Weight23Second (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((24379/75000 : ℝ)^p+(0 : ℝ)^p) (37/20 : ℝ)≤0 := by
  let v0 : ℝ := (24379/75000 : ℝ)
  have h0 : (⟨(24379/75000:ℚ), (24379/75000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (24379/75000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (37/20 : ℝ)
  have h4 : (⟨(37/20:ℚ), (37/20:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37/20:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(141/125:ℚ), (283/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(516/125:ℚ), (1033/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(18506398073/625000000000:ℚ), (297436364231/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (24379/75000:ℚ) (296102369168,297436364231)) (right:=powerIntervalFromScaled (24379/75000:ℚ) (296102369168,297436364231)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(18506398073/625000000000:ℚ), (297436364233/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(334003472421/10000000000000:ℚ), (42087245539/1250000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(17125890982129/2500000000000:ℚ), (17168085284251/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (68503563928516,68672341137004)) (right:=powerIntervalFromScaled (37/20:ℚ) (68503563928516,68672341137004)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(141391355948457/5000000000000:ℚ), (283754113578101/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-3542751376321/125000000000:ℚ), (-141223006966301/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-141223006966301/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell7Weight23Data : MinorBoxPowers := ⟨⟨(296102369168,297436364231),(296102369168,297436364231)⟩,⟨(68503563928516,68672341137004),(68503563928516,68672341137004)⟩,⟨(0,2),(0,2)⟩,⟨(5623038161099,5634488871646),(5623038161099,5634488871646)⟩,⟨(255506584827687,255707859840230),(256569019678330,256771390520347)⟩⟩

private theorem minor310Cell7Weight23 (p x y z : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (24379/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (24379/75000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(220522257/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(391/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (24379/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell7Weight23First p hp y hy)
  have boundY : minorWeight p (24379/75000 : ℝ) y (0 : ℝ)≤minorWeight p (24379/75000 : ℝ) (37/20 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (24379/75000 : ℝ) y,minorWeight_swap p (24379/75000 : ℝ) (37/20 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(37/20 : ℝ)) (by norm_num : 0≤(24379/75000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell7Weight23Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell7Weight23Data) (by decide +kernel) hp
    (RatInterval.point_contains (24379/75000:ℚ)) (RatInterval.point_contains (37/20:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell7Weight23Data.range (RatInterval.point (24379/75000:ℚ)) (RatInterval.point (37/20:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((220522257/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private def minor310Cell7Weight24Corner0 : MinorBoxPowers := ⟨⟨(7633332695080,7635965923189),(7633332695080,7635965923189)⟩,⟨(7633332695080,7635965923189),(7633332695080,7635965923189)⟩,⟨(28651030433528,28689621871493),(28651030433528,28689621871493)⟩,⟨(8226567916014,8232244641269),(8226567916014,8232244641269)⟩,⟨(120179852746470,120252482989329),(120381585303566,120454386551886)⟩⟩
private theorem minor310Cell7Weight24Corner0Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (285189553/5000000000 : ℝ)≤minorWeight p (17201/18750 : ℝ) (17201/18750 : ℝ) (26251/18750 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight24Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (17201/18750:ℚ))
    (RatInterval.point_contains (17201/18750:ℚ)) (RatInterval.point_contains (26251/18750:ℚ))
  have h0 : (((285189553/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight24Corner0.range
    (RatInterval.point (17201/18750:ℚ)) (RatInterval.point (17201/18750:ℚ))
    (RatInterval.point (26251/18750:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight24Corner1 : MinorBoxPowers := ⟨⟨(7633332695080,7635965923189),(7633332695080,7635965923189)⟩,⟨(28651030433528,28689621871493),(28651030433528,28689621871493)⟩,⟨(28651030433528,28689621871493),(28651030433528,28689621871493)⟩,⟨(13262036540542,13275320296401),(13262036540542,13275320296401)⟩,⟨(231855945162831,232033112950881),(232335013441526,232512663915982)⟩⟩
private theorem minor310Cell7Weight24Corner1Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (285189553/5000000000 : ℝ)≤minorWeight p (17201/18750 : ℝ) (26251/18750 : ℝ) (26251/18750 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight24Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (17201/18750:ℚ))
    (RatInterval.point_contains (26251/18750:ℚ)) (RatInterval.point_contains (26251/18750:ℚ))
  have h0 : (((285189553/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight24Corner1.range
    (RatInterval.point (17201/18750:ℚ)) (RatInterval.point (26251/18750:ℚ))
    (RatInterval.point (26251/18750:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight24Corner2 : MinorBoxPowers := ⟨⟨(28651030433528,28689621871493),(28651030433528,28689621871493)⟩,⟨(7633332695080,7635965923189),(7633332695080,7635965923189)⟩,⟨(28651030433528,28689621871493),(28651030433528,28689621871493)⟩,⟨(13262036540542,13275320296401),(13262036540542,13275320296401)⟩,⟨(231855945162831,232033112950881),(232335013441526,232512663915982)⟩⟩
private theorem minor310Cell7Weight24Corner2Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (285189553/5000000000 : ℝ)≤minorWeight p (26251/18750 : ℝ) (17201/18750 : ℝ) (26251/18750 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight24Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (26251/18750:ℚ))
    (RatInterval.point_contains (17201/18750:ℚ)) (RatInterval.point_contains (26251/18750:ℚ))
  have h0 : (((285189553/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight24Corner2.range
    (RatInterval.point (26251/18750:ℚ)) (RatInterval.point (17201/18750:ℚ))
    (RatInterval.point (26251/18750:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight24Corner3 : MinorBoxPowers := ⟨⟨(28651030433528,28689621871493),(28651030433528,28689621871493)⟩,⟨(28651030433528,28689621871493),(28651030433528,28689621871493)⟩,⟨(28651030433528,28689621871493),(28651030433528,28689621871493)⟩,⟨(21364964340469,21422558079040),(21364964340469,21422558079040)⟩,⟨(371403550410961,371729907030490),(372244527732778,372571828086342)⟩⟩
private theorem minor310Cell7Weight24Corner3Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (285189553/5000000000 : ℝ)≤minorWeight p (26251/18750 : ℝ) (26251/18750 : ℝ) (26251/18750 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight24Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (26251/18750:ℚ))
    (RatInterval.point_contains (26251/18750:ℚ)) (RatInterval.point_contains (26251/18750:ℚ))
  have h0 : (((285189553/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight24Corner3.range
    (RatInterval.point (26251/18750:ℚ)) (RatInterval.point (26251/18750:ℚ))
    (RatInterval.point (26251/18750:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell7Weight24 (p x y z : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(17201/18750:ℚ), (26251/18750:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17201/18750:ℚ), (26251/18750:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(17201/18750:ℚ), (26251/18750:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (285189553/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(391/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(17201/18750:ℚ), (26251/18750:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell7Weight24Corner0Sound p hp) (minor310Cell7Weight24Corner1Sound p hp) (minor310Cell7Weight24Corner2Sound p hp) (minor310Cell7Weight24Corner3Sound p hp)


private def minor310Cell7Weight25Corner0 : MinorBoxPowers := ⟨⟨(3784644910058,3789344231288),(3784644910058,3789344231288)⟩,⟨(7442479391613,7445287542413),(7442479391613,7445287542413)⟩,⟨(13093932131578,13098446529241),(13093932131578,13098446529241)⟩,⟨(6325870760143,6336115275476),(6325870760143,6336115275476)⟩,⟨(44521414263176,44537572816483),(44558398797583,44574579767770)⟩⟩
private theorem minor310Cell7Weight25Corner0Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (1225412329/10000000000 : ℝ)≤minorWeight p (4583/6250 : ℝ) (91/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight25Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (4583/6250:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((1225412329/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight25Corner0.range
    (RatInterval.point (4583/6250:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight25Corner1 : MinorBoxPowers := ⟨⟨(3784644910058,3789344231288),(3784644910058,3789344231288)⟩,⟨(13093932131578,13098446529241),(13093932131578,13098446529241)⟩,⟨(13093932131578,13098446529241),(13093932131578,13098446529241)⟩,⟨(7759830848099,7766788324507),(7759830848099,7766788324507)⟩,⟨(63247173224716,63275525755145),(63295857111283,63324243305197)⟩⟩
private theorem minor310Cell7Weight25Corner1Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (1225412329/10000000000 : ℝ)≤minorWeight p (4583/6250 : ℝ) (109/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight25Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (4583/6250:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((1225412329/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight25Corner1.range
    (RatInterval.point (4583/6250:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight25Corner2 : MinorBoxPowers := ⟨⟨(8495697583335,8497466621905),(8495697583335,8497466621905)⟩,⟨(7442479391613,7445287542413),(7442479391613,7445287542413)⟩,⟨(13093932131578,13098446529241),(13093932131578,13098446529241)⟩,⟨(8473156711703,8478118762012),(8473156711703,8478118762012)⟩,⟨(59948467666427,59974560837295),(59980015828959,60006130402625)⟩⟩
private theorem minor310Cell7Weight25Corner2Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (1225412329/10000000000 : ℝ)≤minorWeight p (5933/6250 : ℝ) (91/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight25Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (5933/6250:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((1225412329/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight25Corner2.range
    (RatInterval.point (5933/6250:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight25Corner3 : MinorBoxPowers := ⟨⟨(8495697583335,8497466621905),(8495697583335,8497466621905)⟩,⟨(13093932131578,13098446529241),(13093932131578,13098446529241)⟩,⟨(13093932131578,13098446529241),(13093932131578,13098446529241)⟩,⟨(10392448835239,10393867552043),(10392448835239,10393867552043)⟩,⟨(80830184120637,80871238949510),(80872472507459,80913559098653)⟩⟩
private theorem minor310Cell7Weight25Corner3Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (1225412329/10000000000 : ℝ)≤minorWeight p (5933/6250 : ℝ) (109/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight25Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (5933/6250:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((1225412329/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight25Corner3.range
    (RatInterval.point (5933/6250:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell7Weight25 (p x y z : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(4583/6250:ℚ), (5933/6250:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1225412329/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(391/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell7Weight25Corner0Sound p hp) (minor310Cell7Weight25Corner1Sound p hp) (minor310Cell7Weight25Corner2Sound p hp) (minor310Cell7Weight25Corner3Sound p hp)


private def minor310Cell7Weight26Corner0 : MinorBoxPowers := ⟨⟨(7442479391613,7445287542413),(7442479391613,7445287542413)⟩,⟨(7442479391613,7445287542413),(7442479391613,7445287542413)⟩,⟨(8495697583335,8497466621905),(8495697583335,8497466621905)⟩,⟨(8077365074199,8083461628101),(8077365074199,8083461628101)⟩,⟨(41667021658327,41681473148067),(41689139438346,41703603976880)⟩⟩
private theorem minor310Cell7Weight26Corner0Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (23454863/156250000 : ℝ)≤minorWeight p (91/100 : ℝ) (91/100 : ℝ) (5933/6250 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight26Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (91/100:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (5933/6250:ℚ))
  have h0 : (((23454863/156250000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight26Corner0.range
    (RatInterval.point (91/100:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (5933/6250:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight26Corner1 : MinorBoxPowers := ⟨⟨(7442479391613,7445287542413),(7442479391613,7445287542413)⟩,⟨(13093932131578,13098446529241),(13093932131578,13098446529241)⟩,⟨(8495697583335,8497466621905),(8495697583335,8497466621905)⟩,⟨(9908357133858,9908679477114),(9908357133858,9908679477114)⟩,⟨(59948467666427,59974560837295),(59980015828959,60006130402625)⟩⟩
private theorem minor310Cell7Weight26Corner1Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (23454863/156250000 : ℝ)≤minorWeight p (91/100 : ℝ) (109/100 : ℝ) (5933/6250 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight26Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (91/100:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (5933/6250:ℚ))
  have h0 : (((23454863/156250000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight26Corner1.range
    (RatInterval.point (91/100:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (5933/6250:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight26Corner2 : MinorBoxPowers := ⟨⟨(13093932131578,13098446529241),(13093932131578,13098446529241)⟩,⟨(7442479391613,7445287542413),(7442479391613,7445287542413)⟩,⟨(8495697583335,8497466621905),(8495697583335,8497466621905)⟩,⟨(9908357133858,9908679477114),(9908357133858,9908679477114)⟩,⟨(59948467666427,59974560837295),(59980015828959,60006130402625)⟩⟩
private theorem minor310Cell7Weight26Corner2Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (23454863/156250000 : ℝ)≤minorWeight p (109/100 : ℝ) (91/100 : ℝ) (5933/6250 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight26Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (109/100:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (5933/6250:ℚ))
  have h0 : (((23454863/156250000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight26Corner2.range
    (RatInterval.point (109/100:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (5933/6250:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight26Corner3 : MinorBoxPowers := ⟨⟨(13093932131578,13098446529241),(13093932131578,13098446529241)⟩,⟨(13093932131578,13098446529241),(13093932131578,13098446529241)⟩,⟨(8495697583335,8497466621905),(8495697583335,8497466621905)⟩,⟨(12146025242309,12154401861282),(12146025242309,12154401861282)⟩,⟨(80830184120637,80871238949510),(80872472507459,80913559098653)⟩⟩
private theorem minor310Cell7Weight26Corner3Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (23454863/156250000 : ℝ)≤minorWeight p (109/100 : ℝ) (109/100 : ℝ) (5933/6250 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight26Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (109/100:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (5933/6250:ℚ))
  have h0 : (((23454863/156250000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight26Corner3.range
    (RatInterval.point (109/100:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (5933/6250:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell7Weight26 (p x y z : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(4583/6250:ℚ), (5933/6250:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (23454863/156250000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(391/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(4583/6250:ℚ), (5933/6250:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell7Weight26Corner0Sound p hp) (minor310Cell7Weight26Corner1Sound p hp) (minor310Cell7Weight26Corner2Sound p hp) (minor310Cell7Weight26Corner3Sound p hp)


private theorem minor310Cell7Weight27First (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (4459/12500:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(91/50 : ℝ)^p) (4459/12500 : ℝ) := by
  let v0 : ℝ := (91/50 : ℝ)
  have h0 : (⟨(91/50:ℚ), (91/50:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (91/50:ℚ)
  let v2 : ℝ := (4459/12500 : ℝ)
  have h2 : (⟨(4459/12500:ℚ), (4459/12500:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4459/12500:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(141/125:ℚ), (283/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(516/125:ℚ), (1033/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (198907105309/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (4459/12500:ℚ) (396177313467,397814210618)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(2603534236017/400000000000:ℚ), (32622225955503/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (65088355900425,65244451911006)) (right:=powerIntervalFromScaled (91/50:ℚ) (65088355900425,65244451911006)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(2603534236017/400000000000:ℚ), (8205283265203/1250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(73419665455679/10000000000000:ℚ), (74307045249679/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(396177313467/10000000000000:ℚ), (198907105309/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4459/12500:ℚ) (396177313467,397814210618)) (right:=powerIntervalFromScaled (4459/12500:ℚ) (396177313467,397814210618)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1635419949991/10000000000000:ℚ), (821884159137/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(14355179427481/2000000000000:ℚ), (9083953162461/1250000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (14355179427481/2000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell7Weight27Second (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((4459/12500 : ℝ)^p+(91/50 : ℝ)^p) (4459/12500 : ℝ) := by
  let v0 : ℝ := (4459/12500 : ℝ)
  have h0 : (⟨(4459/12500:ℚ), (4459/12500:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4459/12500:ℚ)
  let v2 : ℝ := (91/50 : ℝ)
  have h2 : (⟨(91/50:ℚ), (91/50:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (91/50:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(141/125:ℚ), (283/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(516/125:ℚ), (1033/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(396177313467/10000000000000:ℚ), (198907105309/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4459/12500:ℚ) (396177313467,397814210618)) (right:=powerIntervalFromScaled (4459/12500:ℚ) (396177313467,397814210618)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(2603534236017/400000000000:ℚ), (32622225955503/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (65088355900425,65244451911006)) (right:=powerIntervalFromScaled (91/50:ℚ) (65088355900425,65244451911006)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(16371133303473/2500000000000:ℚ), (8205283265203/1250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(7386655346527/1000000000000:ℚ), (74307045249679/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(1635419949991/10000000000000:ℚ), (821884159137/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(18055696286749/2500000000000:ℚ), (9083953162461/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (18055696286749/2500000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell7Weight27Data : MinorBoxPowers := ⟨⟨(396177313467,397814210618),(396177313467,397814210618)⟩,⟨(396177313467,397814210618),(396177313467,397814210618)⟩,⟨(65088355900425,65244451911006),(65088355900425,65244451911006)⟩,⟨(969324897588,977351419969),(969324897588,977351419969)⟩,⟨(237555550575199,237738476485034),(238521954495267,238705860051027)⟩⟩

private theorem minor310Cell7Weight27 (p x y z : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (4459/12500:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (4459/12500:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(91/50 : ℝ)^p) : minorWeight p x y z≤(160711/39062500 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(391/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (4459/12500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (4459/12500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(91/50 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell7Weight27First p hp y hy)
  have boundY : minorWeight p (4459/12500 : ℝ) y (91/50 : ℝ)≤minorWeight p (4459/12500 : ℝ) (4459/12500 : ℝ) (91/50 : ℝ) := by
    rw [minorWeight_swap p (4459/12500 : ℝ) y,minorWeight_swap p (4459/12500 : ℝ) (4459/12500 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(4459/12500 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell7Weight27Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell7Weight27Data) (by decide +kernel) hp
    (RatInterval.point_contains (4459/12500:ℚ)) (RatInterval.point_contains (4459/12500:ℚ)) (RatInterval.point_contains (91/50:ℚ))
  have exactUpper : ((minor310Cell7Weight27Data.range (RatInterval.point (4459/12500:ℚ)) (RatInterval.point (4459/12500:ℚ)) (RatInterval.point (91/50:ℚ))).hi:ℝ)≤
      (((160711/39062500:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell7Weight28First (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (4459/12500 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (4459/12500 : ℝ)
  have h2 : (⟨(4459/12500:ℚ), (4459/12500:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4459/12500:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(141/125:ℚ), (283/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(516/125:ℚ), (1033/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(2603534236017/400000000000:ℚ), (114827454631411/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (65088355900425,65244451911006)) (right:=powerIntervalFromScaled (109/50:ℚ) (114470060405511,114827454631411)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(2603534236017/400000000000:ℚ), (114827454631413/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(73419665455679/10000000000000:ℚ), (3249616966069/250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(396177313467/10000000000000:ℚ), (198907105309/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4459/12500:ℚ) (396177313467,397814210618)) (right:=powerIntervalFromScaled (4459/12500:ℚ) (396177313467,397814210618)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1635419949991/10000000000000:ℚ), (821884159137/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(14355179427481/2000000000000:ℚ), (128349258692769/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (14355179427481/2000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell7Weight28Second (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((4459/12500 : ℝ)^p+(0 : ℝ)^p) (91/50 : ℝ)≤0 := by
  let v0 : ℝ := (4459/12500 : ℝ)
  have h0 : (⟨(4459/12500:ℚ), (4459/12500:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4459/12500:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (91/50 : ℝ)
  have h4 : (⟨(91/50:ℚ), (91/50:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (91/50:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(141/125:ℚ), (283/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(516/125:ℚ), (1033/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(396177313467/10000000000000:ℚ), (198907105309/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4459/12500:ℚ) (396177313467,397814210618)) (right:=powerIntervalFromScaled (4459/12500:ℚ) (396177313467,397814210618)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(396177313467/10000000000000:ℚ), (19890710531/500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(44688800959/1000000000000:ℚ), (225162843211/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(2603534236017/400000000000:ℚ), (32622225955503/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (65088355900425,65244451911006)) (right:=powerIntervalFromScaled (91/50:ℚ) (65088355900425,65244451911006)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(134342366578477/5000000000000:ℚ), (269590075296277/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-269143187286687/10000000000000:ℚ), (-67058601867633/2500000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-67058601867633/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell7Weight28Data : MinorBoxPowers := ⟨⟨(396177313467,397814210618),(396177313467,397814210618)⟩,⟨(65088355900425,65244451911006),(65088355900425,65244451911006)⟩,⟨(0,2),(0,2)⟩,⟨(6132470887554,6143076162546),(6132470887554,6143076162546)⟩,⟨(235160055522940,235340557245077),(236112613312433,236294078294383)⟩⟩

private theorem minor310Cell7Weight28 (p x y z : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (4459/12500:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (4459/12500:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(261229577/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(391/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (4459/12500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell7Weight28First p hp y hy)
  have boundY : minorWeight p (4459/12500 : ℝ) y (0 : ℝ)≤minorWeight p (4459/12500 : ℝ) (91/50 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (4459/12500 : ℝ) y,minorWeight_swap p (4459/12500 : ℝ) (91/50 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(91/50 : ℝ)) (by norm_num : 0≤(4459/12500 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell7Weight28Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell7Weight28Data) (by decide +kernel) hp
    (RatInterval.point_contains (4459/12500:ℚ)) (RatInterval.point_contains (91/50:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell7Weight28Data.range (RatInterval.point (4459/12500:ℚ)) (RatInterval.point (91/50:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((261229577/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell7Weight29Corner0 : MinorBoxPowers := ⟨⟨(6481858184632,6485448438147),(6481858184632,6485448438147)⟩,⟨(6481858184632,6485448438147),(6481858184632,6485448438147)⟩,⟨(31745536436615,31792465459694),(31745536436615,31792465459694)⟩,⟨(7309454541451,7317554090053),(7309454541451,7317554090053)⟩,⟨(123841801908089,123917549011867),(124093749929552,124169712455645)⟩⟩
private theorem minor310Cell7Weight29Corner0Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (492032781/10000000000 : ℝ)≤minorWeight p (2721/3125 : ℝ) (2721/3125 : ℝ) (4521/3125 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight29Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (2721/3125:ℚ))
    (RatInterval.point_contains (2721/3125:ℚ)) (RatInterval.point_contains (4521/3125:ℚ))
  have h0 : (((492032781/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight29Corner0.range
    (RatInterval.point (2721/3125:ℚ)) (RatInterval.point (2721/3125:ℚ))
    (RatInterval.point (4521/3125:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight29Corner1 : MinorBoxPowers := ⟨⟨(6481858184632,6485448438147),(6481858184632,6485448438147)⟩,⟨(31745536436615,31792465459694),(31745536436615,31792465459694)⟩,⟨(31745536436615,31792465459694),(31745536436615,31792465459694)⟩,⟨(12974680438783,12986667524489),(12974680438783,12986667524489)⟩,⟨(262870484031057,263079376254374),(263485916337062,263695447454725)⟩⟩
private theorem minor310Cell7Weight29Corner1Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (492032781/10000000000 : ℝ)≤minorWeight p (2721/3125 : ℝ) (4521/3125 : ℝ) (4521/3125 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight29Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (2721/3125:ℚ))
    (RatInterval.point_contains (4521/3125:ℚ)) (RatInterval.point_contains (4521/3125:ℚ))
  have h0 : (((492032781/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight29Corner1.range
    (RatInterval.point (2721/3125:ℚ)) (RatInterval.point (4521/3125:ℚ))
    (RatInterval.point (4521/3125:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight29Corner2 : MinorBoxPowers := ⟨⟨(31745536436615,31792465459694),(31745536436615,31792465459694)⟩,⟨(6481858184632,6485448438147),(6481858184632,6485448438147)⟩,⟨(31745536436615,31792465459694),(31745536436615,31792465459694)⟩,⟨(12974680438783,12986667524489),(12974680438783,12986667524489)⟩,⟨(262870484031057,263079376254374),(263485916337062,263695447454725)⟩⟩
private theorem minor310Cell7Weight29Corner2Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (492032781/10000000000 : ℝ)≤minorWeight p (4521/3125 : ℝ) (2721/3125 : ℝ) (4521/3125 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight29Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (4521/3125:ℚ))
    (RatInterval.point_contains (2721/3125:ℚ)) (RatInterval.point_contains (4521/3125:ℚ))
  have h0 : (((492032781/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight29Corner2.range
    (RatInterval.point (4521/3125:ℚ)) (RatInterval.point (2721/3125:ℚ))
    (RatInterval.point (4521/3125:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight29Corner3 : MinorBoxPowers := ⟨⟨(31745536436615,31792465459694),(31745536436615,31792465459694)⟩,⟨(31745536436615,31792465459694),(31745536436615,31792465459694)⟩,⟨(31745536436615,31792465459694),(31745536436615,31792465459694)⟩,⟨(23005273403777,23073340484591),(23005273403777,23073340484591)⟩,⟨(441256376184929,441662607793926),(442352997651311,442760505878541)⟩⟩
private theorem minor310Cell7Weight29Corner3Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (492032781/10000000000 : ℝ)≤minorWeight p (4521/3125 : ℝ) (4521/3125 : ℝ) (4521/3125 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight29Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (4521/3125:ℚ))
    (RatInterval.point_contains (4521/3125:ℚ)) (RatInterval.point_contains (4521/3125:ℚ))
  have h0 : (((492032781/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight29Corner3.range
    (RatInterval.point (4521/3125:ℚ)) (RatInterval.point (4521/3125:ℚ))
    (RatInterval.point (4521/3125:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell7Weight29 (p x y z : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(2721/3125:ℚ), (4521/3125:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(2721/3125:ℚ), (4521/3125:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(2721/3125:ℚ), (4521/3125:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (492032781/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(391/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(2721/3125:ℚ), (4521/3125:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell7Weight29Corner0Sound p hp) (minor310Cell7Weight29Corner1Sound p hp) (minor310Cell7Weight29Corner2Sound p hp) (minor310Cell7Weight29Corner3Sound p hp)


private def minor310Cell7Weight30Corner0 : MinorBoxPowers := ⟨⟨(3521699194069,3526396310186),(3521699194069,3526396310186)⟩,⟨(7064960639032,7068096243098),(7064960639032,7068096243098)⟩,⟨(13665867500855,13671326483366),(13665867500855,13671326483366)⟩,⟨(6048478832645,6059234121616),(6048478832645,6059234121616)⟩,⟨(44310826282762,44326857338086),(44351639706344,44367695452695)⟩⟩
private theorem minor310Cell7Weight30Corner0Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (115483361/1000000000 : ℝ)≤minorWeight p (26873/37500 : ℝ) (179/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight30Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (26873/37500:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((115483361/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight30Corner0.range
    (RatInterval.point (26873/37500:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight30Corner1 : MinorBoxPowers := ⟨⟨(3521699194069,3526396310186),(3521699194069,3526396310186)⟩,⟨(13665867500855,13671326483366),(13665867500855,13671326483366)⟩,⟨(13665867500855,13671326483366),(13665867500855,13671326483366)⟩,⟨(7678362081023,7685533133517),(7678362081023,7685533133517)⟩,⟨(66401833033975,66432385444151),(66458311666062,66488903798567)⟩⟩
private theorem minor310Cell7Weight30Corner1Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (115483361/1000000000 : ℝ)≤minorWeight p (26873/37500 : ℝ) (221/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight30Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (26873/37500:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((115483361/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight30Corner1.range
    (RatInterval.point (26873/37500:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight30Corner2 : MinorBoxPowers := ⟨⟨(8971669363571,8972912803131),(8971669363571,8972912803131)⟩,⟨(7064960639032,7068096243098),(7064960639032,7068096243098)⟩,⟨(13665867500855,13671326483366),(13665867500855,13671326483366)⟩,⟨(8480679283602,8485619130427),(8480679283602,8485619130427)⟩,⟨(62292719189555,62320413592221),(62327392062691,62355110311540)⟩⟩
private theorem minor310Cell7Weight30Corner2Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (115483361/1000000000 : ℝ)≤minorWeight p (36223/37500 : ℝ) (179/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight30Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (36223/37500:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((115483361/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight30Corner2.range
    (RatInterval.point (36223/37500:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight30Corner3 : MinorBoxPowers := ⟨⟨(8971669363571,8972912803131),(8971669363571,8972912803131)⟩,⟨(13665867500855,13671326483366),(13665867500855,13671326483366)⟩,⟨(13665867500855,13671326483366),(13665867500855,13671326483366)⟩,⟨(10763160108409,10765967449715),(10763160108409,10765967449715)⟩,⟨(87273703131685,87319658060586),(87322834389503,87368827136909)⟩⟩
private theorem minor310Cell7Weight30Corner3Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (115483361/1000000000 : ℝ)≤minorWeight p (36223/37500 : ℝ) (221/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight30Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (36223/37500:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((115483361/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight30Corner3.range
    (RatInterval.point (36223/37500:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell7Weight30 (p x y z : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(26873/37500:ℚ), (36223/37500:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (115483361/1000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(391/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell7Weight30Corner0Sound p hp) (minor310Cell7Weight30Corner1Sound p hp) (minor310Cell7Weight30Corner2Sound p hp) (minor310Cell7Weight30Corner3Sound p hp)


private def minor310Cell7Weight31Corner0 : MinorBoxPowers := ⟨⟨(7064960639032,7068096243098),(7064960639032,7068096243098)⟩,⟨(7064960639032,7068096243098),(7064960639032,7068096243098)⟩,⟨(8971669363571,8972912803131),(8971669363571,8972912803131)⟩,⟨(7779064132891,7785970746888),(7779064132891,7785970746888)⟩,⟨(40834756352171,40848718919755),(40857078365884,40871053993296)⟩⟩
private theorem minor310Cell7Weight31Corner0Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (143373469/1000000000 : ℝ)≤minorWeight p (179/200 : ℝ) (179/200 : ℝ) (36223/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight31Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (179/200:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (36223/37500:ℚ))
  have h0 : (((143373469/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight31Corner0.range
    (RatInterval.point (179/200:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (36223/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight31Corner1 : MinorBoxPowers := ⟨⟨(7064960639032,7068096243098),(7064960639032,7068096243098)⟩,⟨(13665867500855,13671326483366),(13665867500855,13671326483366)⟩,⟨(8971669363571,8972912803131),(8971669363571,8972912803131)⟩,⟨(9875288104087,9875726032492),(9875288104087,9875726032492)⟩,⟨(62292719189555,62320413592221),(62327392062691,62355110311540)⟩⟩
private theorem minor310Cell7Weight31Corner1Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (143373469/1000000000 : ℝ)≤minorWeight p (179/200 : ℝ) (221/200 : ℝ) (36223/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight31Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (179/200:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (36223/37500:ℚ))
  have h0 : (((143373469/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight31Corner1.range
    (RatInterval.point (179/200:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (36223/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight31Corner2 : MinorBoxPowers := ⟨⟨(13665867500855,13671326483366),(13665867500855,13671326483366)⟩,⟨(7064960639032,7068096243098),(7064960639032,7068096243098)⟩,⟨(8971669363571,8972912803131),(8971669363571,8972912803131)⟩,⟨(9875288104087,9875726032492),(9875288104087,9875726032492)⟩,⟨(62292719189555,62320413592221),(62327392062691,62355110311540)⟩⟩
private theorem minor310Cell7Weight31Corner2Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (143373469/1000000000 : ℝ)≤minorWeight p (221/200 : ℝ) (179/200 : ℝ) (36223/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight31Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (221/200:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (36223/37500:ℚ))
  have h0 : (((143373469/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight31Corner2.range
    (RatInterval.point (221/200:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (36223/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight31Corner3 : MinorBoxPowers := ⟨⟨(13665867500855,13671326483366),(13665867500855,13671326483366)⟩,⟨(13665867500855,13671326483366),(13665867500855,13671326483366)⟩,⟨(8971669363571,8972912803131),(8971669363571,8972912803131)⟩,⟨(12526371834598,12536381430048),(12526371834598,12536381430048)⟩,⟨(87273703131685,87319658060586),(87322834389503,87368827136909)⟩⟩
private theorem minor310Cell7Weight31Corner3Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (143373469/1000000000 : ℝ)≤minorWeight p (221/200 : ℝ) (221/200 : ℝ) (36223/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight31Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (221/200:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (36223/37500:ℚ))
  have h0 : (((143373469/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight31Corner3.range
    (RatInterval.point (221/200:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (36223/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell7Weight31 (p x y z : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(26873/37500:ℚ), (36223/37500:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (143373469/1000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(391/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(26873/37500:ℚ), (36223/37500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell7Weight31Corner0Sound p hp) (minor310Cell7Weight31Corner1Sound p hp) (minor310Cell7Weight31Corner2Sound p hp) (minor310Cell7Weight31Corner3Sound p hp)


private theorem minor310Cell7Weight32First (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (29129/75000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(179/100 : ℝ)^p) (29129/75000 : ℝ) := by
  let v0 : ℝ := (179/100 : ℝ)
  have h0 : (⟨(179/100:ℚ), (179/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (179/100:ℚ)
  let v2 : ℝ := (29129/75000 : ℝ)
  have h2 : (⟨(29129/75000:ℚ), (29129/75000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (29129/75000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(141/125:ℚ), (283/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(516/125:ℚ), (1033/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (259530720681/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (29129/75000:ℚ) (517101533405,519061441362)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(61790865858231/10000000000000:ℚ), (61934935981939/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (61790865858231,61934935981939)) (right:=powerIntervalFromScaled (179/100:ℚ) (61790865858231,61934935981939)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(61790865858231/10000000000000:ℚ), (62453997423301/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(17425024172021/2500000000000:ℚ), (70697925083177/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(103420306681/2000000000000:ℚ), (259530720681/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (29129/75000:ℚ) (517101533405,519061441362)) (right:=powerIntervalFromScaled (29129/75000:ℚ) (517101533405,519061441362)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(426919025979/2000000000000:ℚ), (536190468927/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(8444416851547/1250000000000:ℚ), (34281664976641/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (8444416851547/1250000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell7Weight32Second (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((29129/75000 : ℝ)^p+(179/100 : ℝ)^p) (29129/75000 : ℝ) := by
  let v0 : ℝ := (29129/75000 : ℝ)
  have h0 : (⟨(29129/75000:ℚ), (29129/75000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (29129/75000:ℚ)
  let v2 : ℝ := (179/100 : ℝ)
  have h2 : (⟨(179/100:ℚ), (179/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (179/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(141/125:ℚ), (283/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(516/125:ℚ), (1033/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(103420306681/2000000000000:ℚ), (259530720681/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (29129/75000:ℚ) (517101533405,519061441362)) (right:=powerIntervalFromScaled (29129/75000:ℚ) (517101533405,519061441362)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(61790865858231/10000000000000:ℚ), (61934935981939/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (61790865858231,61934935981939)) (right:=powerIntervalFromScaled (179/100:ℚ) (61790865858231,61934935981939)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(15576991847909/2500000000000:ℚ), (62453997423301/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(14056677443553/2000000000000:ℚ), (70697925083177/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(426919025979/2000000000000:ℚ), (536190468927/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(68138625342057/10000000000000:ℚ), (34281664976641/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (68138625342057/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell7Weight32Data : MinorBoxPowers := ⟨⟨(517101533405,519061441362),(517101533405,519061441362)⟩,⟨(517101533405,519061441362),(517101533405,519061441362)⟩,⟨(61790865858231,61934935981939),(61790865858231,61934935981939)⟩,⟨(1175152970437,1184077934920),(1175152970437,1184077934920)⟩,⟨(219335206139142,219499845521788),(220204054398409,220369557659061)⟩⟩

private theorem minor310Cell7Weight32 (p x y z : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (29129/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (29129/75000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(179/100 : ℝ)^p) : minorWeight p x y z≤(6748107/1250000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(391/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (29129/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (29129/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(179/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell7Weight32First p hp y hy)
  have boundY : minorWeight p (29129/75000 : ℝ) y (179/100 : ℝ)≤minorWeight p (29129/75000 : ℝ) (29129/75000 : ℝ) (179/100 : ℝ) := by
    rw [minorWeight_swap p (29129/75000 : ℝ) y,minorWeight_swap p (29129/75000 : ℝ) (29129/75000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(29129/75000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell7Weight32Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell7Weight32Data) (by decide +kernel) hp
    (RatInterval.point_contains (29129/75000:ℚ)) (RatInterval.point_contains (29129/75000:ℚ)) (RatInterval.point_contains (179/100:ℚ))
  have exactUpper : ((minor310Cell7Weight32Data.range (RatInterval.point (29129/75000:ℚ)) (RatInterval.point (29129/75000:ℚ)) (RatInterval.point (179/100:ℚ))).hi:ℝ)≤
      (((6748107/1250000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell7Weight33First (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (29129/75000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (29129/75000 : ℝ)
  have h2 : (⟨(29129/75000:ℚ), (29129/75000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (29129/75000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(141/125:ℚ), (283/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(516/125:ℚ), (1033/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(61790865858231/10000000000000:ℚ), (119849603387351/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (61790865858231,61934935981939)) (right:=powerIntervalFromScaled (221/100:ℚ) (119470046323508,119849603387351)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(61790865858231/10000000000000:ℚ), (119849603387353/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(17425024172021/2500000000000:ℚ), (33917437758621/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(103420306681/2000000000000:ℚ), (259530720681/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (29129/75000:ℚ) (517101533405,519061441362)) (right:=powerIntervalFromScaled (29129/75000:ℚ) (517101533405,519061441362)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(426919025979/2000000000000:ℚ), (536190468927/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(8444416851547/1250000000000:ℚ), (133535155904589/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (8444416851547/1250000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell7Weight33Second (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((29129/75000 : ℝ)^p+(0 : ℝ)^p) (179/100 : ℝ)≤0 := by
  let v0 : ℝ := (29129/75000 : ℝ)
  have h0 : (⟨(29129/75000:ℚ), (29129/75000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (29129/75000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (179/100 : ℝ)
  have h4 : (⟨(179/100:ℚ), (179/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (179/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(141/125:ℚ), (283/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(516/125:ℚ), (1033/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(103420306681/2000000000000:ℚ), (259530720681/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (29129/75000:ℚ) (517101533405,519061441362)) (right:=powerIntervalFromScaled (29129/75000:ℚ) (517101533405,519061441362)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(103420306681/2000000000000:ℚ), (129765360341/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(7291131621/125000000000:ℚ), (4700620413/80000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(61790865858231/10000000000000:ℚ), (61934935981939/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (61790865858231,61934935981939)) (right:=powerIntervalFromScaled (179/100:ℚ) (61790865858231,61934935981939)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(255072694262777/10000000000000:ℚ), (63978788869343/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-63832966236923/2500000000000:ℚ), (-15905319794447/625000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-15905319794447/625000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell7Weight33Data : MinorBoxPowers := ⟨⟨(517101533405,519061441362),(517101533405,519061441362)⟩,⟨(61790865858231,61934935981939),(61790865858231,61934935981939)⟩,⟨(0,2),(0,2)⟩,⟨(6626387550550,6636030341294),(6626387550550,6636030341294)⟩,⟨(216310235791751,216471874060874),(217162766985404,217325250027026)⟩⟩

private theorem minor310Cell7Weight33 (p x y z : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (29129/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (29129/75000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(153391501/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(391/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (29129/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell7Weight33First p hp y hy)
  have boundY : minorWeight p (29129/75000 : ℝ) y (0 : ℝ)≤minorWeight p (29129/75000 : ℝ) (179/100 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (29129/75000 : ℝ) y,minorWeight_swap p (29129/75000 : ℝ) (179/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(179/100 : ℝ)) (by norm_num : 0≤(29129/75000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell7Weight33Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell7Weight33Data) (by decide +kernel) hp
    (RatInterval.point_contains (29129/75000:ℚ)) (RatInterval.point_contains (179/100:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell7Weight33Data.range (RatInterval.point (29129/75000:ℚ)) (RatInterval.point (179/100:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((153391501/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell7Weight34Corner0 : MinorBoxPowers := ⟨⟨(5454714991876,5458939012887),(5454714991876,5458939012887)⟩,⟨(5454714991876,5458939012887),(5454714991876,5458939012887)⟩,⟨(35059915016811,35116202773576),(35059915016811,35116202773576)⟩,⟨(6452423221884,6462420343354),(6452423221884,6462420343354)⟩,⟨(129762763355930,129843605463479),(130069964512660,130151072787038)⟩⟩
private theorem minor310Cell7Weight34Corner0Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (26309803/625000000 : ℝ)≤minorWeight p (15451/18750 : ℝ) (15451/18750 : ℝ) (28001/18750 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight34Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (15451/18750:ℚ))
    (RatInterval.point_contains (15451/18750:ℚ)) (RatInterval.point_contains (28001/18750:ℚ))
  have h0 : (((26309803/625000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight34Corner0.range
    (RatInterval.point (15451/18750:ℚ)) (RatInterval.point (15451/18750:ℚ))
    (RatInterval.point (28001/18750:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight34Corner1 : MinorBoxPowers := ⟨⟨(5454714991876,5458939012887),(5454714991876,5458939012887)⟩,⟨(35059915016811,35116202773576),(35059915016811,35116202773576)⟩,⟨(35059915016811,35116202773576),(35059915016811,35116202773576)⟩,⟨(12637580106665,12648074990297),(12637580106665,12648074990297)⟩,⟨(299185462746031,299432627894757),(299962823986699,300210820624525)⟩⟩
private theorem minor310Cell7Weight34Corner1Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (26309803/625000000 : ℝ)≤minorWeight p (15451/18750 : ℝ) (28001/18750 : ℝ) (28001/18750 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight34Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (15451/18750:ℚ))
    (RatInterval.point_contains (28001/18750:ℚ)) (RatInterval.point_contains (28001/18750:ℚ))
  have h0 : (((26309803/625000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight34Corner1.range
    (RatInterval.point (15451/18750:ℚ)) (RatInterval.point (28001/18750:ℚ))
    (RatInterval.point (28001/18750:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight34Corner2 : MinorBoxPowers := ⟨⟨(35059915016811,35116202773576),(35059915016811,35116202773576)⟩,⟨(5454714991876,5458939012887),(5454714991876,5458939012887)⟩,⟨(35059915016811,35116202773576),(35059915016811,35116202773576)⟩,⟨(12637580106665,12648074990297),(12637580106665,12648074990297)⟩,⟨(299185462746031,299432627894757),(299962823986699,300210820624525)⟩⟩
private theorem minor310Cell7Weight34Corner2Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (26309803/625000000 : ℝ)≤minorWeight p (28001/18750 : ℝ) (15451/18750 : ℝ) (28001/18750 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight34Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (28001/18750:ℚ))
    (RatInterval.point_contains (15451/18750:ℚ)) (RatInterval.point_contains (28001/18750:ℚ))
  have h0 : (((26309803/625000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight34Corner2.range
    (RatInterval.point (28001/18750:ℚ)) (RatInterval.point (15451/18750:ℚ))
    (RatInterval.point (28001/18750:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight34Corner3 : MinorBoxPowers := ⟨⟨(35059915016811,35116202773576),(35059915016811,35116202773576)⟩,⟨(35059915016811,35116202773576),(35059915016811,35116202773576)⟩,⟨(35059915016811,35116202773576),(35059915016811,35116202773576)⟩,⟨(24713408052558,24792825185047),(24713408052558,24792825185047)⟩,⟨(521386266600182,521887427819374),(522793571980016,523296428661051)⟩⟩
private theorem minor310Cell7Weight34Corner3Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (26309803/625000000 : ℝ)≤minorWeight p (28001/18750 : ℝ) (28001/18750 : ℝ) (28001/18750 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight34Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (28001/18750:ℚ))
    (RatInterval.point_contains (28001/18750:ℚ)) (RatInterval.point_contains (28001/18750:ℚ))
  have h0 : (((26309803/625000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight34Corner3.range
    (RatInterval.point (28001/18750:ℚ)) (RatInterval.point (28001/18750:ℚ))
    (RatInterval.point (28001/18750:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell7Weight34 (p x y z : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(15451/18750:ℚ), (28001/18750:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(15451/18750:ℚ), (28001/18750:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(15451/18750:ℚ), (28001/18750:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (26309803/625000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(391/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(15451/18750:ℚ), (28001/18750:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell7Weight34Corner0Sound p hp) (minor310Cell7Weight34Corner1Sound p hp) (minor310Cell7Weight34Corner2Sound p hp) (minor310Cell7Weight34Corner3Sound p hp)


private def minor310Cell7Weight35Corner0 : MinorBoxPowers := ⟨⟨(3271473617380,3276145357623),(3271473617380,3276145357623)⟩,⟨(6700693130938,6704120295856),(6700693130938,6704120295856)⟩,⟨(14254565204464,14261028473841),(14254565204464,14261028473841)⟩,⟨(5777871885578,5789082215615),(5777871885578,5789082215615)⟩,⟨(44231662554944,44247645744401),(44276345527221,44292355729736)⟩⟩
private theorem minor310Cell7Weight35Corner0Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (543128631/5000000000 : ℝ)≤minorWeight p (6562/9375 : ℝ) (22/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight35Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (6562/9375:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((543128631/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight35Corner0.range
    (RatInterval.point (6562/9375:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight35Corner1 : MinorBoxPowers := ⟨⟨(3271473617380,3276145357623),(3271473617380,3276145357623)⟩,⟨(14254565204464,14261028473841),(14254565204464,14261028473841)⟩,⟨(14254565204464,14261028473841),(14254565204464,14261028473841)⟩,⟨(7591512730788,7598908109182),(7591512730788,7598908109182)⟩,⟨(69788927391981,69821882307079),(69853875271623,69886876651935)⟩⟩
private theorem minor310Cell7Weight35Corner1Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (543128631/5000000000 : ℝ)≤minorWeight p (6562/9375 : ℝ) (28/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight35Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (6562/9375:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((543128631/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight35Corner1.range
    (RatInterval.point (6562/9375:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight35Corner2 : MinorBoxPowers := ⟨⟨(9465476222366,9466140327950),(9465476222366,9466140327950)⟩,⟨(6700693130938,6704120295856),(6700693130938,6704120295856)⟩,⟨(14254565204464,14261028473841),(14254565204464,14261028473841)⟩,⟨(8482649997406,8487584023621),(8482649997406,8487584023621)⟩,⟨(64844534606169,64873996379873),(64882342531587,64911830676809)⟩⟩
private theorem minor310Cell7Weight35Corner2Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (543128631/5000000000 : ℝ)≤minorWeight p (9212/9375 : ℝ) (22/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight35Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (9212/9375:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((543128631/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight35Corner2.range
    (RatInterval.point (9212/9375:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight35Corner3 : MinorBoxPowers := ⟨⟨(9465476222366,9466140327950),(9465476222366,9466140327950)⟩,⟨(14254565204464,14261028473841),(14254565204464,14261028473841)⟩,⟨(14254565204464,14261028473841),(14254565204464,14261028473841)⟩,⟨(11141035601546,11145305178344),(11141035601546,11145305178344)⟩,⟨(94129676562174,94180972203318),(94186289384507,94237629644424)⟩⟩
private theorem minor310Cell7Weight35Corner3Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (543128631/5000000000 : ℝ)≤minorWeight p (9212/9375 : ℝ) (28/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight35Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (9212/9375:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((543128631/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight35Corner3.range
    (RatInterval.point (9212/9375:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell7Weight35 (p x y z : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(6562/9375:ℚ), (9212/9375:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (543128631/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(391/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell7Weight35Corner0Sound p hp) (minor310Cell7Weight35Corner1Sound p hp) (minor310Cell7Weight35Corner2Sound p hp) (minor310Cell7Weight35Corner3Sound p hp)


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private def minor310Cell7Weight36Corner0 : MinorBoxPowers := ⟨⟨(6700693130938,6704120295856),(6700693130938,6704120295856)⟩,⟨(6700693130938,6704120295856),(6700693130938,6704120295856)⟩,⟨(9465476222366,9466140327950),(9465476222366,9466140327950)⟩,⟨(7487016146833,7494676787443),(7487016146833,7494676787443)⟩,⟨(40139993412685,40153550990181),(40162172076076,40175742537013)⟩⟩
private theorem minor310Cell7Weight36Corner0Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (685143449/5000000000 : ℝ)≤minorWeight p (22/25 : ℝ) (22/25 : ℝ) (9212/9375 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight36Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (22/25:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (9212/9375:ℚ))
  have h0 : (((685143449/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight36Corner0.range
    (RatInterval.point (22/25:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (9212/9375:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight36Corner1 : MinorBoxPowers := ⟨⟨(6700693130938,6704120295856),(6700693130938,6704120295856)⟩,⟨(14254565204464,14261028473841),(14254565204464,14261028473841)⟩,⟨(9465476222366,9466140327950),(9465476222366,9466140327950)⟩,⟨(9837147572649,9837718328164),(9837147572649,9837718328164)⟩,⟨(64844534606169,64873996379873),(64882342531587,64911830676809)⟩⟩
private theorem minor310Cell7Weight36Corner1Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (685143449/5000000000 : ℝ)≤minorWeight p (22/25 : ℝ) (28/25 : ℝ) (9212/9375 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight36Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (22/25:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (9212/9375:ℚ))
  have h0 : (((685143449/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight36Corner1.range
    (RatInterval.point (22/25:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (9212/9375:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight36Corner2 : MinorBoxPowers := ⟨⟨(14254565204464,14261028473841),(14254565204464,14261028473841)⟩,⟨(6700693130938,6704120295856),(6700693130938,6704120295856)⟩,⟨(9465476222366,9466140327950),(9465476222366,9466140327950)⟩,⟨(9837147572649,9837718328164),(9837147572649,9837718328164)⟩,⟨(64844534606169,64873996379873),(64882342531587,64911830676809)⟩⟩
private theorem minor310Cell7Weight36Corner2Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (685143449/5000000000 : ℝ)≤minorWeight p (28/25 : ℝ) (22/25 : ℝ) (9212/9375 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight36Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (28/25:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (9212/9375:ℚ))
  have h0 : (((685143449/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight36Corner2.range
    (RatInterval.point (28/25:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (9212/9375:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight36Corner3 : MinorBoxPowers := ⟨⟨(14254565204464,14261028473841),(14254565204464,14261028473841)⟩,⟨(14254565204464,14261028473841),(14254565204464,14261028473841)⟩,⟨(9465476222366,9466140327950),(9465476222366,9466140327950)⟩,⟨(12913258923509,12924971773572),(12913258923509,12924971773572)⟩,⟨(94129676562174,94180972203318),(94186289384507,94237629644424)⟩⟩
private theorem minor310Cell7Weight36Corner3Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (685143449/5000000000 : ℝ)≤minorWeight p (28/25 : ℝ) (28/25 : ℝ) (9212/9375 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight36Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (28/25:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (9212/9375:ℚ))
  have h0 : (((685143449/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight36Corner3.range
    (RatInterval.point (28/25:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (9212/9375:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell7Weight36 (p x y z : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(6562/9375:ℚ), (9212/9375:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (685143449/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(391/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(6562/9375:ℚ), (9212/9375:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell7Weight36Corner0Sound p hp) (minor310Cell7Weight36Corner1Sound p hp) (minor310Cell7Weight36Corner2Sound p hp) (minor310Cell7Weight36Corner3Sound p hp)


private theorem minor310Cell7Weight37First (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (3938/9375:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(44/25 : ℝ)^p) (3938/9375 : ℝ) := by
  let v0 : ℝ := (44/25 : ℝ)
  have h0 : (⟨(44/25:ℚ), (44/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44/25:ℚ)
  let v2 : ℝ := (3938/9375 : ℝ)
  have h2 : (⟨(3938/9375:ℚ), (3938/9375:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3938/9375:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(141/125:ℚ), (283/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(516/125:ℚ), (1033/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (663279040581/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (3938/9375:ℚ) (660981785145,663279040581)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(58608907356513/10000000000000:ℚ), (58741587009909/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (58608907356513,58741587009909)) (right:=powerIntervalFromScaled (44/25:ℚ) (58608907356513,58741587009909)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(58608907356513/10000000000000:ℚ), (5940486605049/1000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(33055423749073/5000000000000:ℚ), (13449261673831/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(132196357029/2000000000000:ℚ), (663279040581/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3938/9375:ℚ) (660981785145,663279040581)) (right:=powerIntervalFromScaled (3938/9375:ℚ) (660981785145,663279040581)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1364266404539/5000000000000:ℚ), (2740668995681/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(12674035700493/2000000000000:ℚ), (64517775560077/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (12674035700493/2000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell7Weight37Second (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((3938/9375 : ℝ)^p+(44/25 : ℝ)^p) (3938/9375 : ℝ) := by
  let v0 : ℝ := (3938/9375 : ℝ)
  have h0 : (⟨(3938/9375:ℚ), (3938/9375:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3938/9375:ℚ)
  let v2 : ℝ := (44/25 : ℝ)
  have h2 : (⟨(44/25:ℚ), (44/25:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44/25:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(141/125:ℚ), (283/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(516/125:ℚ), (1033/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(132196357029/2000000000000:ℚ), (663279040581/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3938/9375:ℚ) (660981785145,663279040581)) (right:=powerIntervalFromScaled (3938/9375:ℚ) (660981785145,663279040581)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(58608907356513/10000000000000:ℚ), (58741587009909/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (58608907356513,58741587009909)) (right:=powerIntervalFromScaled (44/25:ℚ) (58608907356513,58741587009909)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(29634944570829/5000000000000:ℚ), (5940486605049/1000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(6685643495179/1000000000000:ℚ), (13449261673831/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(1364266404539/5000000000000:ℚ), (2740668995681/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(64115765956109/10000000000000:ℚ), (64517775560077/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (64115765956109/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell7Weight37Data : MinorBoxPowers := ⟨⟨(660981785145,663279040581),(660981785145,663279040581)⟩,⟨(660981785145,663279040581),(660981785145,663279040581)⟩,⟨(58608907356513,58741587009909),(58608907356513,58741587009909)⟩,⟨(1403334627902,1413106214333),(1403334627902,1413106214333)⟩,⟨(202624359315689,202772550410431),(203404830092351,203553782139217)⟩⟩

private theorem minor310Cell7Weight37 (p x y z : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (3938/9375:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (3938/9375:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(44/25 : ℝ)^p) : minorWeight p x y z≤(13948039/2000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(391/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (3938/9375:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (3938/9375:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(44/25 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell7Weight37First p hp y hy)
  have boundY : minorWeight p (3938/9375 : ℝ) y (44/25 : ℝ)≤minorWeight p (3938/9375 : ℝ) (3938/9375 : ℝ) (44/25 : ℝ) := by
    rw [minorWeight_swap p (3938/9375 : ℝ) y,minorWeight_swap p (3938/9375 : ℝ) (3938/9375 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(3938/9375 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell7Weight37Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell7Weight37Data) (by decide +kernel) hp
    (RatInterval.point_contains (3938/9375:ℚ)) (RatInterval.point_contains (3938/9375:ℚ)) (RatInterval.point_contains (44/25:ℚ))
  have exactUpper : ((minor310Cell7Weight37Data.range (RatInterval.point (3938/9375:ℚ)) (RatInterval.point (3938/9375:ℚ)) (RatInterval.point (44/25:ℚ))).hi:ℝ)≤
      (((13948039/2000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell7Weight38First (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (3938/9375 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (3938/9375 : ℝ)
  have h2 : (⟨(3938/9375:ℚ), (3938/9375:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3938/9375:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(141/125:ℚ), (283/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(516/125:ℚ), (1033/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(58608907356513/10000000000000:ℚ), (25003844485247/2000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (58608907356513,58741587009909)) (right:=powerIntervalFromScaled (56/25:ℚ) (124616572288025,125019222426235)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(58608907356513/10000000000000:ℚ), (125019222426237/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(33055423749073/5000000000000:ℚ), (141521759786501/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(132196357029/2000000000000:ℚ), (663279040581/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3938/9375:ℚ) (660981785145,663279040581)) (right:=powerIntervalFromScaled (3938/9375:ℚ) (660981785145,663279040581)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1364266404539/5000000000000:ℚ), (2740668995681/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(12674035700493/2000000000000:ℚ), (138793226977423/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (12674035700493/2000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell7Weight38Second (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((3938/9375 : ℝ)^p+(0 : ℝ)^p) (44/25 : ℝ)≤0 := by
  let v0 : ℝ := (3938/9375 : ℝ)
  have h0 : (⟨(3938/9375:ℚ), (3938/9375:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3938/9375:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (44/25 : ℝ)
  have h4 : (⟨(44/25:ℚ), (44/25:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44/25:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(141/125:ℚ), (283/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(516/125:ℚ), (1033/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(132196357029/2000000000000:ℚ), (663279040581/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3938/9375:ℚ) (660981785145,663279040581)) (right:=powerIntervalFromScaled (3938/9375:ℚ) (660981785145,663279040581)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(132196357029/2000000000000:ℚ), (663279040583/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(745587453643/10000000000000:ℚ), (37541593697/500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(58608907356513/10000000000000:ℚ), (58741587009909/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (58608907356513,58741587009909)) (right:=powerIntervalFromScaled (44/25:ℚ) (58608907356513,58741587009909)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(48387513913537/2000000000000:ℚ), (15170014845309/625000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-241974650071301/10000000000000:ℚ), (-48237347538749/2000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-48237347538749/2000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell7Weight38Data : MinorBoxPowers := ⟨⟨(660981785145,663279040581),(660981785145,663279040581)⟩,⟨(58608907356513,58741587009909),(58608907356513,58741587009909)⟩,⟨(0,2),(0,2)⟩,⟨(7103967416958,7112555895799),(7103967416958,7112555895799)⟩,⟨(198883383612328,199027937490548),(199645021755513,199790314770019)⟩⟩

private theorem minor310Cell7Weight38 (p x y z : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (3938/9375:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (3938/9375:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(178812221/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(391/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (3938/9375:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell7Weight38First p hp y hy)
  have boundY : minorWeight p (3938/9375 : ℝ) y (0 : ℝ)≤minorWeight p (3938/9375 : ℝ) (44/25 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (3938/9375 : ℝ) y,minorWeight_swap p (3938/9375 : ℝ) (44/25 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(44/25 : ℝ)) (by norm_num : 0≤(3938/9375 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell7Weight38Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell7Weight38Data) (by decide +kernel) hp
    (RatInterval.point_contains (3938/9375:ℚ)) (RatInterval.point_contains (44/25:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell7Weight38Data.range (RatInterval.point (3938/9375:ℚ)) (RatInterval.point (44/25:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((178812221/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell7Weight39Corner0 : MinorBoxPowers := ⟨⟨(4544387517518,4548967247259),(4544387517518,4548967247259)⟩,⟨(4544387517518,4548967247259),(4544387517518,4548967247259)⟩,⟨(38602182591815,38668916531042),(38602182591815,38668916531042)⟩,⟨(5654606215836,5666009124207),(5654606215836,5666009124207)⟩,⟨(138032313811947,138120381251583),(138401607871816,138490000839527)⟩⟩
private theorem minor310Cell7Weight39Corner0Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (178770763/5000000000 : ℝ)≤minorWeight p (7288/9375 : ℝ) (7288/9375 : ℝ) (14438/9375 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight39Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (7288/9375:ℚ))
    (RatInterval.point_contains (7288/9375:ℚ)) (RatInterval.point_contains (14438/9375:ℚ))
  have h0 : (((178770763/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight39Corner0.range
    (RatInterval.point (7288/9375:ℚ)) (RatInterval.point (7288/9375:ℚ))
    (RatInterval.point (14438/9375:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight39Corner1 : MinorBoxPowers := ⟨⟨(4544387517518,4548967247259),(4544387517518,4548967247259)⟩,⟨(38602182591815,38668916531042),(38602182591815,38668916531042)⟩,⟨(38602182591815,38668916531042),(38602182591815,38668916531042)⟩,⟨(12251209690482,12260033719886),(12251209690482,12260033719886)⟩,⟨(341388079320529,341681064546956),(342357325421964,342651378522983)⟩⟩
private theorem minor310Cell7Weight39Corner1Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (178770763/5000000000 : ℝ)≤minorWeight p (7288/9375 : ℝ) (14438/9375 : ℝ) (14438/9375 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight39Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (7288/9375:ℚ))
    (RatInterval.point_contains (14438/9375:ℚ)) (RatInterval.point_contains (14438/9375:ℚ))
  have h0 : (((178770763/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight39Corner1.range
    (RatInterval.point (7288/9375:ℚ)) (RatInterval.point (14438/9375:ℚ))
    (RatInterval.point (14438/9375:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight39Corner2 : MinorBoxPowers := ⟨⟨(38602182591815,38668916531042),(38602182591815,38668916531042)⟩,⟨(4544387517518,4548967247259),(4544387517518,4548967247259)⟩,⟨(38602182591815,38668916531042),(38602182591815,38668916531042)⟩,⟨(12251209690482,12260033719886),(12251209690482,12260033719886)⟩,⟨(341388079320529,341681064546956),(342357325421964,342651378522983)⟩⟩
private theorem minor310Cell7Weight39Corner2Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (178770763/5000000000 : ℝ)≤minorWeight p (14438/9375 : ℝ) (7288/9375 : ℝ) (14438/9375 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight39Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (14438/9375:ℚ))
    (RatInterval.point_contains (7288/9375:ℚ)) (RatInterval.point_contains (14438/9375:ℚ))
  have h0 : (((178770763/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight39Corner2.range
    (RatInterval.point (14438/9375:ℚ)) (RatInterval.point (7288/9375:ℚ))
    (RatInterval.point (14438/9375:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight39Corner3 : MinorBoxPowers := ⟨⟨(38602182591815,38668916531042),(38602182591815,38668916531042)⟩,⟨(38602182591815,38668916531042),(38602182591815,38668916531042)⟩,⟨(38602182591815,38668916531042),(38602182591815,38668916531042)⟩,⟨(26489921846226,26581590490196),(26489921846226,26581590490196)⟩,⟨(612911964556904,613525211138977),(614693427834658,615308890787220)⟩⟩
private theorem minor310Cell7Weight39Corner3Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (178770763/5000000000 : ℝ)≤minorWeight p (14438/9375 : ℝ) (14438/9375 : ℝ) (14438/9375 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight39Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (14438/9375:ℚ))
    (RatInterval.point_contains (14438/9375:ℚ)) (RatInterval.point_contains (14438/9375:ℚ))
  have h0 : (((178770763/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight39Corner3.range
    (RatInterval.point (14438/9375:ℚ)) (RatInterval.point (14438/9375:ℚ))
    (RatInterval.point (14438/9375:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell7Weight39 (p x y z : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(7288/9375:ℚ), (14438/9375:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(7288/9375:ℚ), (14438/9375:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(7288/9375:ℚ), (14438/9375:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (178770763/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(391/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(7288/9375:ℚ), (14438/9375:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell7Weight39Corner0Sound p hp) (minor310Cell7Weight39Corner1Sound p hp) (minor310Cell7Weight39Corner2Sound p hp) (minor310Cell7Weight39Corner3Sound p hp)


private def minor310Cell7Weight40Corner0 : MinorBoxPowers := ⟨⟨(3033633811580,3038258777921),(3033633811580,3038258777921)⟩,⟨(6349425744844,6353110134890),(6349425744844,6353110134890)⟩,⟨(14860282132021,14867811226402),(14860282132021,14867811226402)⟩,⟨(5514015366644,5525626334656),(5514015366644,5525626334656)⟩,⟨(44282629784143,44298643786680),(44331252445575,44347295857038)⟩⟩
private theorem minor310Cell7Weight40Corner0Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (509959307/5000000000 : ℝ)≤minorWeight p (8541/12500 : ℝ) (173/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight40Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (8541/12500:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((509959307/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight40Corner0.range
    (RatInterval.point (8541/12500:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight40Corner1 : MinorBoxPowers := ⟨⟨(3033633811580,3038258777921),(3033633811580,3038258777921)⟩,⟨(14860282132021,14867811226402),(14860282132021,14867811226402)⟩,⟨(14860282132021,14867811226402),(14860282132021,14867811226402)⟩,⟨(7499305635003,7506935344379),(7499305635003,7506935344379)⟩,⟨(73418693100383,73454266988158),(73492843204447,73528471055841)⟩⟩
private theorem minor310Cell7Weight40Corner1Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (509959307/5000000000 : ℝ)≤minorWeight p (8541/12500 : ℝ) (227/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight40Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (8541/12500:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((509959307/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight40Corner1.range
    (RatInterval.point (8541/12500:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight40Corner2 : MinorBoxPowers := ⟨⟨(9977466903179,9977495648678),(9977466903179,9977495648678)⟩,⟨(6349425744844,6353110134890),(6349425744844,6353110134890)⟩,⟨(14860282132021,14867811226402),(14860282132021,14867811226402)⟩,⟨(8479068401690,8484013005143),(8479068401690,8484013005143)⟩,⟨(67613176736072,67644583648964),(67654135762879,67685571661744)⟩⟩
private theorem minor310Cell7Weight40Corner2Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (509959307/5000000000 : ℝ)≤minorWeight p (12491/12500 : ℝ) (173/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight40Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (12491/12500:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((509959307/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight40Corner2.range
    (RatInterval.point (12491/12500:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight40Corner3 : MinorBoxPowers := ⟨⟨(9977466903179,9977495648678),(9977466903179,9977495648678)⟩,⟨(14860282132021,14867811226402),(14860282132021,14867811226402)⟩,⟨(14860282132021,14867811226402),(14860282132021,14867811226402)⟩,⟨(11526102786033,11531909364824),(11526102786033,11531909364824)⟩,⟨(101418137875816,101475244217744),(101482910636951,101540069203833)⟩⟩
private theorem minor310Cell7Weight40Corner3Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (509959307/5000000000 : ℝ)≤minorWeight p (12491/12500 : ℝ) (227/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight40Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (12491/12500:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((509959307/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight40Corner3.range
    (RatInterval.point (12491/12500:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell7Weight40 (p x y z : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(8541/12500:ℚ), (12491/12500:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (509959307/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(391/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell7Weight40Corner0Sound p hp) (minor310Cell7Weight40Corner1Sound p hp) (minor310Cell7Weight40Corner2Sound p hp) (minor310Cell7Weight40Corner3Sound p hp)


private def minor310Cell7Weight41Corner0 : MinorBoxPowers := ⟨⟨(6349425744844,6353110134890),(6349425744844,6353110134890)⟩,⟨(6349425744844,6353110134890),(6349425744844,6353110134890)⟩,⟨(9977466903179,9977495648678),(9977466903179,9977495648678)⟩,⟨(7201193276032,7209552993511),(7201193276032,7209552993511)⟩,⟨(39579563901518,39592796922453),(39601262002916,39614507553952)⟩⟩
private theorem minor310Cell7Weight41Corner0Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (655244241/5000000000 : ℝ)≤minorWeight p (173/200 : ℝ) (173/200 : ℝ) (12491/12500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight41Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (173/200:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (12491/12500:ℚ))
  have h0 : (((655244241/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight41Corner0.range
    (RatInterval.point (173/200:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (12491/12500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight41Corner1 : MinorBoxPowers := ⟨⟨(6349425744844,6353110134890),(6349425744844,6353110134890)⟩,⟨(14860282132021,14867811226402),(14860282132021,14867811226402)⟩,⟨(9977466903179,9977495648678),(9977466903179,9977495648678)⟩,⟨(9793942476182,9794663067373),(9793942476182,9794663067373)⟩,⟨(67613176736072,67644583648964),(67654135762879,67685571661744)⟩⟩
private theorem minor310Cell7Weight41Corner1Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (655244241/5000000000 : ℝ)≤minorWeight p (173/200 : ℝ) (227/200 : ℝ) (12491/12500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight41Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (173/200:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (12491/12500:ℚ))
  have h0 : (((655244241/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight41Corner1.range
    (RatInterval.point (173/200:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (12491/12500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight41Corner2 : MinorBoxPowers := ⟨⟨(14860282132021,14867811226402),(14860282132021,14867811226402)⟩,⟨(6349425744844,6353110134890),(6349425744844,6353110134890)⟩,⟨(9977466903179,9977495648678),(9977466903179,9977495648678)⟩,⟨(9793942476182,9794663067373),(9793942476182,9794663067373)⟩,⟨(67613176736072,67644583648964),(67654135762879,67685571661744)⟩⟩
private theorem minor310Cell7Weight41Corner2Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (655244241/5000000000 : ℝ)≤minorWeight p (227/200 : ℝ) (173/200 : ℝ) (12491/12500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight41Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (227/200:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (12491/12500:ℚ))
  have h0 : (((655244241/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight41Corner2.range
    (RatInterval.point (227/200:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (12491/12500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight41Corner3 : MinorBoxPowers := ⟨⟨(14860282132021,14867811226402),(14860282132021,14867811226402)⟩,⟨(14860282132021,14867811226402),(14860282132021,14867811226402)⟩,⟨(9977466903179,9977495648678),(9977466903179,9977495648678)⟩,⟨(13306709124641,13320196466055),(13306709124641,13320196466055)⟩,⟨(101418137875816,101475244217744),(101482910636951,101540069203833)⟩⟩
private theorem minor310Cell7Weight41Corner3Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (655244241/5000000000 : ℝ)≤minorWeight p (227/200 : ℝ) (227/200 : ℝ) (12491/12500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight41Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (227/200:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (12491/12500:ℚ))
  have h0 : (((655244241/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight41Corner3.range
    (RatInterval.point (227/200:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (12491/12500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell7Weight41 (p x y z : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(8541/12500:ℚ), (12491/12500:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (655244241/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(391/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(8541/12500:ℚ), (12491/12500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell7Weight41Corner0Sound p hp) (minor310Cell7Weight41Corner1Sound p hp) (minor310Cell7Weight41Corner2Sound p hp) (minor310Cell7Weight41Corner3Sound p hp)


private theorem minor310Cell7Weight42First (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (11293/25000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(173/100 : ℝ)^p) (11293/25000 : ℝ) := by
  let v0 : ℝ := (173/100 : ℝ)
  have h0 : (⟨(173/100:ℚ), (173/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (173/100:ℚ)
  let v2 : ℝ := (11293/25000 : ℝ)
  have h2 : (⟨(11293/25000:ℚ), (11293/25000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (11293/25000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(141/125:ℚ), (283/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(516/125:ℚ), (1033/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (166518015683/2000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (11293/25000:ℚ) (829947667218,832590078415)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(55540298635699/10000000000000:ℚ), (1739443860347/312500000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (55540298635699,55662203531104)) (right:=powerIntervalFromScaled (173/100:ℚ) (55540298635699,55662203531104)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(55540298635699/10000000000000:ℚ), (56494793609519/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(15662364215267/2500000000000:ℚ), (7994013295747/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(414973833609/5000000000000:ℚ), (166518015683/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (11293/25000:ℚ) (829947667218,832590078415)) (right:=powerIntervalFromScaled (11293/25000:ℚ) (829947667218,832590078415)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(137040958811/400000000000:ℚ), (3440262204011/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(59209194657057/10000000000000:ℚ), (60526082395701/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (59209194657057/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell7Weight42Second (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((11293/25000 : ℝ)^p+(173/100 : ℝ)^p) (11293/25000 : ℝ) := by
  let v0 : ℝ := (11293/25000 : ℝ)
  have h0 : (⟨(11293/25000:ℚ), (11293/25000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (11293/25000:ℚ)
  let v2 : ℝ := (173/100 : ℝ)
  have h2 : (⟨(173/100:ℚ), (173/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (173/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(141/125:ℚ), (283/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(516/125:ℚ), (1033/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(414973833609/5000000000000:ℚ), (166518015683/2000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (11293/25000:ℚ) (829947667218,832590078415)) (right:=powerIntervalFromScaled (11293/25000:ℚ) (829947667218,832590078415)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(55540298635699/10000000000000:ℚ), (1739443860347/312500000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (55540298635699,55662203531104)) (right:=powerIntervalFromScaled (173/100:ℚ) (55540298635699,55662203531104)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(56370246302917/10000000000000:ℚ), (56494793609519/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(6358563782969/1000000000000:ℚ), (7994013295747/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(137040958811/400000000000:ℚ), (3440262204011/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(60145375625679/10000000000000:ℚ), (60526082395701/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (60145375625679/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell7Weight42Data : MinorBoxPowers := ⟨⟨(829947667218,832590078415),(829947667218,832590078415)⟩,⟨(829947667218,832590078415),(829947667218,832590078415)⟩,⟨(55540298635699,55662203531104),(55540298635699,55662203531104)⟩,⟨(1654337595115,1664888619749),(1654337595115,1664888619749)⟩,⟨(187352827556509,187486279816042),(188053365475655,188187487392434)⟩⟩

private theorem minor310Cell7Weight42 (p x y z : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (11293/25000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (11293/25000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(173/100 : ℝ)^p) : minorWeight p x y z≤(88863811/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(391/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (11293/25000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (11293/25000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(173/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell7Weight42First p hp y hy)
  have boundY : minorWeight p (11293/25000 : ℝ) y (173/100 : ℝ)≤minorWeight p (11293/25000 : ℝ) (11293/25000 : ℝ) (173/100 : ℝ) := by
    rw [minorWeight_swap p (11293/25000 : ℝ) y,minorWeight_swap p (11293/25000 : ℝ) (11293/25000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(11293/25000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell7Weight42Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell7Weight42Data) (by decide +kernel) hp
    (RatInterval.point_contains (11293/25000:ℚ)) (RatInterval.point_contains (11293/25000:ℚ)) (RatInterval.point_contains (173/100:ℚ))
  have exactUpper : ((minor310Cell7Weight42Data.range (RatInterval.point (11293/25000:ℚ)) (RatInterval.point (11293/25000:ℚ)) (RatInterval.point (173/100:ℚ))).hi:ℝ)≤
      (((88863811/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell7Weight43First (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (11293/25000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (11293/25000 : ℝ)
  have h2 : (⟨(11293/25000:ℚ), (11293/25000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (11293/25000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(141/125:ℚ), (283/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(516/125:ℚ), (1033/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(55540298635699/10000000000000:ℚ), (130338579865701/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (55540298635699,55662203531104)) (right:=powerIntervalFromScaled (227/100:ℚ) (129911884085073,130338579865701)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(55540298635699/10000000000000:ℚ), (130338579865703/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(15662364215267/2500000000000:ℚ), (18442909050997/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(414973833609/5000000000000:ℚ), (166518015683/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (11293/25000:ℚ) (829947667218,832590078415)) (right:=powerIntervalFromScaled (11293/25000:ℚ) (829947667218,832590078415)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(137040958811/400000000000:ℚ), (3440262204011/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(59209194657057/10000000000000:ℚ), (144117248437701/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (59209194657057/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell7Weight43Second (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((11293/25000 : ℝ)^p+(0 : ℝ)^p) (173/100 : ℝ)≤0 := by
  let v0 : ℝ := (11293/25000 : ℝ)
  have h0 : (⟨(11293/25000:ℚ), (11293/25000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (11293/25000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (173/100 : ℝ)
  have h4 : (⟨(173/100:ℚ), (173/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (173/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(141/125:ℚ), (283/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(516/125:ℚ), (1033/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(414973833609/5000000000000:ℚ), (166518015683/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (11293/25000:ℚ) (829947667218,832590078415)) (right:=powerIntervalFromScaled (11293/25000:ℚ) (829947667218,832590078415)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(414973833609/5000000000000:ℚ), (832590078417/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(936180968621/10000000000000:ℚ), (942491968769/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(55540298635699/10000000000000:ℚ), (1739443860347/312500000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (55540298635699,55662203531104)) (right:=powerIntervalFromScaled (173/100:ℚ) (55540298635699,55662203531104)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(45854070553633/2000000000000:ℚ), (114998112495261/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-229060044021901/10000000000000:ℚ), (-57081965199849/2500000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-57081965199849/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell7Weight43Data : MinorBoxPowers := ⟨⟨(829947667218,832590078415),(829947667218,832590078415)⟩,⟨(55540298635699,55662203531104),(55540298635699,55662203531104)⟩,⟨(0,2),(0,2)⟩,⟨(7564500542834,7571964979757),(7564500542834,7571964979757)⟩,⟨(182807659223231,182936782254955),(183486852852072,183616621078707)⟩⟩

private theorem minor310Cell7Weight43 (p x y z : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (11293/25000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (11293/25000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(16568157/400000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(391/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (11293/25000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell7Weight43First p hp y hy)
  have boundY : minorWeight p (11293/25000 : ℝ) y (0 : ℝ)≤minorWeight p (11293/25000 : ℝ) (173/100 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (11293/25000 : ℝ) y,minorWeight_swap p (11293/25000 : ℝ) (173/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(173/100 : ℝ)) (by norm_num : 0≤(11293/25000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell7Weight43Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell7Weight43Data) (by decide +kernel) hp
    (RatInterval.point_contains (11293/25000:ℚ)) (RatInterval.point_contains (173/100:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell7Weight43Data.range (RatInterval.point (11293/25000:ℚ)) (RatInterval.point (173/100:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((16568157/400000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell7Weight44Corner0 : MinorBoxPowers := ⟨⟨(3743416187600,3748116748271),(3743416187600,3748116748271)⟩,⟨(3743416187600,3748116748271),(3743416187600,3748116748271)⟩,⟨(42380387717544,42458722868695),(42380387717544,42458722868695)⟩,⟨(4915098787105,4927450192565),(4915098787105,4927450192565)⟩,⟨(148779683235292,148877320066399),(149219787975563,149317820793917)⟩⟩
private theorem minor310Cell7Weight44Corner0Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (150847901/5000000000 : ℝ)≤minorWeight p (4567/6250 : ℝ) (4567/6250 : ℝ) (9917/6250 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight44Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (4567/6250:ℚ))
    (RatInterval.point_contains (4567/6250:ℚ)) (RatInterval.point_contains (9917/6250:ℚ))
  have h0 : (((150847901/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight44Corner0.range
    (RatInterval.point (4567/6250:ℚ)) (RatInterval.point (4567/6250:ℚ))
    (RatInterval.point (9917/6250:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight44Corner1 : MinorBoxPowers := ⟨⟨(3743416187600,3748116748271),(3743416187600,3748116748271)⟩,⟨(42380387717544,42458722868695),(42380387717544,42458722868695)⟩,⟨(42380387717544,42458722868695),(42380387717544,42458722868695)⟩,⟨(11816135302572,11823129880241),(11816135302572,11823129880241)⟩,⟨(390112511449434,390459970629343),(391308450341319,391657266002780)⟩⟩
private theorem minor310Cell7Weight44Corner1Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (150847901/5000000000 : ℝ)≤minorWeight p (4567/6250 : ℝ) (9917/6250 : ℝ) (9917/6250 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight44Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (4567/6250:ℚ))
    (RatInterval.point_contains (9917/6250:ℚ)) (RatInterval.point_contains (9917/6250:ℚ))
  have h0 : (((150847901/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight44Corner1.range
    (RatInterval.point (4567/6250:ℚ)) (RatInterval.point (9917/6250:ℚ))
    (RatInterval.point (9917/6250:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight44Corner2 : MinorBoxPowers := ⟨⟨(42380387717544,42458722868695),(42380387717544,42458722868695)⟩,⟨(3743416187600,3748116748271),(3743416187600,3748116748271)⟩,⟨(42380387717544,42458722868695),(42380387717544,42458722868695)⟩,⟨(11816135302572,11823129880241),(11816135302572,11823129880241)⟩,⟨(390112511449434,390459970629343),(391308450341319,391657266002780)⟩⟩
private theorem minor310Cell7Weight44Corner2Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (150847901/5000000000 : ℝ)≤minorWeight p (9917/6250 : ℝ) (4567/6250 : ℝ) (9917/6250 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight44Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (9917/6250:ℚ))
    (RatInterval.point_contains (4567/6250:ℚ)) (RatInterval.point_contains (9917/6250:ℚ))
  have h0 : (((150847901/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight44Corner2.range
    (RatInterval.point (9917/6250:ℚ)) (RatInterval.point (4567/6250:ℚ))
    (RatInterval.point (9917/6250:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight44Corner3 : MinorBoxPowers := ⟨⟨(42380387717544,42458722868695),(42380387717544,42458722868695)⟩,⟨(42380387717544,42458722868695),(42380387717544,42458722868695)⟩,⟨(42380387717544,42458722868695),(42380387717544,42458722868695)⟩,⟨(28335355616467,28440201554389),(28335355616467,28440201554389)⟩,⟨(717033908961966,717778699188576),(719262308103953,720009955866693)⟩⟩
private theorem minor310Cell7Weight44Corner3Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (150847901/5000000000 : ℝ)≤minorWeight p (9917/6250 : ℝ) (9917/6250 : ℝ) (9917/6250 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight44Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (9917/6250:ℚ))
    (RatInterval.point_contains (9917/6250:ℚ)) (RatInterval.point_contains (9917/6250:ℚ))
  have h0 : (((150847901/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight44Corner3.range
    (RatInterval.point (9917/6250:ℚ)) (RatInterval.point (9917/6250:ℚ))
    (RatInterval.point (9917/6250:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell7Weight44 (p x y z : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(4567/6250:ℚ), (9917/6250:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(4567/6250:ℚ), (9917/6250:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(4567/6250:ℚ), (9917/6250:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (150847901/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(391/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(4567/6250:ℚ), (9917/6250:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell7Weight44Corner0Sound p hp) (minor310Cell7Weight44Corner1Sound p hp) (minor310Cell7Weight44Corner2Sound p hp) (minor310Cell7Weight44Corner3Sound p hp)


private def minor310Cell7Weight45Corner0 : MinorBoxPowers := ⟨⟨(2807846457738,2812404987737),(2807846457738,2812404987737)⟩,⟨(6010907922703,6014816738365),(6010907922703,6014816738365)⟩,⟨(15483275613923,15491933924602),(15483275613923,15491933924602)⟩,⟨(5256874238104,5268832784288),(5256874238104,5268832784288)⟩,⟨(44462906021496,44479029127340),(44515567762316,44531722772655)⟩⟩
private theorem minor310Cell7Weight45Corner0Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (238999771/2500000000 : ℝ)≤minorWeight p (12499/18750 : ℝ) (17/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight45Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (12499/18750:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((238999771/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight45Corner0.range
    (RatInterval.point (12499/18750:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight45Corner1 : MinorBoxPowers := ⟨⟨(2807846457738,2812404987737),(2807846457738,2812404987737)⟩,⟨(15483275613923,15491933924602),(15483275613923,15491933924602)⟩,⟨(15483275613923,15491933924602),(15483275613923,15491933924602)⟩,⟨(7401765447642,7409638690760),(7401765447642,7409638690760)⟩,⟨(77301766025447,77340189929860),(77385912736346,77424398934882)⟩⟩
private theorem minor310Cell7Weight45Corner1Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (238999771/2500000000 : ℝ)≤minorWeight p (12499/18750 : ℝ) (23/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight45Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (12499/18750:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((238999771/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight45Corner1.range
    (RatInterval.point (12499/18750:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight45Corner2 : MinorBoxPowers := ⟨⟨(10507325970686,10507990931224),(10507325970686,10507990931224)⟩,⟨(6010907922703,6014816738365),(6010907922703,6014816738365)⟩,⟨(15483275613923,15491933924602),(15483275613923,15491933924602)⟩,⟨(8469935316987,8474906868312),(8469935316987,8474906868312)⟩,⟨(70605969336964,70639509848798),(70655031759315,70688607508994)⟩⟩
private theorem minor310Cell7Weight45Corner2Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (238999771/2500000000 : ℝ)≤minorWeight p (19049/18750 : ℝ) (17/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight45Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (19049/18750:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((238999771/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight45Corner2.range
    (RatInterval.point (19049/18750:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight45Corner3 : MinorBoxPowers := ⟨⟨(10507325970686,10507990931224),(10507325970686,10507990931224)⟩,⟨(15483275613923,15491933924602),(15483275613923,15491933924602)⟩,⟨(15483275613923,15491933924602),(15483275613923,15491933924602)⟩,⟨(11918388835431,11925808328955),(11918388835431,11925808328955)⟩,⟨(109156848672158,109220264018470),(109236383418554,109299864315243)⟩⟩
private theorem minor310Cell7Weight45Corner3Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (238999771/2500000000 : ℝ)≤minorWeight p (19049/18750 : ℝ) (23/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight45Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (19049/18750:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((238999771/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight45Corner3.range
    (RatInterval.point (19049/18750:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell7Weight45 (p x y z : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(12499/18750:ℚ), (19049/18750:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (238999771/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(391/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell7Weight45Corner0Sound p hp) (minor310Cell7Weight45Corner1Sound p hp) (minor310Cell7Weight45Corner2Sound p hp) (minor310Cell7Weight45Corner3Sound p hp)


private def minor310Cell7Weight46Corner0 : MinorBoxPowers := ⟨⟨(6010907922703,6014816738365),(6010907922703,6014816738365)⟩,⟨(6010907922703,6014816738365),(6010907922703,6014816738365)⟩,⟨(10507325970686,10507990931224),(10507325970686,10507990931224)⟩,⟨(6921567328978,6930572267306),(6921567328978,6930572267306)⟩,⟨(39148873445552,39161858354220),(39173644666890,39186643814667)⟩⟩
private theorem minor310Cell7Weight46Corner0Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (627024787/5000000000 : ℝ)≤minorWeight p (17/20 : ℝ) (17/20 : ℝ) (19049/18750 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight46Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (17/20:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (19049/18750:ℚ))
  have h0 : (((627024787/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight46Corner0.range
    (RatInterval.point (17/20:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (19049/18750:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight46Corner1 : MinorBoxPowers := ⟨⟨(6010907922703,6014816738365),(6010907922703,6014816738365)⟩,⟨(15483275613923,15491933924602),(15483275613923,15491933924602)⟩,⟨(10507325970686,10507990931224),(10507325970686,10507990931224)⟩,⟨(9745680717984,9746567887687),(9745680717984,9746567887687)⟩,⟨(70605969336964,70639509848798),(70655031759315,70688607508994)⟩⟩
private theorem minor310Cell7Weight46Corner1Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (627024787/5000000000 : ℝ)≤minorWeight p (17/20 : ℝ) (23/20 : ℝ) (19049/18750 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight46Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (17/20:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (19049/18750:ℚ))
  have h0 : (((627024787/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight46Corner1.range
    (RatInterval.point (17/20:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (19049/18750:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight46Corner2 : MinorBoxPowers := ⟨⟨(15483275613923,15491933924602),(15483275613923,15491933924602)⟩,⟨(6010907922703,6014816738365),(6010907922703,6014816738365)⟩,⟨(10507325970686,10507990931224),(10507325970686,10507990931224)⟩,⟨(9745680717984,9746567887687),(9745680717984,9746567887687)⟩,⟨(70605969336964,70639509848798),(70655031759315,70688607508994)⟩⟩
private theorem minor310Cell7Weight46Corner2Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (627024787/5000000000 : ℝ)≤minorWeight p (23/20 : ℝ) (17/20 : ℝ) (19049/18750 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight46Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (23/20:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (19049/18750:ℚ))
  have h0 : (((627024787/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight46Corner2.range
    (RatInterval.point (23/20:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (19049/18750:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight46Corner3 : MinorBoxPowers := ⟨⟨(15483275613923,15491933924602),(15483275613923,15491933924602)⟩,⟨(15483275613923,15491933924602),(15483275613923,15491933924602)⟩,⟨(10507325970686,10507990931224),(10507325970686,10507990931224)⟩,⟨(13706744829341,13722078850445),(13706744829341,13722078850445)⟩,⟨(109156848672158,109220264018470),(109236383418554,109299864315243)⟩⟩
private theorem minor310Cell7Weight46Corner3Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (627024787/5000000000 : ℝ)≤minorWeight p (23/20 : ℝ) (23/20 : ℝ) (19049/18750 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight46Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (23/20:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (19049/18750:ℚ))
  have h0 : (((627024787/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight46Corner3.range
    (RatInterval.point (23/20:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (19049/18750:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell7Weight46 (p x y z : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(12499/18750:ℚ), (19049/18750:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (627024787/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(391/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(12499/18750:ℚ), (19049/18750:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell7Weight46Corner0Sound p hp) (minor310Cell7Weight46Corner1Sound p hp) (minor310Cell7Weight46Corner2Sound p hp) (minor310Cell7Weight46Corner3Sound p hp)


private theorem minor310Cell7Weight47First (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (18127/37500:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(17/10 : ℝ)^p) (18127/37500 : ℝ) := by
  let v0 : ℝ := (17/10 : ℝ)
  have h0 : (⟨(17/10:ℚ), (17/10:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17/10:ℚ)
  let v2 : ℝ := (18127/37500 : ℝ)
  have h2 : (⟨(18127/37500:ℚ), (18127/37500:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (18127/37500:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(141/125:ℚ), (283/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(516/125:ℚ), (1033/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (1029138246473/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (18127/37500:ℚ) (1026150112539,1029138246473)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(26291431345821/5000000000000:ℚ), (52694589029867/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (52582862691642,52694589029867)) (right:=powerIntervalFromScaled (17/10:ℚ) (52582862691642,52694589029867)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(26291431345821/5000000000000:ℚ), (2686186363817/500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(14828367279043/2500000000000:ℚ), (60815259276817/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(1026150112539/10000000000000:ℚ), (1029138246473/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (18127/37500:ℚ) (1026150112539,1029138246473)) (right:=powerIntervalFromScaled (18127/37500:ℚ) (1026150112539,1029138246473)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(52949345807/125000000000:ℚ), (4252399234427/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(11012213976349/2000000000000:ℚ), (56579311612257/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (11012213976349/2000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell7Weight47Second (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((18127/37500 : ℝ)^p+(17/10 : ℝ)^p) (18127/37500 : ℝ) := by
  let v0 : ℝ := (18127/37500 : ℝ)
  have h0 : (⟨(18127/37500:ℚ), (18127/37500:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (18127/37500:ℚ)
  let v2 : ℝ := (17/10 : ℝ)
  have h2 : (⟨(17/10:ℚ), (17/10:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17/10:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(141/125:ℚ), (283/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(516/125:ℚ), (1033/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(1026150112539/10000000000000:ℚ), (1029138246473/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (18127/37500:ℚ) (1026150112539,1029138246473)) (right:=powerIntervalFromScaled (18127/37500:ℚ) (1026150112539,1029138246473)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(26291431345821/5000000000000:ℚ), (52694589029867/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (52582862691642,52694589029867)) (right:=powerIntervalFromScaled (17/10:ℚ) (52582862691642,52694589029867)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(53609012804181/10000000000000:ℚ), (2686186363817/500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(15117741610779/2500000000000:ℚ), (60815259276817/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(52949345807/125000000000:ℚ), (4252399234427/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(56218567208689/10000000000000:ℚ), (56579311612257/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (56218567208689/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell7Weight47Data : MinorBoxPowers := ⟨⟨(1026150112539,1029138246473),(1026150112539,1029138246473)⟩,⟨(1026150112539,1029138246473),(1026150112539,1029138246473)⟩,⟨(52582862691642,52694589029867),(52582862691642,52694589029867)⟩,⟨(1928604279617,1939852767723),(1928604279617,1939852767723)⟩,⟨(173452155609491,173572454915876),(174080503575950,174201391741432)⟩⟩

private theorem minor310Cell7Weight47 (p x y z : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (18127/37500:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (18127/37500:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(17/10 : ℝ)^p) : minorWeight p x y z≤(111837917/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(391/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (18127/37500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (18127/37500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(17/10 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell7Weight47First p hp y hy)
  have boundY : minorWeight p (18127/37500 : ℝ) y (17/10 : ℝ)≤minorWeight p (18127/37500 : ℝ) (18127/37500 : ℝ) (17/10 : ℝ) := by
    rw [minorWeight_swap p (18127/37500 : ℝ) y,minorWeight_swap p (18127/37500 : ℝ) (18127/37500 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(18127/37500 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell7Weight47Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell7Weight47Data) (by decide +kernel) hp
    (RatInterval.point_contains (18127/37500:ℚ)) (RatInterval.point_contains (18127/37500:ℚ)) (RatInterval.point_contains (17/10:ℚ))
  have exactUpper : ((minor310Cell7Weight47Data.range (RatInterval.point (18127/37500:ℚ)) (RatInterval.point (18127/37500:ℚ)) (RatInterval.point (17/10:ℚ))).hi:ℝ)≤
      (((111837917/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private theorem minor310Cell7Weight48First (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (18127/37500 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (18127/37500 : ℝ)
  have h2 : (⟨(18127/37500:ℚ), (18127/37500:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (18127/37500:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(141/125:ℚ), (283/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(516/125:ℚ), (1033/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(26291431345821/5000000000000:ℚ), (135809947836859/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (52582862691642,52694589029867)) (right:=powerIntervalFromScaled (23/10:ℚ) (135358231354091,135809947836859)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(26291431345821/5000000000000:ℚ), (135809947836861/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(14828367279043/2500000000000:ℚ), (153736860951327/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(1026150112539/10000000000000:ℚ), (1029138246473/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (18127/37500:ℚ) (1026150112539,1029138246473)) (right:=powerIntervalFromScaled (18127/37500:ℚ) (1026150112539,1029138246473)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(52949345807/125000000000:ℚ), (4252399234427/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(11012213976349/2000000000000:ℚ), (149500913286767/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (11012213976349/2000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell7Weight48Second (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((18127/37500 : ℝ)^p+(0 : ℝ)^p) (17/10 : ℝ)≤0 := by
  let v0 : ℝ := (18127/37500 : ℝ)
  have h0 : (⟨(18127/37500:ℚ), (18127/37500:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (18127/37500:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (17/10 : ℝ)
  have h4 : (⟨(17/10:ℚ), (17/10:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17/10:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(141/125:ℚ), (283/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(516/125:ℚ), (1033/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(1026150112539/10000000000000:ℚ), (1029138246473/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (18127/37500:ℚ) (1026150112539,1029138246473)) (right:=powerIntervalFromScaled (18127/37500:ℚ) (1026150112539,1029138246473)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(1026150112539/10000000000000:ℚ), (41165529859/400000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(1157497326943/10000000000000:ℚ), (116498449501/1000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(26291431345821/5000000000000:ℚ), (52694589029867/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (52582862691642,52694589029867)) (right:=powerIntervalFromScaled (17/10:ℚ) (52582862691642,52694589029867)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(108531028595549/5000000000000:ℚ), (217734041871411/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-54144136136117/2500000000000:ℚ), (-26987134087011/1250000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-26987134087011/1250000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell7Weight48Data : MinorBoxPowers := ⟨⟨(1026150112539,1029138246473),(1026150112539,1029138246473)⟩,⟨(52582862691642,52694589029867),(52582862691642,52694589029867)⟩,⟨(0,2),(0,2)⟩,⟨(8007367150736,8013657329611),(8007367150736,8013657329611)⟩,⟨(168013170628000,168128396119060),(168617715114941,168733502471368)⟩⟩

private theorem minor310Cell7Weight48 (p x y z : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (18127/37500:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (18127/37500:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(23848301/500000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(391/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (18127/37500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell7Weight48First p hp y hy)
  have boundY : minorWeight p (18127/37500 : ℝ) y (0 : ℝ)≤minorWeight p (18127/37500 : ℝ) (17/10 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (18127/37500 : ℝ) y,minorWeight_swap p (18127/37500 : ℝ) (17/10 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(17/10 : ℝ)) (by norm_num : 0≤(18127/37500 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell7Weight48Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell7Weight48Data) (by decide +kernel) hp
    (RatInterval.point_contains (18127/37500:ℚ)) (RatInterval.point_contains (17/10:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell7Weight48Data.range (RatInterval.point (18127/37500:ℚ)) (RatInterval.point (17/10:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((23848301/500000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell7Weight49Corner0 : MinorBoxPowers := ⟨⟨(3044400367794,3049027952698),(3044400367794,3049027952698)⟩,⟨(3044400367794,3049027952698),(3044400367794,3049027952698)⟩,⟨(46402610236772,46493770460568),(46402610236772,46493770460568)⟩,⟨(4232955251794,4245833483897),(4232955251794,4245833483897)⟩,⟨(162169528325325,162279350280165),(162691146078146,162801448310871)⟩⟩
private theorem minor310Cell7Weight49Corner0Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (126508497/5000000000 : ℝ)≤minorWeight p (6413/9375 : ℝ) (6413/9375 : ℝ) (15313/9375 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight49Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (6413/9375:ℚ))
    (RatInterval.point_contains (6413/9375:ℚ)) (RatInterval.point_contains (15313/9375:ℚ))
  have h0 : (((126508497/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight49Corner0.range
    (RatInterval.point (6413/9375:ℚ)) (RatInterval.point (6413/9375:ℚ))
    (RatInterval.point (15313/9375:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight49Corner1 : MinorBoxPowers := ⟨⟨(3044400367794,3049027952698),(3044400367794,3049027952698)⟩,⟨(46402610236772,46493770460568),(46402610236772,46493770460568)⟩,⟨(46402610236772,46493770460568),(46402610236772,46493770460568)⟩,⟨(11333025807794,11338055893992),(11333025807794,11338055893992)⟩,⟨(446039300544292,446451104973872),(447502084584623,447915595873530)⟩⟩
private theorem minor310Cell7Weight49Corner1Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (126508497/5000000000 : ℝ)≤minorWeight p (6413/9375 : ℝ) (15313/9375 : ℝ) (15313/9375 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight49Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (6413/9375:ℚ))
    (RatInterval.point_contains (15313/9375:ℚ)) (RatInterval.point_contains (15313/9375:ℚ))
  have h0 : (((126508497/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight49Corner1.range
    (RatInterval.point (6413/9375:ℚ)) (RatInterval.point (15313/9375:ℚ))
    (RatInterval.point (15313/9375:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight49Corner2 : MinorBoxPowers := ⟨⟨(46402610236772,46493770460568),(46402610236772,46493770460568)⟩,⟨(3044400367794,3049027952698),(3044400367794,3049027952698)⟩,⟨(46402610236772,46493770460568),(46402610236772,46493770460568)⟩,⟨(11333025807794,11338055893992),(11333025807794,11338055893992)⟩,⟨(446039300544292,446451104973872),(447502084584623,447915595873530)⟩⟩
private theorem minor310Cell7Weight49Corner2Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (126508497/5000000000 : ℝ)≤minorWeight p (15313/9375 : ℝ) (6413/9375 : ℝ) (15313/9375 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight49Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (15313/9375:ℚ))
    (RatInterval.point_contains (6413/9375:ℚ)) (RatInterval.point_contains (15313/9375:ℚ))
  have h0 : (((126508497/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight49Corner2.range
    (RatInterval.point (15313/9375:ℚ)) (RatInterval.point (6413/9375:ℚ))
    (RatInterval.point (15313/9375:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight49Corner3 : MinorBoxPowers := ⟨⟨(46402610236772,46493770460568),(46402610236772,46493770460568)⟩,⟨(46402610236772,46493770460568),(46402610236772,46493770460568)⟩,⟨(46402610236772,46493770460568),(46402610236772,46493770460568)⟩,⟨(30250238132820,30369211061408),(30250238132820,30369211061408)⟩,⟨(835037453644722,835935761002480),(837795792377302,838697739138661)⟩⟩
private theorem minor310Cell7Weight49Corner3Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (126508497/5000000000 : ℝ)≤minorWeight p (15313/9375 : ℝ) (15313/9375 : ℝ) (15313/9375 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight49Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (15313/9375:ℚ))
    (RatInterval.point_contains (15313/9375:ℚ)) (RatInterval.point_contains (15313/9375:ℚ))
  have h0 : (((126508497/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight49Corner3.range
    (RatInterval.point (15313/9375:ℚ)) (RatInterval.point (15313/9375:ℚ))
    (RatInterval.point (15313/9375:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell7Weight49 (p x y z : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(6413/9375:ℚ), (15313/9375:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(6413/9375:ℚ), (15313/9375:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(6413/9375:ℚ), (15313/9375:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (126508497/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(391/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(6413/9375:ℚ), (15313/9375:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell7Weight49Corner0Sound p hp) (minor310Cell7Weight49Corner1Sound p hp) (minor310Cell7Weight49Corner2Sound p hp) (minor310Cell7Weight49Corner3Sound p hp)


private def minor310Cell7Weight50Corner0 : MinorBoxPowers := ⟨⟨(2593779308597,2598253437567),(2593779308597,2598253437567)⟩,⟨(5684889679394,5688991636625),(5684889679394,5688991636625)⟩,⟨(16123803416266,16133656204558),(16123803416266,16133656204558)⟩,⟨(5006412961116,5018667383150),(5006412961116,5018667383150)⟩,⟨(44772128387204,44788439048095),(44828957761630,44845302948274)⟩⟩
private theorem minor310Cell7Weight50Corner0Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (178926273/2000000000 : ℝ)≤minorWeight p (24373/37500 : ℝ) (167/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight50Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (24373/37500:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((178926273/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight50Corner0.range
    (RatInterval.point (24373/37500:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight50Corner1 : MinorBoxPowers := ⟨⟨(2593779308597,2598253437567),(2593779308597,2598253437567)⟩,⟨(16123803416266,16133656204558),(16123803416266,16133656204558)⟩,⟨(16123803416266,16133656204558),(16123803416266,16133656204558)⟩,⟨(7298918719881,7307043837348),(7298918719881,7307043837348)⟩,⟨(81449174242178,81490694522917),(81544176380986,81585768200400)⟩⟩
private theorem minor310Cell7Weight50Corner1Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (178926273/2000000000 : ℝ)≤minorWeight p (24373/37500 : ℝ) (233/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight50Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (24373/37500:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((178926273/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight50Corner1.range
    (RatInterval.point (24373/37500:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight50Corner2 : MinorBoxPowers := ⟨⟨(11055979241446,11057398602127),(11055979241446,11057398602127)⟩,⟨(5684889679394,5688991636625),(5684889679394,5688991636625)⟩,⟨(16123803416266,16133656204558),(16123803416266,16133656204558)⟩,⟨(8455252837854,8460267638228),(8455252837854,8460267638228)⟩,⟨(73835262333044,73871139619715),(73893309643522,73929229253094)⟩⟩
private theorem minor310Cell7Weight50Corner2Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (178926273/2000000000 : ℝ)≤minorWeight p (38723/37500 : ℝ) (167/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight50Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (38723/37500:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((178926273/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight50Corner2.range
    (RatInterval.point (38723/37500:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight50Corner3 : MinorBoxPowers := ⟨⟨(11055979241446,11057398602127),(11055979241446,11057398602127)⟩,⟨(16123803416266,16133656204558),(16123803416266,16133656204558)⟩,⟨(16123803416266,16133656204558),(16123803416266,16133656204558)⟩,⟨(12317920632832,12327030090981),(12317920632832,12327030090981)⟩,⟨(117369550711916,117439807333888),(117465775657837,117536113284403)⟩⟩
private theorem minor310Cell7Weight50Corner3Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (178926273/2000000000 : ℝ)≤minorWeight p (38723/37500 : ℝ) (233/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight50Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (38723/37500:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((178926273/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight50Corner3.range
    (RatInterval.point (38723/37500:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell7Weight50 (p x y z : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(24373/37500:ℚ), (38723/37500:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (178926273/2000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(391/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell7Weight50Corner0Sound p hp) (minor310Cell7Weight50Corner1Sound p hp) (minor310Cell7Weight50Corner2Sound p hp) (minor310Cell7Weight50Corner3Sound p hp)


private def minor310Cell7Weight51Corner0 : MinorBoxPowers := ⟨⟨(5684889679394,5688991636625),(5684889679394,5688991636625)⟩,⟨(5684889679394,5688991636625),(5684889679394,5688991636625)⟩,⟨(11055979241446,11057398602127),(11055979241446,11057398602127)⟩,⟨(6648109751990,6657707159112),(6648109751990,6657707159112)⟩,⟨(38847479510076,38860291476045),(38875494508550,38888322525892)⟩⟩
private theorem minor310Cell7Weight51Corner0Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (18762037/156250000 : ℝ)≤minorWeight p (167/200 : ℝ) (167/200 : ℝ) (38723/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight51Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (167/200:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (38723/37500:ℚ))
  have h0 : (((18762037/156250000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight51Corner0.range
    (RatInterval.point (167/200:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (38723/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight51Corner1 : MinorBoxPowers := ⟨⟨(5684889679394,5688991636625),(5684889679394,5688991636625)⟩,⟨(16123803416266,16133656204558),(16123803416266,16133656204558)⟩,⟨(11055979241446,11057398602127),(11055979241446,11057398602127)⟩,⟨(9692371184219,9693441376729),(9692371184219,9693441376729)⟩,⟨(73835262333044,73871139619715),(73893309643522,73929229253094)⟩⟩
private theorem minor310Cell7Weight51Corner1Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (18762037/156250000 : ℝ)≤minorWeight p (167/200 : ℝ) (233/200 : ℝ) (38723/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight51Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (167/200:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (38723/37500:ℚ))
  have h0 : (((18762037/156250000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight51Corner1.range
    (RatInterval.point (167/200:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (38723/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight51Corner2 : MinorBoxPowers := ⟨⟨(16123803416266,16133656204558),(16123803416266,16133656204558)⟩,⟨(5684889679394,5688991636625),(5684889679394,5688991636625)⟩,⟨(11055979241446,11057398602127),(11055979241446,11057398602127)⟩,⟨(9692371184219,9693441376729),(9692371184219,9693441376729)⟩,⟨(73835262333044,73871139619715),(73893309643522,73929229253094)⟩⟩
private theorem minor310Cell7Weight51Corner2Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (18762037/156250000 : ℝ)≤minorWeight p (233/200 : ℝ) (167/200 : ℝ) (38723/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight51Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (233/200:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (38723/37500:ℚ))
  have h0 : (((18762037/156250000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight51Corner2.range
    (RatInterval.point (233/200:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (38723/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight51Corner3 : MinorBoxPowers := ⟨⟨(16123803416266,16133656204558),(16123803416266,16133656204558)⟩,⟨(16123803416266,16133656204558),(16123803416266,16133656204558)⟩,⟨(11055979241446,11057398602127),(11055979241446,11057398602127)⟩,⟨(14113388209851,14130642043716),(14113388209851,14130642043716)⟩,⟨(117369550711916,117439807333888),(117465775657837,117536113284403)⟩⟩
private theorem minor310Cell7Weight51Corner3Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (18762037/156250000 : ℝ)≤minorWeight p (233/200 : ℝ) (233/200 : ℝ) (38723/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight51Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (233/200:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (38723/37500:ℚ))
  have h0 : (((18762037/156250000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight51Corner3.range
    (RatInterval.point (233/200:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (38723/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell7Weight51 (p x y z : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(24373/37500:ℚ), (38723/37500:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (18762037/156250000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(391/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(24373/37500:ℚ), (38723/37500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell7Weight51Corner0Sound p hp) (minor310Cell7Weight51Corner1Sound p hp) (minor310Cell7Weight51Corner2Sound p hp) (minor310Cell7Weight51Corner3Sound p hp)


private theorem minor310Cell7Weight52First (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (38629/75000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(167/100 : ℝ)^p) (38629/75000 : ℝ) := by
  let v0 : ℝ := (167/100 : ℝ)
  have h0 : (⟨(167/100:ℚ), (167/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (167/100:ℚ)
  let v2 : ℝ := (38629/75000 : ℝ)
  have h2 : (⟨(38629/75000:ℚ), (38629/75000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (38629/75000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(141/125:ℚ), (283/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(516/125:ℚ), (1033/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (1255086587363/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (38629/75000:ℚ) (1251760079873,1255086587363)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(49734427347469/10000000000000:ℚ), (12459138003277/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (49734427347469,49836552013108)) (right:=powerIntervalFromScaled (167/100:ℚ) (49734427347469,49836552013108)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(49734427347469/10000000000000:ℚ), (51091638600471/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(11220086809589/2000000000000:ℚ), (28917867447867/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(1251760079873/10000000000000:ℚ), (1255086587363/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (38629/75000:ℚ) (1251760079873,1255086587363)) (right:=powerIntervalFromScaled (38629/75000:ℚ) (1251760079873,1255086587363)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1033453121943/2000000000000:ℚ), (648252222373/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(50914416268961/10000000000000:ℚ), (52668469286019/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (50914416268961/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell7Weight52Second (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((38629/75000 : ℝ)^p+(167/100 : ℝ)^p) (38629/75000 : ℝ) := by
  let v0 : ℝ := (38629/75000 : ℝ)
  have h0 : (⟨(38629/75000:ℚ), (38629/75000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (38629/75000:ℚ)
  let v2 : ℝ := (167/100 : ℝ)
  have h2 : (⟨(167/100:ℚ), (167/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (167/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(141/125:ℚ), (283/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(516/125:ℚ), (1033/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(1251760079873/10000000000000:ℚ), (1255086587363/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (38629/75000:ℚ) (1251760079873,1255086587363)) (right:=powerIntervalFromScaled (38629/75000:ℚ) (1251760079873,1255086587363)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(49734427347469/10000000000000:ℚ), (12459138003277/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (49734427347469,49836552013108)) (right:=powerIntervalFromScaled (167/100:ℚ) (49734427347469,49836552013108)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(25493093713671/5000000000000:ℚ), (51091638600471/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(57512419418041/10000000000000:ℚ), (28917867447867/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(1033453121943/2000000000000:ℚ), (648252222373/1250000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(52326401639057/10000000000000:ℚ), (52668469286019/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (52326401639057/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell7Weight52Data : MinorBoxPowers := ⟨⟨(1251760079873,1255086587363),(1251760079873,1255086587363)⟩,⟨(1251760079873,1255086587363),(1251760079873,1255086587363)⟩,⟨(49734427347469,49836552013108),(49734427347469,49836552013108)⟩,⟨(2226554786174,2238404489229),(2226554786174,2238404489229)⟩,⟨(160855905430731,160964519682219),(161419136694176,161528268444402)⟩⟩

private theorem minor310Cell7Weight52 (p x y z : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (38629/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (38629/75000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(167/100 : ℝ)^p) : minorWeight p x y z≤(139155879/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(391/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (38629/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (38629/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(167/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell7Weight52First p hp y hy)
  have boundY : minorWeight p (38629/75000 : ℝ) y (167/100 : ℝ)≤minorWeight p (38629/75000 : ℝ) (38629/75000 : ℝ) (167/100 : ℝ) := by
    rw [minorWeight_swap p (38629/75000 : ℝ) y,minorWeight_swap p (38629/75000 : ℝ) (38629/75000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(38629/75000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell7Weight52Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell7Weight52Data) (by decide +kernel) hp
    (RatInterval.point_contains (38629/75000:ℚ)) (RatInterval.point_contains (38629/75000:ℚ)) (RatInterval.point_contains (167/100:ℚ))
  have exactUpper : ((minor310Cell7Weight52Data.range (RatInterval.point (38629/75000:ℚ)) (RatInterval.point (38629/75000:ℚ)) (RatInterval.point (167/100:ℚ))).hi:ℝ)≤
      (((139155879/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell7Weight53First (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (38629/75000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (38629/75000 : ℝ)
  have h2 : (⟨(38629/75000:ℚ), (38629/75000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (38629/75000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(141/125:ℚ), (283/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(516/125:ℚ), (1033/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(49734427347469/10000000000000:ℚ), (141435602438203/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (49734427347469,49836552013108)) (right:=powerIntervalFromScaled (233/100:ℚ) (140957867543497,141435602438203)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(49734427347469/10000000000000:ℚ), (28287120487641/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(11220086809589/2000000000000:ℚ), (160105101960049/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(1251760079873/10000000000000:ℚ), (1255086587363/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (38629/75000:ℚ) (1251760079873,1255086587363)) (right:=powerIntervalFromScaled (38629/75000:ℚ) (1251760079873,1255086587363)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1033453121943/2000000000000:ℚ), (648252222373/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(50914416268961/10000000000000:ℚ), (77468918175167/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (50914416268961/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell7Weight53Second (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((38629/75000 : ℝ)^p+(0 : ℝ)^p) (167/100 : ℝ)≤0 := by
  let v0 : ℝ := (38629/75000 : ℝ)
  have h0 : (⟨(38629/75000:ℚ), (38629/75000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (38629/75000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (167/100 : ℝ)
  have h4 : (⟨(167/100:ℚ), (167/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (167/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(141/125:ℚ), (283/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(516/125:ℚ), (1033/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(1251760079873/10000000000000:ℚ), (1255086587363/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (38629/75000:ℚ) (1251760079873,1255086587363)) (right:=powerIntervalFromScaled (38629/75000:ℚ) (1251760079873,1255086587363)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(1251760079873/10000000000000:ℚ), (251017317473/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(88249085631/625000000000:ℚ), (710379008449/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(49734427347469/10000000000000:ℚ), (12459138003277/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (49734427347469,49836552013108)) (right:=powerIntervalFromScaled (167/100:ℚ) (49734427347469,49836552013108)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(12831482255647/625000000000:ℚ), (205924632918163/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-204512647548067/10000000000000:ℚ), (-101941479036727/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-101941479036727/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell7Weight53Data : MinorBoxPowers := ⟨⟨(1251760079873,1255086587363),(1251760079873,1255086587363)⟩,⟨(49734427347469,49836552013108),(49734427347469,49836552013108)⟩,⟨(0,2),(0,2)⟩,⟨(8432022140432,8437105186125),(8432022140432,8437105186125)⟩,⟨(154432031698512,154534778026127),(154969100881071,155072335344664)⟩⟩

private theorem minor310Cell7Weight53 (p x y z : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (38629/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (38629/75000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(109266259/2000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(391/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (38629/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell7Weight53First p hp y hy)
  have boundY : minorWeight p (38629/75000 : ℝ) y (0 : ℝ)≤minorWeight p (38629/75000 : ℝ) (167/100 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (38629/75000 : ℝ) y,minorWeight_swap p (38629/75000 : ℝ) (167/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(167/100 : ℝ)) (by norm_num : 0≤(38629/75000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell7Weight53Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell7Weight53Data) (by decide +kernel) hp
    (RatInterval.point_contains (38629/75000:ℚ)) (RatInterval.point_contains (167/100:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell7Weight53Data.range (RatInterval.point (38629/75000:ℚ)) (RatInterval.point (167/100:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((109266259/2000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell7Weight54Corner0 : MinorBoxPowers := ⟨⟨(2440001625243,2444401287057),(2440001625243,2444401287057)⟩,⟨(2440001625243,2444401287057),(2440001625243,2444401287057)⟩,⟨(50676960474775,50782239685400),(50676960474775,50782239685400)⟩,⟨(3607184315154,3620204551842),(3607184315154,3620204551842)⟩,⟨(178397699222386,178522648078081),(179013650634370,179139180930635)⟩⟩
private theorem minor310Cell7Weight54Corner0Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (50340527/2500000000 : ℝ)≤minorWeight p (11951/18750 : ℝ) (11951/18750 : ℝ) (31501/18750 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight54Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (11951/18750:ℚ))
    (RatInterval.point_contains (11951/18750:ℚ)) (RatInterval.point_contains (31501/18750:ℚ))
  have h0 : (((50340527/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight54Corner0.range
    (RatInterval.point (11951/18750:ℚ)) (RatInterval.point (11951/18750:ℚ))
    (RatInterval.point (31501/18750:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight54Corner1 : MinorBoxPowers := ⟨⟨(2440001625243,2444401287057),(2440001625243,2444401287057)⟩,⟨(50676960474775,50782239685400),(50676960474775,50782239685400)⟩,⟨(50676960474775,50782239685400),(50676960474775,50782239685400)⟩,⟨(10802666691833,10805624726174),(10802666691833,10805624726174)⟩,⟨(509894940664841,510382292427646),(511670588918676,512160070448761)⟩⟩
private theorem minor310Cell7Weight54Corner1Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (50340527/2500000000 : ℝ)≤minorWeight p (11951/18750 : ℝ) (31501/18750 : ℝ) (31501/18750 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight54Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (11951/18750:ℚ))
    (RatInterval.point_contains (31501/18750:ℚ)) (RatInterval.point_contains (31501/18750:ℚ))
  have h0 : (((50340527/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight54Corner1.range
    (RatInterval.point (11951/18750:ℚ)) (RatInterval.point (31501/18750:ℚ))
    (RatInterval.point (31501/18750:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight54Corner2 : MinorBoxPowers := ⟨⟨(50676960474775,50782239685400),(50676960474775,50782239685400)⟩,⟨(2440001625243,2444401287057),(2440001625243,2444401287057)⟩,⟨(50676960474775,50782239685400),(50676960474775,50782239685400)⟩,⟨(10802666691833,10805624726174),(10802666691833,10805624726174)⟩,⟨(509894940664841,510382292427646),(511670588918676,512160070448761)⟩⟩
private theorem minor310Cell7Weight54Corner2Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (50340527/2500000000 : ℝ)≤minorWeight p (31501/18750 : ℝ) (11951/18750 : ℝ) (31501/18750 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight54Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (31501/18750:ℚ))
    (RatInterval.point_contains (11951/18750:ℚ)) (RatInterval.point_contains (31501/18750:ℚ))
  have h0 : (((50340527/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight54Corner2.range
    (RatInterval.point (31501/18750:ℚ)) (RatInterval.point (11951/18750:ℚ))
    (RatInterval.point (31501/18750:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight54Corner3 : MinorBoxPowers := ⟨⟨(50676960474775,50782239685400),(50676960474775,50782239685400)⟩,⟨(50676960474775,50782239685400),(50676960474775,50782239685400)⟩,⟨(50676960474775,50782239685400),(50676960474775,50782239685400)⟩,⟨(32235086715067,32369159854769),(32235086715067,32369159854769)⟩,⟨(968296111349213,969372648698537),(971678594025444,972759716217780)⟩⟩
private theorem minor310Cell7Weight54Corner3Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (50340527/2500000000 : ℝ)≤minorWeight p (31501/18750 : ℝ) (31501/18750 : ℝ) (31501/18750 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight54Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (31501/18750:ℚ))
    (RatInterval.point_contains (31501/18750:ℚ)) (RatInterval.point_contains (31501/18750:ℚ))
  have h0 : (((50340527/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight54Corner3.range
    (RatInterval.point (31501/18750:ℚ)) (RatInterval.point (31501/18750:ℚ))
    (RatInterval.point (31501/18750:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell7Weight54 (p x y z : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(11951/18750:ℚ), (31501/18750:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(11951/18750:ℚ), (31501/18750:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(11951/18750:ℚ), (31501/18750:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (50340527/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(391/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(11951/18750:ℚ), (31501/18750:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell7Weight54Corner0Sound p hp) (minor310Cell7Weight54Corner1Sound p hp) (minor310Cell7Weight54Corner2Sound p hp) (minor310Cell7Weight54Corner3Sound p hp)


private def minor310Cell7Weight55Corner0 : MinorBoxPowers := ⟨⟨(2391101211801,2395474634255),(2391101211801,2395474634255)⟩,⟨(5371121611491,5375386920682),(5371121611491,5375386920682)⟩,⟨(16782123735886,16793238149822),(16782123735886,16793238149822)⟩,⟨(4762595479322,4775095446961),(4762595479322,4775095446961)⟩,⟨(45210379779171,45226957144707),(45271534560929,45288149225503)⟩⟩
private theorem minor310Cell7Weight55Corner0Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (835904817/10000000000 : ℝ)≤minorWeight p (1979/3125 : ℝ) (41/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight55Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (1979/3125:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((835904817/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight55Corner0.range
    (RatInterval.point (1979/3125:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight55Corner1 : MinorBoxPowers := ⟨⟨(2391101211801,2395474634255),(2391101211801,2395474634255)⟩,⟨(16782123735886,16793238149822),(16782123735886,16793238149822)⟩,⟨(16782123735886,16793238149822),(16782123735886,16793238149822)⟩,⟨(7190793989971,7199178397902),(7190793989971,7199178397902)⟩,⟨(85872331561786,85917210639533),(85979115519781,86024076382361)⟩⟩
private theorem minor310Cell7Weight55Corner1Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (835904817/10000000000 : ℝ)≤minorWeight p (1979/3125 : ℝ) (59/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight55Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (1979/3125:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((835904817/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight55Corner1.range
    (RatInterval.point (1979/3125:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight55Corner2 : MinorBoxPowers := ⟨⟨(11623804139885,11626040970962),(11623804139885,11626040970962)⟩,⟨(5371121611491,5375386920682),(5371121611491,5375386920682)⟩,⟨(16782123735886,16793238149822),(16782123735886,16793238149822)⟩,⟨(8435024338145,8440098576892),(8435024338145,8440098576892)⟩,⟨(77311964684067,77350396137399),(77379730646814,77418212267969)⟩⟩
private theorem minor310Cell7Weight55Corner2Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (835904817/10000000000 : ℝ)≤minorWeight p (3279/3125 : ℝ) (41/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight55Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (3279/3125:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((835904817/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight55Corner2.range
    (RatInterval.point (3279/3125:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight55Corner3 : MinorBoxPowers := ⟨⟨(11623804139885,11626040970962),(11623804139885,11626040970962)⟩,⟨(16782123735886,16793238149822),(16782123735886,16793238149822)⟩,⟨(16782123735886,16793238149822),(16782123735886,16793238149822)⟩,⟨(12724724777928,12735602378861),(12724724777928,12735602378861)⟩,⟨(126078404812916,126156068601670),(126193125724381,126270888086294)⟩⟩
private theorem minor310Cell7Weight55Corner3Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (835904817/10000000000 : ℝ)≤minorWeight p (3279/3125 : ℝ) (59/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight55Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (3279/3125:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((835904817/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight55Corner3.range
    (RatInterval.point (3279/3125:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell7Weight55 (p x y z : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(1979/3125:ℚ), (3279/3125:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (835904817/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(391/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell7Weight55Corner0Sound p hp) (minor310Cell7Weight55Corner1Sound p hp) (minor310Cell7Weight55Corner2Sound p hp) (minor310Cell7Weight55Corner3Sound p hp)


private def minor310Cell7Weight56Corner0 : MinorBoxPowers := ⟨⟨(5371121611491,5375386920682),(5371121611491,5375386920682)⟩,⟨(5371121611491,5375386920682),(5371121611491,5375386920682)⟩,⟨(11623804139885,11626040970962),(11623804139885,11626040970962)⟩,⟨(6380791618044,6390929856381),(6380791618044,6390929856381)⟩,⟨(38673832721277,38686545304919),(38705122359179,38717852836674)⟩⟩
private theorem minor310Cell7Weight56Corner0Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (1150436291/10000000000 : ℝ)≤minorWeight p (41/50 : ℝ) (41/50 : ℝ) (3279/3125 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight56Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (41/50:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (3279/3125:ℚ))
  have h0 : (((1150436291/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight56Corner0.range
    (RatInterval.point (41/50:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (3279/3125:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight56Corner1 : MinorBoxPowers := ⟨⟨(5371121611491,5375386920682),(5371121611491,5375386920682)⟩,⟨(16782123735886,16793238149822),(16782123735886,16793238149822)⟩,⟨(11623804139885,11626040970962),(11623804139885,11626040970962)⟩,⟨(9634023762359,9635293090078),(9634023762359,9635293090078)⟩,⟨(77311964684067,77350396137399),(77379730646814,77418212267969)⟩⟩
private theorem minor310Cell7Weight56Corner1Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (1150436291/10000000000 : ℝ)≤minorWeight p (41/50 : ℝ) (59/50 : ℝ) (3279/3125 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight56Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (41/50:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (3279/3125:ℚ))
  have h0 : (((1150436291/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight56Corner1.range
    (RatInterval.point (41/50:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (3279/3125:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight56Corner2 : MinorBoxPowers := ⟨⟨(16782123735886,16793238149822),(16782123735886,16793238149822)⟩,⟨(5371121611491,5375386920682),(5371121611491,5375386920682)⟩,⟨(11623804139885,11626040970962),(11623804139885,11626040970962)⟩,⟨(9634023762359,9635293090078),(9634023762359,9635293090078)⟩,⟨(77311964684067,77350396137399),(77379730646814,77418212267969)⟩⟩
private theorem minor310Cell7Weight56Corner2Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (1150436291/10000000000 : ℝ)≤minorWeight p (59/50 : ℝ) (41/50 : ℝ) (3279/3125 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight56Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (59/50:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (3279/3125:ℚ))
  have h0 : (((1150436291/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight56Corner2.range
    (RatInterval.point (59/50:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (3279/3125:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight56Corner3 : MinorBoxPowers := ⟨⟨(16782123735886,16793238149822),(16782123735886,16793238149822)⟩,⟨(16782123735886,16793238149822),(16782123735886,16793238149822)⟩,⟨(11623804139885,11626040970962),(11623804139885,11626040970962)⟩,⟨(14526661224266,14545908941962),(14526661224266,14545908941962)⟩,⟨(126078404812916,126156068601670),(126193125724381,126270888086294)⟩⟩
private theorem minor310Cell7Weight56Corner3Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (1150436291/10000000000 : ℝ)≤minorWeight p (59/50 : ℝ) (59/50 : ℝ) (3279/3125 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight56Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (59/50:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (3279/3125:ℚ))
  have h0 : (((1150436291/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight56Corner3.range
    (RatInterval.point (59/50:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (3279/3125:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell7Weight56 (p x y z : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(1979/3125:ℚ), (3279/3125:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1150436291/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(391/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(1979/3125:ℚ), (3279/3125:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell7Weight56Corner0Sound p hp) (minor310Cell7Weight56Corner1Sound p hp) (minor310Cell7Weight56Corner2Sound p hp) (minor310Cell7Weight56Corner3Sound p hp)


private theorem minor310Cell7Weight57First (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (3417/6250:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(41/25 : ℝ)^p) (3417/6250 : ℝ) := by
  let v0 : ℝ := (41/25 : ℝ)
  have h0 : (⟨(41/25:ℚ), (41/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/25:ℚ)
  let v2 : ℝ := (3417/6250 : ℝ)
  have h2 : (⟨(3417/6250:ℚ), (3417/6250:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3417/6250:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(141/125:ℚ), (283/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(516/125:ℚ), (1033/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (378154095353/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (3417/6250:ℚ) (1508967406858,1512616381412)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(9398565065559/2000000000000:ℚ), (47085906087161/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (46992825327795,47085906087161)) (right:=powerIntervalFromScaled (41/25:ℚ) (46992825327795,47085906087161)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(9398565065559/2000000000000:ℚ), (48598522468573/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(6625988371219/1250000000000:ℚ), (2200541097377/400000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(754483703429/5000000000000:ℚ), (378154095353/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3417/6250:ℚ) (1508967406858,1512616381412)) (right:=powerIntervalFromScaled (3417/6250:ℚ) (1508967406858,1512616381412)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(6229017455509/10000000000000:ℚ), (1250026177599/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(46757776081757/10000000000000:ℚ), (12196127494729/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (46757776081757/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell7Weight57Second (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((3417/6250 : ℝ)^p+(41/25 : ℝ)^p) (3417/6250 : ℝ) := by
  let v0 : ℝ := (3417/6250 : ℝ)
  have h0 : (⟨(3417/6250:ℚ), (3417/6250:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3417/6250:ℚ)
  let v2 : ℝ := (41/25 : ℝ)
  have h2 : (⟨(41/25:ℚ), (41/25:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/25:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(141/125:ℚ), (283/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(516/125:ℚ), (1033/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(754483703429/5000000000000:ℚ), (378154095353/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3417/6250:ℚ) (1508967406858,1512616381412)) (right:=powerIntervalFromScaled (3417/6250:ℚ) (1508967406858,1512616381412)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(9398565065559/2000000000000:ℚ), (47085906087161/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (46992825327795,47085906087161)) (right:=powerIntervalFromScaled (41/25:ℚ) (46992825327795,47085906087161)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(48501792734653/10000000000000:ℚ), (48598522468573/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(3419376387793/625000000000:ℚ), (2200541097377/400000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(6229017455509/10000000000000:ℚ), (1250026177599/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(48459891316693/10000000000000:ℚ), (12196127494729/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (48459891316693/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell7Weight57Data : MinorBoxPowers := ⟨⟨(1508967406858,1512616381412),(1508967406858,1512616381412)⟩,⟨(1508967406858,1512616381412),(1508967406858,1512616381412)⟩,⟨(46992825327795,47085906087161),(46992825327795,47085906087161)⟩,⟨(2548589401528,2560930267351),(2548589401528,2560930267351)⟩,⟨(149499985960426,149598271053364),(150004536013275,150103275696744)⟩⟩

private theorem minor310Cell7Weight57 (p x y z : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (3417/6250:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (3417/6250:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(41/25 : ℝ)^p) : minorWeight p x y z≤(1712997/100000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(391/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (3417/6250:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (3417/6250:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(41/25 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell7Weight57First p hp y hy)
  have boundY : minorWeight p (3417/6250 : ℝ) y (41/25 : ℝ)≤minorWeight p (3417/6250 : ℝ) (3417/6250 : ℝ) (41/25 : ℝ) := by
    rw [minorWeight_swap p (3417/6250 : ℝ) y,minorWeight_swap p (3417/6250 : ℝ) (3417/6250 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(3417/6250 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell7Weight57Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell7Weight57Data) (by decide +kernel) hp
    (RatInterval.point_contains (3417/6250:ℚ)) (RatInterval.point_contains (3417/6250:ℚ)) (RatInterval.point_contains (41/25:ℚ))
  have exactUpper : ((minor310Cell7Weight57Data.range (RatInterval.point (3417/6250:ℚ)) (RatInterval.point (3417/6250:ℚ)) (RatInterval.point (41/25:ℚ))).hi:ℝ)≤
      (((1712997/100000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell7Weight58First (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (3417/6250 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (3417/6250 : ℝ)
  have h2 : (⟨(3417/6250:ℚ), (3417/6250:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3417/6250:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(141/125:ℚ), (283/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(516/125:ℚ), (1033/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(9398565065559/2000000000000:ℚ), (147217823690651/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (46992825327795,47085906087161)) (right:=powerIntervalFromScaled (59/25:ℚ) (146713049867326,147217823690651)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(9398565065559/2000000000000:ℚ), (147217823690653/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(6625988371219/1250000000000:ℚ), (8332528820891/500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(754483703429/5000000000000:ℚ), (378154095353/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3417/6250:ℚ) (1508967406858,1512616381412)) (right:=powerIntervalFromScaled (3417/6250:ℚ) (1508967406858,1512616381412)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(6229017455509/10000000000000:ℚ), (1250026177599/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(46757776081757/10000000000000:ℚ), (160421558962311/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (46757776081757/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell7Weight58Second (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((3417/6250 : ℝ)^p+(0 : ℝ)^p) (41/25 : ℝ)≤0 := by
  let v0 : ℝ := (3417/6250 : ℝ)
  have h0 : (⟨(3417/6250:ℚ), (3417/6250:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3417/6250:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (41/25 : ℝ)
  have h4 : (⟨(41/25:ℚ), (41/25:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/25:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(141/125:ℚ), (283/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(516/125:ℚ), (1033/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(754483703429/5000000000000:ℚ), (378154095353/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3417/6250:ℚ) (1508967406858,1512616381412)) (right:=powerIntervalFromScaled (3417/6250:ℚ) (1508967406858,1512616381412)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(754483703429/5000000000000:ℚ), (756308190707/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(340423046987/2000000000000:ℚ), (1712281743761/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(9398565065559/2000000000000:ℚ), (47085906087161/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (46992825327795,47085906087161)) (right:=powerIntervalFromScaled (41/25:ℚ) (46992825327795,47085906087161)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(193986382953137/10000000000000:ℚ), (3891179279043/200000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-38571369743443/2000000000000:ℚ), (-6008565662793/312500000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-6008565662793/312500000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell7Weight58Data : MinorBoxPowers := ⟨⟨(1508967406858,1512616381412),(1508967406858,1512616381412)⟩,⟨(46992825327795,47085906087161),(46992825327795,47085906087161)⟩,⟨(0,2),(0,2)⟩,⟨(8837983213715,8841841738170),(8837983213715,8841841738170)⟩,⟨(141998433152107,142090009113692),(142474610600186,142566609626002)⟩⟩

private theorem minor310Cell7Weight58 (p x y z : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (3417/6250:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (3417/6250:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(311335891/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(391/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (3417/6250:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell7Weight58First p hp y hy)
  have boundY : minorWeight p (3417/6250 : ℝ) y (0 : ℝ)≤minorWeight p (3417/6250 : ℝ) (41/25 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (3417/6250 : ℝ) y,minorWeight_swap p (3417/6250 : ℝ) (41/25 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(41/25 : ℝ)) (by norm_num : 0≤(3417/6250 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell7Weight58Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell7Weight58Data) (by decide +kernel) hp
    (RatInterval.point_contains (3417/6250:ℚ)) (RatInterval.point_contains (41/25:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell7Weight58Data.range (RatInterval.point (3417/6250:ℚ)) (RatInterval.point (41/25:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((311335891/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell7Weight59Corner0 : MinorBoxPowers := ⟨⟨(1922947405987,1927000731123),(1922947405987,1927000731123)⟩,⟨(1922947405987,1927000731123),(1922947405987,1927000731123)⟩,⟨(55211578478099,55332341838482),(55211578478099,55332341838482)⟩,⟨(3036743511515,3049559131492),(3036743511515,3049559131492)⟩,⟨(197687166639152,197830561074588),(198412547768310,198556645075732)⟩⟩
private theorem minor310Cell7Weight59Corner0Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (30588183/2000000000 : ℝ)≤minorWeight p (1846/3125 : ℝ) (1846/3125 : ℝ) (5396/3125 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight59Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (1846/3125:ℚ))
    (RatInterval.point_contains (1846/3125:ℚ)) (RatInterval.point_contains (5396/3125:ℚ))
  have h0 : (((30588183/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight59Corner0.range
    (RatInterval.point (1846/3125:ℚ)) (RatInterval.point (1846/3125:ℚ))
    (RatInterval.point (5396/3125:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight59Corner1 : MinorBoxPowers := ⟨⟨(1922947405987,1927000731123),(1922947405987,1927000731123)⟩,⟨(55211578478099,55332341838482),(55211578478099,55332341838482)⟩,⟨(55211578478099,55332341838482),(55211578478099,55332341838482)⟩,⟨(10225978008150,10226788367539),(10225978008150,10226788367539)⟩,⟨(582451665772639,583027213840980),(584592614598599,585170799932554)⟩⟩
private theorem minor310Cell7Weight59Corner1Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (30588183/2000000000 : ℝ)≤minorWeight p (1846/3125 : ℝ) (5396/3125 : ℝ) (5396/3125 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight59Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (1846/3125:ℚ))
    (RatInterval.point_contains (5396/3125:ℚ)) (RatInterval.point_contains (5396/3125:ℚ))
  have h0 : (((30588183/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight59Corner1.range
    (RatInterval.point (1846/3125:ℚ)) (RatInterval.point (5396/3125:ℚ))
    (RatInterval.point (5396/3125:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight59Corner2 : MinorBoxPowers := ⟨⟨(55211578478099,55332341838482),(55211578478099,55332341838482)⟩,⟨(1922947405987,1927000731123),(1922947405987,1927000731123)⟩,⟨(55211578478099,55332341838482),(55211578478099,55332341838482)⟩,⟨(10225978008150,10226788367539),(10225978008150,10226788367539)⟩,⟨(582451665772639,583027213840980),(584592614598599,585170799932554)⟩⟩
private theorem minor310Cell7Weight59Corner2Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (30588183/2000000000 : ℝ)≤minorWeight p (5396/3125 : ℝ) (1846/3125 : ℝ) (5396/3125 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight59Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (5396/3125:ℚ))
    (RatInterval.point_contains (1846/3125:ℚ)) (RatInterval.point_contains (5396/3125:ℚ))
  have h0 : (((30588183/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight59Corner2.range
    (RatInterval.point (5396/3125:ℚ)) (RatInterval.point (1846/3125:ℚ))
    (RatInterval.point (5396/3125:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell7Weight59Corner3 : MinorBoxPowers := ⟨⟨(55211578478099,55332341838482),(55211578478099,55332341838482)⟩,⟨(55211578478099,55332341838482),(55211578478099,55332341838482)⟩,⟨(55211578478099,55332341838482),(55211578478099,55332341838482)⟩,⟨(34290407798091,34440577519226),(34290407798091,34440577519226)⟩,⟨(1118274822251090,1119557277698042),(1122387882864674,1123676057639608)⟩⟩
private theorem minor310Cell7Weight59Corner3Sound (p : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p) :
    (30588183/2000000000 : ℝ)≤minorWeight p (5396/3125 : ℝ) (5396/3125 : ℝ) (5396/3125 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell7Weight59Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (5396/3125:ℚ))
    (RatInterval.point_contains (5396/3125:ℚ)) (RatInterval.point_contains (5396/3125:ℚ))
  have h0 : (((30588183/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell7Weight59Corner3.range
    (RatInterval.point (5396/3125:ℚ)) (RatInterval.point (5396/3125:ℚ))
    (RatInterval.point (5396/3125:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell7Weight59 (p x y z : ℝ) (hp : (⟨(391/125:ℚ), (783/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(1846/3125:ℚ), (5396/3125:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(1846/3125:ℚ), (5396/3125:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(1846/3125:ℚ), (5396/3125:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (30588183/2000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(391/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(1846/3125:ℚ), (5396/3125:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell7Weight59Corner0Sound p hp) (minor310Cell7Weight59Corner1Sound p hp) (minor310Cell7Weight59Corner2Sound p hp) (minor310Cell7Weight59Corner3Sound p hp)


end HlawkaSchatten.MiddlePrimal

end

theorem solution : (∀ (p x y z : ℝ) (hp : (((391/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((783/250 : ℚ) : ℝ)))
    (hx : (((30623/37500 : ℚ) : ℝ) ≤ x ∧ x ≤ ((32473/37500 : ℚ) : ℝ))) (hy : (((197/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((203/200 : ℚ) : ℝ))) (hz : (((197/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((203/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1594790087/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((391/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((783/250 : ℚ) : ℝ)))
    (hx : (((197/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((203/200 : ℚ) : ℝ))) (hy : (((197/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((203/200 : ℚ) : ℝ))) (hz : (((30623/37500 : ℚ) : ℝ) ≤ z ∧ z ≤ ((32473/37500 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (381734471/2000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((391/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((783/250 : ℚ) : ℝ)))
    (hx : (((8929/75000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((14879/75000 : ℚ) : ℝ))) (hy : (((8929/75000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((14879/75000 : ℚ) : ℝ))) (hz : (((197/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((203/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(197/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(735141/1000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((391/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((783/250 : ℚ) : ℝ)))
    (hx : (((8929/75000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((14879/75000 : ℚ) : ℝ))) (hy : (((197/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((203/100 : ℚ) : ℝ))) (hz : (((8929/75000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((14879/75000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(8929/75000 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(19606693/2000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((391/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((783/250 : ℚ) : ℝ)))
    (hx : (((20701/18750 : ℚ) : ℝ) ≤ x ∧ x ≤ ((22751/18750 : ℚ) : ℝ))) (hy : (((20701/18750 : ℚ) : ℝ) ≤ y ∧ y ≤ ((22751/18750 : ℚ) : ℝ))) (hz : (((20701/18750 : ℚ) : ℝ) ≤ z ∧ z ≤ ((22751/18750 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (440956157/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((391/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((783/250 : ℚ) : ℝ)))
    (hx : (((14999/18750 : ℚ) : ℝ) ≤ x ∧ x ≤ ((16549/18750 : ℚ) : ℝ))) (hy : (((97/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((103/100 : ℚ) : ℝ))) (hz : (((97/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((103/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (190114391/1250000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((391/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((783/250 : ℚ) : ℝ)))
    (hx : (((97/100 : ℚ) : ℝ) ≤ x ∧ x ≤ ((103/100 : ℚ) : ℝ))) (hy : (((97/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((103/100 : ℚ) : ℝ))) (hz : (((14999/18750 : ℚ) : ℝ) ≤ z ∧ z ≤ ((16549/18750 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (454113719/2500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((391/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((783/250 : ℚ) : ℝ)))
    (hx : (((3277/37500 : ℚ) : ℝ) ≤ x ∧ x ≤ ((8627/37500 : ℚ) : ℝ))) (hy : (((3277/37500 : ℚ) : ℝ) ≤ y ∧ y ≤ ((8627/37500 : ℚ) : ℝ))) (hz : (((97/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((103/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(97/50 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(5555587/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((391/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((783/250 : ℚ) : ℝ)))
    (hx : (((3277/37500 : ℚ) : ℝ) ≤ x ∧ x ≤ ((8627/37500 : ℚ) : ℝ))) (hy : (((97/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((103/50 : ℚ) : ℝ))) (hz : (((3277/37500 : ℚ) : ℝ) ≤ z ∧ z ≤ ((8627/37500 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(3277/37500 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(61674047/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((391/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((783/250 : ℚ) : ℝ)))
    (hx : (((9913/9375 : ℚ) : ℝ) ≤ x ∧ x ≤ ((11813/9375 : ℚ) : ℝ))) (hy : (((9913/9375 : ℚ) : ℝ) ≤ y ∧ y ≤ ((11813/9375 : ℚ) : ℝ))) (hz : (((9913/9375 : ℚ) : ℝ) ≤ z ∧ z ≤ ((11813/9375 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (157454529/2000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((391/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((783/250 : ℚ) : ℝ)))
    (hx : (((9791/12500 : ℚ) : ℝ) ≤ x ∧ x ≤ ((11241/12500 : ℚ) : ℝ))) (hy : (((191/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((209/200 : ℚ) : ℝ))) (hz : (((191/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((209/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (722953301/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((391/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((783/250 : ℚ) : ℝ)))
    (hx : (((191/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((209/200 : ℚ) : ℝ))) (hy : (((191/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((209/200 : ℚ) : ℝ))) (hz : (((9791/12500 : ℚ) : ℝ) ≤ z ∧ z ≤ ((11241/12500 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1730010537/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((391/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((783/250 : ℚ) : ℝ)))
    (hx : (((1393/25000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((6543/25000 : ℚ) : ℝ))) (hy : (((1393/25000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((6543/25000 : ℚ) : ℝ))) (hz : (((191/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((209/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(191/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(8046527/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((391/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((783/250 : ℚ) : ℝ)))
    (hx : (((1393/25000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((6543/25000 : ℚ) : ℝ))) (hy : (((191/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((209/100 : ℚ) : ℝ))) (hz : (((1393/25000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((6543/25000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(1393/25000 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(75984739/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((391/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((783/250 : ℚ) : ℝ)))
    (hx : (((6317/6250 : ℚ) : ℝ) ≤ x ∧ x ≤ ((8167/6250 : ℚ) : ℝ))) (hy : (((6317/6250 : ℚ) : ℝ) ≤ y ∧ y ≤ ((8167/6250 : ℚ) : ℝ))) (hz : (((6317/6250 : ℚ) : ℝ) ≤ z ∧ z ≤ ((8167/6250 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (44106033/625000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((391/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((783/250 : ℚ) : ℝ)))
    (hx : (((7187/9375 : ℚ) : ℝ) ≤ x ∧ x ≤ ((8587/9375 : ℚ) : ℝ))) (hy : (((47/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((53/50 : ℚ) : ℝ))) (hz : (((47/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((53/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1371338269/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((391/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((783/250 : ℚ) : ℝ)))
    (hx : (((47/50 : ℚ) : ℝ) ≤ x ∧ x ≤ ((53/50 : ℚ) : ℝ))) (hy : (((47/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((53/50 : ℚ) : ℝ))) (hz : (((7187/9375 : ℚ) : ℝ) ≤ z ∧ z ≤ ((8587/9375 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1648899643/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((391/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((783/250 : ℚ) : ℝ)))
    (hx : (((451/18750 : ℚ) : ℝ) ≤ x ∧ x ≤ ((5501/18750 : ℚ) : ℝ))) (hy : (((451/18750 : ℚ) : ℝ) ≤ y ∧ y ≤ ((5501/18750 : ℚ) : ℝ))) (hz : (((47/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((53/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(47/25 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(5638623/2500000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((391/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((783/250 : ℚ) : ℝ)))
    (hx : (((451/18750 : ℚ) : ℝ) ≤ x ∧ x ≤ ((5501/18750 : ℚ) : ℝ))) (hy : (((47/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((53/25 : ℚ) : ℝ))) (hz : (((451/18750 : ℚ) : ℝ) ≤ z ∧ z ≤ ((5501/18750 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(451/18750 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(92118247/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((391/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((783/250 : ℚ) : ℝ)))
    (hx : (((9038/9375 : ℚ) : ℝ) ≤ x ∧ x ≤ ((12688/9375 : ℚ) : ℝ))) (hy : (((9038/9375 : ℚ) : ℝ) ≤ y ∧ y ≤ ((12688/9375 : ℚ) : ℝ))) (hz : (((9038/9375 : ℚ) : ℝ) ≤ z ∧ z ≤ ((12688/9375 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (101601/1600000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((391/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((783/250 : ℚ) : ℝ)))
    (hx : (((28123/37500 : ℚ) : ℝ) ≤ x ∧ x ≤ ((34973/37500 : ℚ) : ℝ))) (hy : (((37/40 : ℚ) : ℝ) ≤ y ∧ y ≤ ((43/40 : ℚ) : ℝ))) (hz : (((37/40 : ℚ) : ℝ) ≤ z ∧ z ≤ ((43/40 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (162212429/1250000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((391/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((783/250 : ℚ) : ℝ)))
    (hx : (((37/40 : ℚ) : ℝ) ≤ x ∧ x ≤ ((43/40 : ℚ) : ℝ))) (hy : (((37/40 : ℚ) : ℝ) ≤ y ∧ y ≤ ((43/40 : ℚ) : ℝ))) (hz : (((28123/37500 : ℚ) : ℝ) ≤ z ∧ z ≤ ((34973/37500 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1572721657/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((391/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((783/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((24379/75000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((24379/75000 : ℚ) : ℝ))) (hz : (((37/20 : ℚ) : ℝ) ≤ z ∧ z ≤ ((43/20 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(37/20 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(30791693/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((391/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((783/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((24379/75000 : ℚ) : ℝ))) (hy : (((37/20 : ℚ) : ℝ) ≤ y ∧ y ≤ ((43/20 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((24379/75000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(220522257/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((391/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((783/250 : ℚ) : ℝ)))
    (hx : (((17201/18750 : ℚ) : ℝ) ≤ x ∧ x ≤ ((26251/18750 : ℚ) : ℝ))) (hy : (((17201/18750 : ℚ) : ℝ) ≤ y ∧ y ≤ ((26251/18750 : ℚ) : ℝ))) (hz : (((17201/18750 : ℚ) : ℝ) ≤ z ∧ z ≤ ((26251/18750 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (285189553/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((391/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((783/250 : ℚ) : ℝ)))
    (hx : (((4583/6250 : ℚ) : ℝ) ≤ x ∧ x ≤ ((5933/6250 : ℚ) : ℝ))) (hy : (((91/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((109/100 : ℚ) : ℝ))) (hz : (((91/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((109/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1225412329/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((391/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((783/250 : ℚ) : ℝ)))
    (hx : (((91/100 : ℚ) : ℝ) ≤ x ∧ x ≤ ((109/100 : ℚ) : ℝ))) (hy : (((91/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((109/100 : ℚ) : ℝ))) (hz : (((4583/6250 : ℚ) : ℝ) ≤ z ∧ z ≤ ((5933/6250 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (23454863/156250000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((391/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((783/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((4459/12500 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((4459/12500 : ℚ) : ℝ))) (hz : (((91/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((109/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(91/50 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(160711/39062500 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((391/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((783/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((4459/12500 : ℚ) : ℝ))) (hy : (((91/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((109/50 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((4459/12500 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(261229577/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((391/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((783/250 : ℚ) : ℝ)))
    (hx : (((2721/3125 : ℚ) : ℝ) ≤ x ∧ x ≤ ((4521/3125 : ℚ) : ℝ))) (hy : (((2721/3125 : ℚ) : ℝ) ≤ y ∧ y ≤ ((4521/3125 : ℚ) : ℝ))) (hz : (((2721/3125 : ℚ) : ℝ) ≤ z ∧ z ≤ ((4521/3125 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (492032781/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((391/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((783/250 : ℚ) : ℝ)))
    (hx : (((26873/37500 : ℚ) : ℝ) ≤ x ∧ x ≤ ((36223/37500 : ℚ) : ℝ))) (hy : (((179/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((221/200 : ℚ) : ℝ))) (hz : (((179/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((221/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (115483361/1000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((391/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((783/250 : ℚ) : ℝ)))
    (hx : (((179/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((221/200 : ℚ) : ℝ))) (hy : (((179/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((221/200 : ℚ) : ℝ))) (hz : (((26873/37500 : ℚ) : ℝ) ≤ z ∧ z ≤ ((36223/37500 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (143373469/1000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((391/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((783/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((29129/75000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((29129/75000 : ℚ) : ℝ))) (hz : (((179/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((221/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(179/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(6748107/1250000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((391/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((783/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((29129/75000 : ℚ) : ℝ))) (hy : (((179/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((221/100 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((29129/75000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(153391501/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((391/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((783/250 : ℚ) : ℝ)))
    (hx : (((15451/18750 : ℚ) : ℝ) ≤ x ∧ x ≤ ((28001/18750 : ℚ) : ℝ))) (hy : (((15451/18750 : ℚ) : ℝ) ≤ y ∧ y ≤ ((28001/18750 : ℚ) : ℝ))) (hz : (((15451/18750 : ℚ) : ℝ) ≤ z ∧ z ≤ ((28001/18750 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (26309803/625000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((391/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((783/250 : ℚ) : ℝ)))
    (hx : (((6562/9375 : ℚ) : ℝ) ≤ x ∧ x ≤ ((9212/9375 : ℚ) : ℝ))) (hy : (((22/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((28/25 : ℚ) : ℝ))) (hz : (((22/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((28/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (543128631/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((391/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((783/250 : ℚ) : ℝ)))
    (hx : (((22/25 : ℚ) : ℝ) ≤ x ∧ x ≤ ((28/25 : ℚ) : ℝ))) (hy : (((22/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((28/25 : ℚ) : ℝ))) (hz : (((6562/9375 : ℚ) : ℝ) ≤ z ∧ z ≤ ((9212/9375 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (685143449/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((391/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((783/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((3938/9375 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((3938/9375 : ℚ) : ℝ))) (hz : (((44/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((56/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(44/25 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(13948039/2000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((391/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((783/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((3938/9375 : ℚ) : ℝ))) (hy : (((44/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((56/25 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((3938/9375 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(178812221/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((391/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((783/250 : ℚ) : ℝ)))
    (hx : (((7288/9375 : ℚ) : ℝ) ≤ x ∧ x ≤ ((14438/9375 : ℚ) : ℝ))) (hy : (((7288/9375 : ℚ) : ℝ) ≤ y ∧ y ≤ ((14438/9375 : ℚ) : ℝ))) (hz : (((7288/9375 : ℚ) : ℝ) ≤ z ∧ z ≤ ((14438/9375 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (178770763/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((391/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((783/250 : ℚ) : ℝ)))
    (hx : (((8541/12500 : ℚ) : ℝ) ≤ x ∧ x ≤ ((12491/12500 : ℚ) : ℝ))) (hy : (((173/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((227/200 : ℚ) : ℝ))) (hz : (((173/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((227/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (509959307/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((391/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((783/250 : ℚ) : ℝ)))
    (hx : (((173/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((227/200 : ℚ) : ℝ))) (hy : (((173/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((227/200 : ℚ) : ℝ))) (hz : (((8541/12500 : ℚ) : ℝ) ≤ z ∧ z ≤ ((12491/12500 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (655244241/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((391/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((783/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((11293/25000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((11293/25000 : ℚ) : ℝ))) (hz : (((173/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((227/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(173/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(88863811/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((391/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((783/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((11293/25000 : ℚ) : ℝ))) (hy : (((173/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((227/100 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((11293/25000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(16568157/400000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((391/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((783/250 : ℚ) : ℝ)))
    (hx : (((4567/6250 : ℚ) : ℝ) ≤ x ∧ x ≤ ((9917/6250 : ℚ) : ℝ))) (hy : (((4567/6250 : ℚ) : ℝ) ≤ y ∧ y ≤ ((9917/6250 : ℚ) : ℝ))) (hz : (((4567/6250 : ℚ) : ℝ) ≤ z ∧ z ≤ ((9917/6250 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (150847901/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((391/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((783/250 : ℚ) : ℝ)))
    (hx : (((12499/18750 : ℚ) : ℝ) ≤ x ∧ x ≤ ((19049/18750 : ℚ) : ℝ))) (hy : (((17/20 : ℚ) : ℝ) ≤ y ∧ y ≤ ((23/20 : ℚ) : ℝ))) (hz : (((17/20 : ℚ) : ℝ) ≤ z ∧ z ≤ ((23/20 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (238999771/2500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((391/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((783/250 : ℚ) : ℝ)))
    (hx : (((17/20 : ℚ) : ℝ) ≤ x ∧ x ≤ ((23/20 : ℚ) : ℝ))) (hy : (((17/20 : ℚ) : ℝ) ≤ y ∧ y ≤ ((23/20 : ℚ) : ℝ))) (hz : (((12499/18750 : ℚ) : ℝ) ≤ z ∧ z ≤ ((19049/18750 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (627024787/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((391/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((783/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((18127/37500 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((18127/37500 : ℚ) : ℝ))) (hz : (((17/10 : ℚ) : ℝ) ≤ z ∧ z ≤ ((23/10 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(17/10 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(111837917/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((391/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((783/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((18127/37500 : ℚ) : ℝ))) (hy : (((17/10 : ℚ) : ℝ) ≤ y ∧ y ≤ ((23/10 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((18127/37500 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(23848301/500000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((391/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((783/250 : ℚ) : ℝ)))
    (hx : (((6413/9375 : ℚ) : ℝ) ≤ x ∧ x ≤ ((15313/9375 : ℚ) : ℝ))) (hy : (((6413/9375 : ℚ) : ℝ) ≤ y ∧ y ≤ ((15313/9375 : ℚ) : ℝ))) (hz : (((6413/9375 : ℚ) : ℝ) ≤ z ∧ z ≤ ((15313/9375 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (126508497/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((391/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((783/250 : ℚ) : ℝ)))
    (hx : (((24373/37500 : ℚ) : ℝ) ≤ x ∧ x ≤ ((38723/37500 : ℚ) : ℝ))) (hy : (((167/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((233/200 : ℚ) : ℝ))) (hz : (((167/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((233/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (178926273/2000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((391/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((783/250 : ℚ) : ℝ)))
    (hx : (((167/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((233/200 : ℚ) : ℝ))) (hy : (((167/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((233/200 : ℚ) : ℝ))) (hz : (((24373/37500 : ℚ) : ℝ) ≤ z ∧ z ≤ ((38723/37500 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (18762037/156250000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((391/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((783/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((38629/75000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((38629/75000 : ℚ) : ℝ))) (hz : (((167/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((233/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(167/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(139155879/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((391/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((783/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((38629/75000 : ℚ) : ℝ))) (hy : (((167/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((233/100 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((38629/75000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(109266259/2000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((391/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((783/250 : ℚ) : ℝ)))
    (hx : (((11951/18750 : ℚ) : ℝ) ≤ x ∧ x ≤ ((31501/18750 : ℚ) : ℝ))) (hy : (((11951/18750 : ℚ) : ℝ) ≤ y ∧ y ≤ ((31501/18750 : ℚ) : ℝ))) (hz : (((11951/18750 : ℚ) : ℝ) ≤ z ∧ z ≤ ((31501/18750 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (50340527/2500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((391/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((783/250 : ℚ) : ℝ)))
    (hx : (((1979/3125 : ℚ) : ℝ) ≤ x ∧ x ≤ ((3279/3125 : ℚ) : ℝ))) (hy : (((41/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((59/50 : ℚ) : ℝ))) (hz : (((41/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((59/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (835904817/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((391/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((783/250 : ℚ) : ℝ)))
    (hx : (((41/50 : ℚ) : ℝ) ≤ x ∧ x ≤ ((59/50 : ℚ) : ℝ))) (hy : (((41/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((59/50 : ℚ) : ℝ))) (hz : (((1979/3125 : ℚ) : ℝ) ≤ z ∧ z ≤ ((3279/3125 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1150436291/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((391/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((783/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((3417/6250 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((3417/6250 : ℚ) : ℝ))) (hz : (((41/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((59/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(41/25 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(1712997/100000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((391/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((783/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((3417/6250 : ℚ) : ℝ))) (hy : (((41/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((59/25 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((3417/6250 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(311335891/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((391/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((783/250 : ℚ) : ℝ)))
    (hx : (((1846/3125 : ℚ) : ℝ) ≤ x ∧ x ≤ ((5396/3125 : ℚ) : ℝ))) (hy : (((1846/3125 : ℚ) : ℝ) ≤ y ∧ y ≤ ((5396/3125 : ℚ) : ℝ))) (hz : (((1846/3125 : ℚ) : ℝ) ≤ z ∧ z ≤ ((5396/3125 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (30588183/2000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) := by
  exact ⟨HlawkaSchatten.MiddlePrimal.minor310Cell7Weight0,
    HlawkaSchatten.MiddlePrimal.minor310Cell7Weight1,
    HlawkaSchatten.MiddlePrimal.minor310Cell7Weight2,
    HlawkaSchatten.MiddlePrimal.minor310Cell7Weight3,
    HlawkaSchatten.MiddlePrimal.minor310Cell7Weight4,
    HlawkaSchatten.MiddlePrimal.minor310Cell7Weight5,
    HlawkaSchatten.MiddlePrimal.minor310Cell7Weight6,
    HlawkaSchatten.MiddlePrimal.minor310Cell7Weight7,
    HlawkaSchatten.MiddlePrimal.minor310Cell7Weight8,
    HlawkaSchatten.MiddlePrimal.minor310Cell7Weight9,
    HlawkaSchatten.MiddlePrimal.minor310Cell7Weight10,
    HlawkaSchatten.MiddlePrimal.minor310Cell7Weight11,
    HlawkaSchatten.MiddlePrimal.minor310Cell7Weight12,
    HlawkaSchatten.MiddlePrimal.minor310Cell7Weight13,
    HlawkaSchatten.MiddlePrimal.minor310Cell7Weight14,
    HlawkaSchatten.MiddlePrimal.minor310Cell7Weight15,
    HlawkaSchatten.MiddlePrimal.minor310Cell7Weight16,
    HlawkaSchatten.MiddlePrimal.minor310Cell7Weight17,
    HlawkaSchatten.MiddlePrimal.minor310Cell7Weight18,
    HlawkaSchatten.MiddlePrimal.minor310Cell7Weight19,
    HlawkaSchatten.MiddlePrimal.minor310Cell7Weight20,
    HlawkaSchatten.MiddlePrimal.minor310Cell7Weight21,
    HlawkaSchatten.MiddlePrimal.minor310Cell7Weight22,
    HlawkaSchatten.MiddlePrimal.minor310Cell7Weight23,
    HlawkaSchatten.MiddlePrimal.minor310Cell7Weight24,
    HlawkaSchatten.MiddlePrimal.minor310Cell7Weight25,
    HlawkaSchatten.MiddlePrimal.minor310Cell7Weight26,
    HlawkaSchatten.MiddlePrimal.minor310Cell7Weight27,
    HlawkaSchatten.MiddlePrimal.minor310Cell7Weight28,
    HlawkaSchatten.MiddlePrimal.minor310Cell7Weight29,
    HlawkaSchatten.MiddlePrimal.minor310Cell7Weight30,
    HlawkaSchatten.MiddlePrimal.minor310Cell7Weight31,
    HlawkaSchatten.MiddlePrimal.minor310Cell7Weight32,
    HlawkaSchatten.MiddlePrimal.minor310Cell7Weight33,
    HlawkaSchatten.MiddlePrimal.minor310Cell7Weight34,
    HlawkaSchatten.MiddlePrimal.minor310Cell7Weight35,
    HlawkaSchatten.MiddlePrimal.minor310Cell7Weight36,
    HlawkaSchatten.MiddlePrimal.minor310Cell7Weight37,
    HlawkaSchatten.MiddlePrimal.minor310Cell7Weight38,
    HlawkaSchatten.MiddlePrimal.minor310Cell7Weight39,
    HlawkaSchatten.MiddlePrimal.minor310Cell7Weight40,
    HlawkaSchatten.MiddlePrimal.minor310Cell7Weight41,
    HlawkaSchatten.MiddlePrimal.minor310Cell7Weight42,
    HlawkaSchatten.MiddlePrimal.minor310Cell7Weight43,
    HlawkaSchatten.MiddlePrimal.minor310Cell7Weight44,
    HlawkaSchatten.MiddlePrimal.minor310Cell7Weight45,
    HlawkaSchatten.MiddlePrimal.minor310Cell7Weight46,
    HlawkaSchatten.MiddlePrimal.minor310Cell7Weight47,
    HlawkaSchatten.MiddlePrimal.minor310Cell7Weight48,
    HlawkaSchatten.MiddlePrimal.minor310Cell7Weight49,
    HlawkaSchatten.MiddlePrimal.minor310Cell7Weight50,
    HlawkaSchatten.MiddlePrimal.minor310Cell7Weight51,
    HlawkaSchatten.MiddlePrimal.minor310Cell7Weight52,
    HlawkaSchatten.MiddlePrimal.minor310Cell7Weight53,
    HlawkaSchatten.MiddlePrimal.minor310Cell7Weight54,
    HlawkaSchatten.MiddlePrimal.minor310Cell7Weight55,
    HlawkaSchatten.MiddlePrimal.minor310Cell7Weight56,
    HlawkaSchatten.MiddlePrimal.minor310Cell7Weight57,
    HlawkaSchatten.MiddlePrimal.minor310Cell7Weight58,
    HlawkaSchatten.MiddlePrimal.minor310Cell7Weight59⟩

#print axioms solution
