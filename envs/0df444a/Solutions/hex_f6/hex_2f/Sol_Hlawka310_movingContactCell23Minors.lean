-- Prove2me | solution 1 for Hlawka310.movingContactCell23Minors
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T15:36:07.575718+00:00
-- url     : https://prove2.me/submissions/d02dca21-3d6c-4243-98ef-b420bfa6f65a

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

private def minor310Cell23Weight0Corner0 : MinorBoxPowers := ⟨⟨(4964286826050,4968639880841),(4964286826050,4968639880841)⟩,⟨(9528448536393,9529024591889),(9528448536393,9529024591889)⟩,⟨(10486718419668,10487342969016),(10486718419668,10487342969016)⟩,⟨(7556731051551,7563814606864),(7556731051551,7563814606864)⟩,⟨(46839237548287,46856053503007),(46856803895357,46873630242351)⟩⟩
private theorem minor310Cell23Weight0Corner0Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (392058863/2500000000 : ℝ)≤minorWeight p (240967/300000 : ℝ) (197/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight0Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (240967/300000:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((392058863/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight0Corner0.range
    (RatInterval.point (240967/300000:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight0Corner1 : MinorBoxPowers := ⟨⟨(4964286826050,4968639880841),(4964286826050,4968639880841)⟩,⟨(10486718419668,10487342969016),(10486718419668,10487342969016)⟩,⟨(10486718419668,10487342969016),(10486718419668,10487342969016)⟩,⟨(7832810514730,7839212029929),(7832810514730,7839212029929)⟩,⟨(49909798606231,49928453889626),(49927982351369,49946648660827)⟩⟩
private theorem minor310Cell23Weight0Corner1Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (392058863/2500000000 : ℝ)≤minorWeight p (240967/300000 : ℝ) (203/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight0Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (240967/300000:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((392058863/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight0Corner1.range
    (RatInterval.point (240967/300000:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight0Corner2 : MinorBoxPowers := ⟨⟨(6006085664496,6009919144823),(6006085664496,6009919144823)⟩,⟨(9528448536393,9529024591889),(9528448536393,9529024591889)⟩,⟨(10486718419668,10487342969016),(10486718419668,10487342969016)⟩,⟨(8115116228452,8120786754979),(8115116228452,8120786754979)⟩,⟨(50181200557716,50200020570728),(50197576429262,50216406392683)⟩⟩
private theorem minor310Cell23Weight0Corner2Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (392058863/2500000000 : ℝ)≤minorWeight p (255767/300000 : ℝ) (197/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight0Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (255767/300000:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((392058863/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight0Corner2.range
    (RatInterval.point (255767/300000:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight0Corner3 : MinorBoxPowers := ⟨⟨(6006085664496,6009919144823),(6006085664496,6009919144823)⟩,⟨(10486718419668,10487342969016),(10486718419668,10487342969016)⟩,⟨(10486718419668,10487342969016),(10486718419668,10487342969016)⟩,⟨(8411595872455,8416463455404),(8411595872455,8416463455404)⟩,⟨(53337508204457,53358268572328),(53354457547216,53375228454423)⟩⟩
private theorem minor310Cell23Weight0Corner3Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (392058863/2500000000 : ℝ)≤minorWeight p (255767/300000 : ℝ) (203/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight0Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (255767/300000:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((392058863/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight0Corner3.range
    (RatInterval.point (255767/300000:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell23Weight0 (p x y z : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(240967/300000:ℚ), (255767/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (392058863/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(399/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell23Weight0Corner0Sound p hp) (minor310Cell23Weight0Corner1Sound p hp) (minor310Cell23Weight0Corner2Sound p hp) (minor310Cell23Weight0Corner3Sound p hp)


private def minor310Cell23Weight1Corner0 : MinorBoxPowers := ⟨⟨(9528448536393,9529024591889),(9528448536393,9529024591889)⟩,⟨(9528448536393,9529024591889),(9528448536393,9529024591889)⟩,⟨(6006085664496,6009919144823),(6006085664496,6009919144823)⟩,⟨(9644938513269,9646104744633),(9644938513269,9646104744633)⟩,⟨(47103724515092,47120697102476),(47119530115528,47136512074153)⟩⟩
private theorem minor310Cell23Weight1Corner0Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (121326401/625000000 : ℝ)≤minorWeight p (197/200 : ℝ) (197/200 : ℝ) (255767/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight1Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (197/200:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (255767/300000:ℚ))
  have h0 : (((121326401/625000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight1Corner0.range
    (RatInterval.point (197/200:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (255767/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight1Corner1 : MinorBoxPowers := ⟨⟨(9528448536393,9529024591889),(9528448536393,9529024591889)⟩,⟨(10486718419668,10487342969016),(10486718419668,10487342969016)⟩,⟨(6006085664496,6009919144823),(6006085664496,6009919144823)⟩,⟨(9997309059339,9997318057936),(9997309059339,9997318057936)⟩,⟨(50181200557716,50200020570728),(50197576429262,50216406392683)⟩⟩
private theorem minor310Cell23Weight1Corner1Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (121326401/625000000 : ℝ)≤minorWeight p (197/200 : ℝ) (203/200 : ℝ) (255767/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight1Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (197/200:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (255767/300000:ℚ))
  have h0 : (((121326401/625000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight1Corner1.range
    (RatInterval.point (197/200:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (255767/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight1Corner2 : MinorBoxPowers := ⟨⟨(10486718419668,10487342969016),(10486718419668,10487342969016)⟩,⟨(9528448536393,9529024591889),(9528448536393,9529024591889)⟩,⟨(6006085664496,6009919144823),(6006085664496,6009919144823)⟩,⟨(9997309059339,9997318057936),(9997309059339,9997318057936)⟩,⟨(50181200557716,50200020570728),(50197576429262,50216406392683)⟩⟩
private theorem minor310Cell23Weight1Corner2Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (121326401/625000000 : ℝ)≤minorWeight p (203/200 : ℝ) (197/200 : ℝ) (255767/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight1Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (203/200:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (255767/300000:ℚ))
  have h0 : (((121326401/625000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight1Corner2.range
    (RatInterval.point (203/200:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (255767/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight1Corner3 : MinorBoxPowers := ⟨⟨(10486718419668,10487342969016),(10486718419668,10487342969016)⟩,⟨(10486718419668,10487342969016),(10486718419668,10487342969016)⟩,⟨(6006085664496,6009919144823),(6006085664496,6009919144823)⟩,⟨(10361318998440,10362553197251),(10361318998440,10362553197251)⟩,⟨(53337508204457,53358268572328),(53354457547216,53375228454423)⟩⟩
private theorem minor310Cell23Weight1Corner3Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (121326401/625000000 : ℝ)≤minorWeight p (203/200 : ℝ) (203/200 : ℝ) (255767/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight1Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (203/200:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (255767/300000:ℚ))
  have h0 : (((121326401/625000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight1Corner3.range
    (RatInterval.point (203/200:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (255767/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell23Weight1 (p x y z : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(240967/300000:ℚ), (255767/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (121326401/625000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(399/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(240967/300000:ℚ), (255767/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell23Weight1Corner0Sound p hp) (minor310Cell23Weight1Corner1Sound p hp) (minor310Cell23Weight1Corner2Sound p hp) (minor310Cell23Weight1Corner3Sound p hp)


private theorem minor310Cell23Weight2First (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(39733/300000:ℚ), (63533/300000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(197/100 : ℝ)^p) (63533/300000 : ℝ) := by
  let v0 : ℝ := (197/100 : ℝ)
  have h0 : (⟨(197/100:ℚ), (197/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (197/100:ℚ)
  let v2 : ℝ := (63533/300000 : ℝ)
  have h2 : (⟨(63533/300000:ℚ), (63533/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (63533/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(149/125:ℚ), (299/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(524/125:ℚ), (1049/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(7815885923/5000000000000:ℚ), (70502240981/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (39733/300000:ℚ) (15631771846,15758689095)) (right:=powerIntervalFromScaled (63533/300000:ℚ) (70065856308,70502240981)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(87083563829357/10000000000000:ℚ), (87320066707353/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (87083563829357,87320066707353)) (right:=powerIntervalFromScaled (197/100:ℚ) (87083563829357,87320066707353)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(87099195601203/10000000000000:ℚ), (43695284474167/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(103822241156633/10000000000000:ℚ), (816555628611/78125000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(17516464077/2500000000000:ℚ), (70502240981/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (63533/300000:ℚ) (70065856308,70502240981)) (right:=powerIntervalFromScaled (63533/300000:ℚ) (70065856308,70502240981)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(293716069643/10000000000000:ℚ), (295827403157/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(25881603438369/2500000000000:ℚ), (20845080878513/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (25881603438369/2500000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell23Weight2Second (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((63533/300000 : ℝ)^p+(197/100 : ℝ)^p) (63533/300000 : ℝ) := by
  let v0 : ℝ := (63533/300000 : ℝ)
  have h0 : (⟨(63533/300000:ℚ), (63533/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (63533/300000:ℚ)
  let v2 : ℝ := (197/100 : ℝ)
  have h2 : (⟨(197/100:ℚ), (197/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (197/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(149/125:ℚ), (299/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(524/125:ℚ), (1049/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(17516464077/2500000000000:ℚ), (70502240981/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (63533/300000:ℚ) (70065856308,70502240981)) (right:=powerIntervalFromScaled (63533/300000:ℚ) (70065856308,70502240981)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(87083563829357/10000000000000:ℚ), (87320066707353/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (87083563829357,87320066707353)) (right:=powerIntervalFromScaled (197/100:ℚ) (87083563829357,87320066707353)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(17430725937133/2000000000000:ℚ), (43695284474167/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(3246472705791/312500000000:ℚ), (816555628611/78125000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(293716069643/10000000000000:ℚ), (295827403157/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(20718259836431/2000000000000:ℚ), (20845080878513/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (20718259836431/2000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell23Weight2Data : MinorBoxPowers := ⟨⟨(70065856308,70502240981),(70065856308,70502240981)⟩,⟨(70065856308,70502240981),(70065856308,70502240981)⟩,⟨(87083563829357,87320066707353),(87083563829357,87320066707353)⟩,⟨(244062151281,247111757888),(244062151281,247111757888)⟩,⟨(385997043144932,386324983846897),(387770551917096,388100412947889)⟩⟩

private theorem minor310Cell23Weight2 (p x y z : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(39733/300000:ℚ), (63533/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(39733/300000:ℚ), (63533/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(197/100 : ℝ)^p) : minorWeight p x y z≤(6401909/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(399/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(39733/300000:ℚ), (63533/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(39733/300000:ℚ), (63533/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(197/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell23Weight2First p hp y hy)
  have boundY : minorWeight p (63533/300000 : ℝ) y (197/100 : ℝ)≤minorWeight p (63533/300000 : ℝ) (63533/300000 : ℝ) (197/100 : ℝ) := by
    rw [minorWeight_swap p (63533/300000 : ℝ) y,minorWeight_swap p (63533/300000 : ℝ) (63533/300000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(63533/300000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell23Weight2Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell23Weight2Data) (by decide +kernel) hp
    (RatInterval.point_contains (63533/300000:ℚ)) (RatInterval.point_contains (63533/300000:ℚ)) (RatInterval.point_contains (197/100:ℚ))
  have exactUpper : ((minor310Cell23Weight2Data.range (RatInterval.point (63533/300000:ℚ)) (RatInterval.point (63533/300000:ℚ)) (RatInterval.point (197/100:ℚ))).hi:ℝ)≤
      (((6401909/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell23Weight3First (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(39733/300000 : ℝ)^p) (63533/300000 : ℝ) := by
  let v0 : ℝ := (39733/300000 : ℝ)
  have h0 : (⟨(39733/300000:ℚ), (39733/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (39733/300000:ℚ)
  let v2 : ℝ := (63533/300000 : ℝ)
  have h2 : (⟨(63533/300000:ℚ), (63533/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (63533/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(149/125:ℚ), (299/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(524/125:ℚ), (1049/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(87083563829357/10000000000000:ℚ), (48053756293033/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (87083563829357,87320066707353)) (right:=powerIntervalFromScaled (203/100:ℚ) (95835707427736,96107512586066)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(7815885923/5000000000000:ℚ), (3151737819/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (39733/300000:ℚ) (15631771846,15758689095)) (right:=powerIntervalFromScaled (39733/300000:ℚ) (15631771846,15758689095)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(87099195601203/10000000000000:ℚ), (96123271275161/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(103822241156633/10000000000000:ℚ), (114963432445093/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(17516464077/2500000000000:ℚ), (70502240981/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (63533/300000:ℚ) (70065856308,70502240981)) (right:=powerIntervalFromScaled (63533/300000:ℚ) (70065856308,70502240981)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(293716069643/10000000000000:ℚ), (295827403157/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(25881603438369/2500000000000:ℚ), (2293394327509/200000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (25881603438369/2500000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell23Weight3Second (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((63533/300000 : ℝ)^p+(39733/300000 : ℝ)^p) (197/100 : ℝ)≤0 := by
  let v0 : ℝ := (63533/300000 : ℝ)
  have h0 : (⟨(63533/300000:ℚ), (63533/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (63533/300000:ℚ)
  let v2 : ℝ := (39733/300000 : ℝ)
  have h2 : (⟨(39733/300000:ℚ), (39733/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (39733/300000:ℚ)
  let v4 : ℝ := (197/100 : ℝ)
  have h4 : (⟨(197/100:ℚ), (197/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (197/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(149/125:ℚ), (299/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(524/125:ℚ), (1049/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(17516464077/2500000000000:ℚ), (70502240981/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (63533/300000:ℚ) (70065856308,70502240981)) (right:=powerIntervalFromScaled (63533/300000:ℚ) (70065856308,70502240981)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(7815885923/5000000000000:ℚ), (3151737819/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (39733/300000:ℚ) (15631771846,15758689095)) (right:=powerIntervalFromScaled (39733/300000:ℚ) (15631771846,15758689095)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(42848814077/5000000000000:ℚ), (21565232519/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(102151572759/10000000000000:ℚ), (103168072371/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(87083563829357/10000000000000:ℚ), (87320066707353/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (87083563829357,87320066707353)) (right:=powerIntervalFromScaled (197/100:ℚ) (87083563829357,87320066707353)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(45631787446583/1250000000000:ℚ), (183197499952027/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-73258569666259/2000000000000:ℚ), (-364951131500293/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-364951131500293/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell23Weight3Data : MinorBoxPowers := ⟨⟨(70065856308,70502240981),(70065856308,70502240981)⟩,⟨(87083563829357,87320066707353),(87083563829357,87320066707353)⟩,⟨(15631771846,15758689095),(15631771846,15758689095)⟩,⟨(3515052565409,3527365368152),(3515052565409,3527365368152)⟩,⟨(385590815468345,385918316579649),(387361251845256,387690669524179)⟩⟩

private theorem minor310Cell23Weight3 (p x y z : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(39733/300000:ℚ), (63533/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(39733/300000:ℚ), (63533/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(39733/300000 : ℝ)^p) : minorWeight p x y z≤(91479497/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(399/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(39733/300000:ℚ), (63533/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(39733/300000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell23Weight3First p hp y hy)
  have boundY : minorWeight p (63533/300000 : ℝ) y (39733/300000 : ℝ)≤minorWeight p (63533/300000 : ℝ) (197/100 : ℝ) (39733/300000 : ℝ) := by
    rw [minorWeight_swap p (63533/300000 : ℝ) y,minorWeight_swap p (63533/300000 : ℝ) (197/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(197/100 : ℝ)) (by norm_num : 0≤(63533/300000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell23Weight3Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell23Weight3Data) (by decide +kernel) hp
    (RatInterval.point_contains (63533/300000:ℚ)) (RatInterval.point_contains (197/100:ℚ)) (RatInterval.point_contains (39733/300000:ℚ))
  have exactUpper : ((minor310Cell23Weight3Data.range (RatInterval.point (63533/300000:ℚ)) (RatInterval.point (197/100:ℚ)) (RatInterval.point (39733/300000:ℚ))).hi:ℝ)≤
      (((91479497/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell23Weight4Corner0 : MinorBoxPowers := ⟨⟨(14253969470111,14260302109791),(14253969470111,14260302109791)⟩,⟨(14253969470111,14260302109791),(14253969470111,14260302109791)⟩,⟨(19201691974515,19217396939060),(19201691974515,19217396939060)⟩,⟨(13030756011540,13042336983873),(13030756011540,13042336983873)⟩,⟨(139513499078875,139599000441293),(139653459122892,139739078831713)⟩⟩
private theorem minor310Cell23Weight4Corner0Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (847301247/10000000000 : ℝ)≤minorWeight p (335233/300000 : ℝ) (335233/300000 : ℝ) (368033/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight4Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (335233/300000:ℚ))
    (RatInterval.point_contains (335233/300000:ℚ)) (RatInterval.point_contains (368033/300000:ℚ))
  have h0 : (((847301247/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight4Corner0.range
    (RatInterval.point (335233/300000:ℚ)) (RatInterval.point (335233/300000:ℚ))
    (RatInterval.point (368033/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight4Corner1 : MinorBoxPowers := ⟨⟨(14253969470111,14260302109791),(14253969470111,14260302109791)⟩,⟨(19201691974515,19217396939060),(19201691974515,19217396939060)⟩,⟨(19201691974515,19217396939060),(19201691974515,19217396939060)⟩,⟨(14564423241080,14582811265356),(14564423241080,14582811265356)⟩,⟨(164777176334585,164884539721337),(164976435594666,165083975190197)⟩⟩
private theorem minor310Cell23Weight4Corner1Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (847301247/10000000000 : ℝ)≤minorWeight p (335233/300000 : ℝ) (368033/300000 : ℝ) (368033/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight4Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (335233/300000:ℚ))
    (RatInterval.point_contains (368033/300000:ℚ)) (RatInterval.point_contains (368033/300000:ℚ))
  have h0 : (((847301247/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight4Corner1.range
    (RatInterval.point (335233/300000:ℚ)) (RatInterval.point (368033/300000:ℚ))
    (RatInterval.point (368033/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight4Corner2 : MinorBoxPowers := ⟨⟨(19201691974515,19217396939060),(19201691974515,19217396939060)⟩,⟨(14253969470111,14260302109791),(14253969470111,14260302109791)⟩,⟨(19201691974515,19217396939060),(19201691974515,19217396939060)⟩,⟨(14564423241080,14582811265356),(14564423241080,14582811265356)⟩,⟨(164777176334585,164884539721337),(164976435594666,165083975190197)⟩⟩
private theorem minor310Cell23Weight4Corner2Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (847301247/10000000000 : ℝ)≤minorWeight p (368033/300000 : ℝ) (335233/300000 : ℝ) (368033/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight4Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (368033/300000:ℚ))
    (RatInterval.point_contains (335233/300000:ℚ)) (RatInterval.point_contains (368033/300000:ℚ))
  have h0 : (((847301247/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight4Corner2.range
    (RatInterval.point (368033/300000:ℚ)) (RatInterval.point (335233/300000:ℚ))
    (RatInterval.point (368033/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight4Corner3 : MinorBoxPowers := ⟨⟨(19201691974515,19217396939060),(19201691974515,19217396939060)⟩,⟨(19201691974515,19217396939060),(19201691974515,19217396939060)⟩,⟨(19201691974515,19217396939060),(19201691974515,19217396939060)⟩,⟨(16278596894721,16305236144715),(16278596894721,16305236144715)⟩,⟨(191726402045805,191858080236071),(191990973807018,192122895292893)⟩⟩
private theorem minor310Cell23Weight4Corner3Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (847301247/10000000000 : ℝ)≤minorWeight p (368033/300000 : ℝ) (368033/300000 : ℝ) (368033/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight4Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (368033/300000:ℚ))
    (RatInterval.point_contains (368033/300000:ℚ)) (RatInterval.point_contains (368033/300000:ℚ))
  have h0 : (((847301247/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight4Corner3.range
    (RatInterval.point (368033/300000:ℚ)) (RatInterval.point (368033/300000:ℚ))
    (RatInterval.point (368033/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell23Weight4 (p x y z : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(335233/300000:ℚ), (368033/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(335233/300000:ℚ), (368033/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(335233/300000:ℚ), (368033/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (847301247/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(399/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(335233/300000:ℚ), (368033/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell23Weight4Corner0Sound p hp) (minor310Cell23Weight4Corner1Sound p hp) (minor310Cell23Weight4Corner2Sound p hp) (minor310Cell23Weight4Corner3Sound p hp)


private def minor310Cell23Weight5Corner0 : MinorBoxPowers := ⟨⟨(4642513041064,4646973675929),(4642513041064,4646973675929)⟩,⟨(9072405698817,9073511119310),(9072405698817,9073511119310)⟩,⟨(10989461737636,10990761155761),(10989461737636,10990761155761)⟩,⟨(7235559076553,7243393628917),(7235559076553,7243393628917)⟩,⟨(45972534375998,45988839502514),(45994085929411,46010403712464)⟩⟩
private theorem minor310Cell23Weight5Corner0Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (297899877/2000000000 : ℝ)≤minorWeight p (235967/300000 : ℝ) (97/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight5Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (235967/300000:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((297899877/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight5Corner0.range
    (RatInterval.point (235967/300000:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight5Corner1 : MinorBoxPowers := ⟨⟨(4642513041064,4646973675929),(4642513041064,4646973675929)⟩,⟨(10989461737636,10990761155761),(10989461737636,10990761155761)⟩,⟨(10989461737636,10990761155761),(10989461737636,10990761155761)⟩,⟨(7774033725122,7780583204867),(7774033725122,7780583204867)⟩,⟨(52148892432826,52168916850657),(52172219894087,52192258695321)⟩⟩
private theorem minor310Cell23Weight5Corner1Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (297899877/2000000000 : ℝ)≤minorWeight p (235967/300000 : ℝ) (103/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight5Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (235967/300000:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((297899877/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight5Corner1.range
    (RatInterval.point (235967/300000:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight5Corner2 : MinorBoxPowers := ⟨⟨(6389455908423,6393038974236),(6389455908423,6393038974236)⟩,⟨(9072405698817,9073511119310),(9072405698817,9073511119310)⟩,⟨(10989461737636,10990761155761),(10989461737636,10990761155761)⟩,⟨(8154176728188,8159743507199),(8154176728188,8159743507199)⟩,⟨(51588052218950,51607731563334),(51607751596767,51627443037830)⟩⟩
private theorem minor310Cell23Weight5Corner2Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (297899877/2000000000 : ℝ)≤minorWeight p (260767/300000 : ℝ) (97/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight5Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (260767/300000:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((297899877/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight5Corner2.range
    (RatInterval.point (260767/300000:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight5Corner3 : MinorBoxPowers := ⟨⟨(6389455908423,6393038974236),(6389455908423,6393038974236)⟩,⟨(10989461737636,10990761155761),(10989461737636,10990761155761)⟩,⟨(10989461737636,10990761155761),(10989461737636,10990761155761)⟩,⟨(8761015453659,8764892057597),(8761015453659,8764892057597)⟩,⟨(58050183850986,58073921512808),(58071522447694,58095273798524)⟩⟩
private theorem minor310Cell23Weight5Corner3Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (297899877/2000000000 : ℝ)≤minorWeight p (260767/300000 : ℝ) (103/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight5Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (260767/300000:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((297899877/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight5Corner3.range
    (RatInterval.point (260767/300000:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell23Weight5 (p x y z : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(235967/300000:ℚ), (260767/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (297899877/2000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(399/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell23Weight5Corner0Sound p hp) (minor310Cell23Weight5Corner1Sound p hp) (minor310Cell23Weight5Corner2Sound p hp) (minor310Cell23Weight5Corner3Sound p hp)


private def minor310Cell23Weight6Corner0 : MinorBoxPowers := ⟨⟨(9072405698817,9073511119310),(9072405698817,9073511119310)⟩,⟨(9072405698817,9073511119310),(9072405698817,9073511119310)⟩,⟨(6389455908423,6393038974236),(6389455908423,6393038974236)⟩,⟨(9297324482274,9299590271406),(9297324482274,9299590271406)⟩,⟨(45439842826588,45455835870087),(45457944245291,45473947869954)⟩⟩
private theorem minor310Cell23Weight6Corner0Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (57718251/312500000 : ℝ)≤minorWeight p (97/100 : ℝ) (97/100 : ℝ) (260767/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight6Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (97/100:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (260767/300000:ℚ))
  have h0 : (((57718251/312500000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight6Corner0.range
    (RatInterval.point (97/100:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (260767/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight6Corner1 : MinorBoxPowers := ⟨⟨(9072405698817,9073511119310),(9072405698817,9073511119310)⟩,⟨(10989461737636,10990761155761),(10989461737636,10990761155761)⟩,⟨(6389455908423,6393038974236),(6389455908423,6393038974236)⟩,⟨(9989236949612,9989272927125),(9989236949612,9989272927125)⟩,⟨(51588052218950,51607731563334),(51607751596767,51627443037830)⟩⟩
private theorem minor310Cell23Weight6Corner1Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (57718251/312500000 : ℝ)≤minorWeight p (97/100 : ℝ) (103/100 : ℝ) (260767/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight6Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (97/100:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (260767/300000:ℚ))
  have h0 : (((57718251/312500000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight6Corner1.range
    (RatInterval.point (97/100:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (260767/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight6Corner2 : MinorBoxPowers := ⟨⟨(10989461737636,10990761155761),(10989461737636,10990761155761)⟩,⟨(9072405698817,9073511119310),(9072405698817,9073511119310)⟩,⟨(6389455908423,6393038974236),(6389455908423,6393038974236)⟩,⟨(9989236949612,9989272927125),(9989236949612,9989272927125)⟩,⟨(51588052218950,51607731563334),(51607751596767,51627443037830)⟩⟩
private theorem minor310Cell23Weight6Corner2Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (57718251/312500000 : ℝ)≤minorWeight p (103/100 : ℝ) (97/100 : ℝ) (260767/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight6Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (103/100:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (260767/300000:ℚ))
  have h0 : (((57718251/312500000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight6Corner2.range
    (RatInterval.point (103/100:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (260767/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight6Corner3 : MinorBoxPowers := ⟨⟨(10989461737636,10990761155761),(10989461737636,10990761155761)⟩,⟨(10989461737636,10990761155761),(10989461737636,10990761155761)⟩,⟨(6389455908423,6393038974236),(6389455908423,6393038974236)⟩,⟨(10730104305712,10732641957992),(10730104305712,10732641957992)⟩,⟨(58050183850986,58073921512808),(58071522447694,58095273798524)⟩⟩
private theorem minor310Cell23Weight6Corner3Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (57718251/312500000 : ℝ)≤minorWeight p (103/100 : ℝ) (103/100 : ℝ) (260767/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight6Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (103/100:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (260767/300000:ℚ))
  have h0 : (((57718251/312500000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight6Corner3.range
    (RatInterval.point (103/100:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (260767/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell23Weight6 (p x y z : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(235967/300000:ℚ), (260767/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (57718251/312500000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(399/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(235967/300000:ℚ), (260767/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell23Weight6Corner0Sound p hp) (minor310Cell23Weight6Corner1Sound p hp) (minor310Cell23Weight6Corner2Sound p hp) (minor310Cell23Weight6Corner3Sound p hp)


private theorem minor310Cell23Weight7First (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(30233/300000:ℚ), (73033/300000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(97/50 : ℝ)^p) (73033/300000 : ℝ) := by
  let v0 : ℝ := (97/50 : ℝ)
  have h0 : (⟨(97/50:ℚ), (97/50:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97/50:ℚ)
  let v2 : ℝ := (73033/300000 : ℝ)
  have h2 : (⟨(73033/300000:ℚ), (73033/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (73033/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(149/125:ℚ), (299/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(524/125:ℚ), (1049/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(652737443/1000000000000:ℚ), (109997306803/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (30233/300000:ℚ) (6527374430,6587567618)) (right:=powerIntervalFromScaled (73033/300000:ℚ) (109377412058,109997306803)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(129563642161/15625000000:ℚ), (16628164969169/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (82920730983040,83140824845845)) (right:=powerIntervalFromScaled (97/50:ℚ) (82920730983040,83140824845845)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(8292725835747/1000000000000:ℚ), (10406352769081/1250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(12356161495263/1250000000000:ℚ), (12445997911821/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(54688706029/5000000000000:ℚ), (109997306803/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (73033/300000:ℚ) (109377412058,109997306803)) (right:=powerIntervalFromScaled (73033/300000:ℚ) (109377412058,109997306803)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(458510111347/10000000000000:ℚ), (230774349673/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(49193871631379/5000000000000:ℚ), (99109473183221/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (49193871631379/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell23Weight7Second (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((73033/300000 : ℝ)^p+(97/50 : ℝ)^p) (73033/300000 : ℝ) := by
  let v0 : ℝ := (73033/300000 : ℝ)
  have h0 : (⟨(73033/300000:ℚ), (73033/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (73033/300000:ℚ)
  let v2 : ℝ := (97/50 : ℝ)
  have h2 : (⟨(97/50:ℚ), (97/50:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97/50:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(149/125:ℚ), (299/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(524/125:ℚ), (1049/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(54688706029/5000000000000:ℚ), (109997306803/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (73033/300000:ℚ) (109377412058,109997306803)) (right:=powerIntervalFromScaled (73033/300000:ℚ) (109377412058,109997306803)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(129563642161/15625000000:ℚ), (16628164969169/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (82920730983040,83140824845845)) (right:=powerIntervalFromScaled (97/50:ℚ) (82920730983040,83140824845845)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(41515054197549/5000000000000:ℚ), (10406352769081/1250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(24742972301739/2500000000000:ℚ), (12445997911821/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(458510111347/10000000000000:ℚ), (230774349673/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(9851034050761/1000000000000:ℚ), (99109473183221/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (9851034050761/1000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell23Weight7Data : MinorBoxPowers := ⟨⟨(109377412058,109997306803),(109377412058,109997306803)⟩,⟨(109377412058,109997306803),(109377412058,109997306803)⟩,⟨(82920730983040,83140824845845),(82920730983040,83140824845845)⟩,⟨(340614979348,344486779983),(340614979348,344486779983)⟩,⟨(356003670729382,356299429552105),(357603720354895,357901181550254)⟩⟩

private theorem minor310Cell23Weight7 (p x y z : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(30233/300000:ℚ), (73033/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(30233/300000:ℚ), (73033/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(97/50 : ℝ)^p) : minorWeight p x y z≤(604781/625000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(399/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(30233/300000:ℚ), (73033/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(30233/300000:ℚ), (73033/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(97/50 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell23Weight7First p hp y hy)
  have boundY : minorWeight p (73033/300000 : ℝ) y (97/50 : ℝ)≤minorWeight p (73033/300000 : ℝ) (73033/300000 : ℝ) (97/50 : ℝ) := by
    rw [minorWeight_swap p (73033/300000 : ℝ) y,minorWeight_swap p (73033/300000 : ℝ) (73033/300000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(73033/300000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell23Weight7Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell23Weight7Data) (by decide +kernel) hp
    (RatInterval.point_contains (73033/300000:ℚ)) (RatInterval.point_contains (73033/300000:ℚ)) (RatInterval.point_contains (97/50:ℚ))
  have exactUpper : ((minor310Cell23Weight7Data.range (RatInterval.point (73033/300000:ℚ)) (RatInterval.point (73033/300000:ℚ)) (RatInterval.point (97/50:ℚ))).hi:ℝ)≤
      (((604781/625000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell23Weight8First (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(30233/300000 : ℝ)^p) (73033/300000 : ℝ) := by
  let v0 : ℝ := (30233/300000 : ℝ)
  have h0 : (⟨(30233/300000:ℚ), (30233/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (30233/300000:ℚ)
  let v2 : ℝ := (73033/300000 : ℝ)
  have h2 : (⟨(73033/300000:ℚ), (73033/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (73033/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(149/125:ℚ), (299/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(524/125:ℚ), (1049/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(129563642161/15625000000:ℚ), (12590113616343/1250000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (82920730983040,83140824845845)) (right:=powerIntervalFromScaled (103/50:ℚ) (100430162967003,100720908930744)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(652737443/1000000000000:ℚ), (3293783809/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (30233/300000:ℚ) (6527374430,6587567618)) (right:=powerIntervalFromScaled (30233/300000:ℚ) (6527374430,6587567618)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(8292725835747/1000000000000:ℚ), (50363748249181/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(12356161495263/1250000000000:ℚ), (120470085812041/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(54688706029/5000000000000:ℚ), (109997306803/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (73033/300000:ℚ) (109377412058,109997306803)) (right:=powerIntervalFromScaled (73033/300000:ℚ) (109377412058,109997306803)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(458510111347/10000000000000:ℚ), (230774349673/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(49193871631379/5000000000000:ℚ), (60005787850347/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (49193871631379/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell23Weight8Second (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((73033/300000 : ℝ)^p+(30233/300000 : ℝ)^p) (97/50 : ℝ)≤0 := by
  let v0 : ℝ := (73033/300000 : ℝ)
  have h0 : (⟨(73033/300000:ℚ), (73033/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (73033/300000:ℚ)
  let v2 : ℝ := (30233/300000 : ℝ)
  have h2 : (⟨(30233/300000:ℚ), (30233/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (30233/300000:ℚ)
  let v4 : ℝ := (97/50 : ℝ)
  have h4 : (⟨(97/50:ℚ), (97/50:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97/50:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(149/125:ℚ), (299/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(524/125:ℚ), (1049/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(54688706029/5000000000000:ℚ), (109997306803/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (73033/300000:ℚ) (109377412058,109997306803)) (right:=powerIntervalFromScaled (73033/300000:ℚ) (109377412058,109997306803)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(652737443/1000000000000:ℚ), (3293783809/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (30233/300000:ℚ) (6527374430,6587567618)) (right:=powerIntervalFromScaled (30233/300000:ℚ) (6527374430,6587567618)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(14488098311/1250000000000:ℚ), (116584874421/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(138158505493/10000000000000:ℚ), (8714719363/625000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(129563642161/15625000000:ℚ), (16628164969169/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (82920730983040,83140824845845)) (right:=powerIntervalFromScaled (97/50:ℚ) (82920730983040,83140824845845)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(347603704280903/10000000000000:ℚ), (174429450526583/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-348720742547673/10000000000000:ℚ), (-69492853754219/2000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-69492853754219/2000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell23Weight8Data : MinorBoxPowers := ⟨⟨(109377412058,109997306803),(109377412058,109997306803)⟩,⟨(82920730983040,83140824845845),(82920730983040,83140824845845)⟩,⟨(6527374430,6587567618),(6527374430,6587567618)⟩,⟨(4077019048795,4089271465999),(4077019048795,4089271465999)⟩,⟨(355261148891828,355556118276559),(356855794376507,357152459608276)⟩⟩

private theorem minor310Cell23Weight8 (p x y z : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(30233/300000:ℚ), (73033/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(30233/300000:ℚ), (73033/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(30233/300000 : ℝ)^p) : minorWeight p x y z≤(11510607/1000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(399/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(30233/300000:ℚ), (73033/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(30233/300000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell23Weight8First p hp y hy)
  have boundY : minorWeight p (73033/300000 : ℝ) y (30233/300000 : ℝ)≤minorWeight p (73033/300000 : ℝ) (97/50 : ℝ) (30233/300000 : ℝ) := by
    rw [minorWeight_swap p (73033/300000 : ℝ) y,minorWeight_swap p (73033/300000 : ℝ) (97/50 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(97/50 : ℝ)) (by norm_num : 0≤(73033/300000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell23Weight8Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell23Weight8Data) (by decide +kernel) hp
    (RatInterval.point_contains (73033/300000:ℚ)) (RatInterval.point_contains (97/50:ℚ)) (RatInterval.point_contains (30233/300000:ℚ))
  have exactUpper : ((minor310Cell23Weight8Data.range (RatInterval.point (73033/300000:ℚ)) (RatInterval.point (97/50:ℚ)) (RatInterval.point (30233/300000:ℚ))).hi:ℝ)≤
      (((11510607/1000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell23Weight9Corner0 : MinorBoxPowers := ⟨⟨(12439384306346,12442787403225),(12439384306346,12442787403225)⟩,⟨(12439384306346,12442787403225),(12439384306346,12442787403225)⟩,⟨(21631914629138,21652840600671),(21631914629138,21652840600671)⟩,⟨(11770696855569,11777138058765),(11770696855569,11777138058765)⟩,⟨(133651051909074,133731625896359),(133785493767868,133866180092811)⟩⟩
private theorem minor310Cell23Weight9Corner0Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (757296207/10000000000 : ℝ)≤minorWeight p (321233/300000 : ℝ) (321233/300000 : ℝ) (382033/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight9Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (321233/300000:ℚ))
    (RatInterval.point_contains (321233/300000:ℚ)) (RatInterval.point_contains (382033/300000:ℚ))
  have h0 : (((757296207/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight9Corner0.range
    (RatInterval.point (321233/300000:ℚ)) (RatInterval.point (321233/300000:ℚ))
    (RatInterval.point (382033/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight9Corner1 : MinorBoxPowers := ⟨⟨(12439384306346,12442787403225),(12439384306346,12442787403225)⟩,⟨(21631914629138,21652840600671),(21631914629138,21652840600671)⟩,⟨(21631914629138,21652840600671),(21631914629138,21652840600671)⟩,⟨(14472274771581,14490237826989),(14472274771581,14490237826989)⟩,⟨(181171025940951,181293068165253),(181419361400023,181541628717043)⟩⟩
private theorem minor310Cell23Weight9Corner1Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (757296207/10000000000 : ℝ)≤minorWeight p (321233/300000 : ℝ) (382033/300000 : ℝ) (382033/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight9Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (321233/300000:ℚ))
    (RatInterval.point_contains (382033/300000:ℚ)) (RatInterval.point_contains (382033/300000:ℚ))
  have h0 : (((757296207/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight9Corner1.range
    (RatInterval.point (321233/300000:ℚ)) (RatInterval.point (382033/300000:ℚ))
    (RatInterval.point (382033/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight9Corner2 : MinorBoxPowers := ⟨⟨(21631914629138,21652840600671),(21631914629138,21652840600671)⟩,⟨(12439384306346,12442787403225),(12439384306346,12442787403225)⟩,⟨(21631914629138,21652840600671),(21631914629138,21652840600671)⟩,⟨(14472274771581,14490237826989),(14472274771581,14490237826989)⟩,⟨(181171025940951,181293068165253),(181419361400023,181541628717043)⟩⟩
private theorem minor310Cell23Weight9Corner2Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (757296207/10000000000 : ℝ)≤minorWeight p (382033/300000 : ℝ) (321233/300000 : ℝ) (382033/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight9Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (382033/300000:ℚ))
    (RatInterval.point_contains (321233/300000:ℚ)) (RatInterval.point_contains (382033/300000:ℚ))
  have h0 : (((757296207/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight9Corner2.range
    (RatInterval.point (382033/300000:ℚ)) (RatInterval.point (321233/300000:ℚ))
    (RatInterval.point (382033/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight9Corner3 : MinorBoxPowers := ⟨⟨(21631914629138,21652840600671),(21631914629138,21652840600671)⟩,⟨(21631914629138,21652840600671),(21631914629138,21652840600671)⟩,⟨(21631914629138,21652840600671),(21631914629138,21652840600671)⟩,⟨(17793911408484,17828354497929),(17793911408484,17828354497929)⟩,⟨(234411399972149,234583355306578),(234794009500022,234966334581583)⟩⟩
private theorem minor310Cell23Weight9Corner3Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (757296207/10000000000 : ℝ)≤minorWeight p (382033/300000 : ℝ) (382033/300000 : ℝ) (382033/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight9Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (382033/300000:ℚ))
    (RatInterval.point_contains (382033/300000:ℚ)) (RatInterval.point_contains (382033/300000:ℚ))
  have h0 : (((757296207/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight9Corner3.range
    (RatInterval.point (382033/300000:ℚ)) (RatInterval.point (382033/300000:ℚ))
    (RatInterval.point (382033/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell23Weight9 (p x y z : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(321233/300000:ℚ), (382033/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(321233/300000:ℚ), (382033/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(321233/300000:ℚ), (382033/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (757296207/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(399/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(321233/300000:ℚ), (382033/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell23Weight9Corner0Sound p hp) (minor310Cell23Weight9Corner1Sound p hp) (minor310Cell23Weight9Corner2Sound p hp) (minor310Cell23Weight9Corner3Sound p hp)


private def minor310Cell23Weight10Corner0 : MinorBoxPowers := ⟨⟨(4335368891872,4339906192741),(4335368891872,4339906192741)⟩,⟨(8631589451019,8633179326921),(8631589451019,8633179326921)⟩,⟨(11508512641664,11510539095588),(11508512641664,11510539095588)⟩,⟨(6922336902493,6930858045132),(6922336902493,6930858045132)⟩,⟨(45256316465722,45272202323909),(45281749081042,45297649782380)⟩⟩
private theorem minor310Cell23Weight10Corner0Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (176381483/1250000000 : ℝ)≤minorWeight p (76989/100000 : ℝ) (191/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight10Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (76989/100000:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((176381483/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight10Corner0.range
    (RatInterval.point (76989/100000:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight10Corner1 : MinorBoxPowers := ⟨⟨(4335368891872,4339906192741),(4335368891872,4339906192741)⟩,⟨(11508512641664,11510539095588),(11508512641664,11510539095588)⟩,⟨(11508512641664,11510539095588),(11508512641664,11510539095588)⟩,⟨(7709598883222,7716308867173),(7709598883222,7716308867173)⟩,⟨(54586768970968,54608309477037),(54615688069748,54637246714560)⟩⟩
private theorem minor310Cell23Weight10Corner1Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (176381483/1250000000 : ℝ)≤minorWeight p (76989/100000 : ℝ) (209/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight10Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (76989/100000:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((176381483/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight10Corner1.range
    (RatInterval.point (76989/100000:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight10Corner2 : MinorBoxPowers := ⟨⟨(6789313122453,6792604360262),(6789313122453,6792604360262)⟩,⟨(8631589451019,8633179326921),(8631589451019,8633179326921)⟩,⟨(11508512641664,11510539095588),(11508512641664,11510539095588)⟩,⟨(8187480383124,8192958212179),(8187480383124,8192958212179)⟩,⟨(53170528208773,53191184813205),(53193534658963,53214205552652)⟩⟩
private theorem minor310Cell23Weight10Corner2Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (176381483/1250000000 : ℝ)≤minorWeight p (88589/100000 : ℝ) (191/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight10Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (88589/100000:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((176381483/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight10Corner2.range
    (RatInterval.point (88589/100000:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight10Corner3 : MinorBoxPowers := ⟨⟨(6789313122453,6792604360262),(6789313122453,6792604360262)⟩,⟨(11508512641664,11510539095588),(11508512641664,11510539095588)⟩,⟨(11508512641664,11510539095588),(11508512641664,11510539095588)⟩,⟨(9118624318242,9121438599570),(9118624318242,9121438599570)⟩,⟨(63099268891530,63126295053108),(63125495122958,63152538617968)⟩⟩
private theorem minor310Cell23Weight10Corner3Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (176381483/1250000000 : ℝ)≤minorWeight p (88589/100000 : ℝ) (209/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight10Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (88589/100000:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((176381483/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight10Corner3.range
    (RatInterval.point (88589/100000:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell23Weight10 (p x y z : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(76989/100000:ℚ), (88589/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (176381483/1250000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(399/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell23Weight10Corner0Sound p hp) (minor310Cell23Weight10Corner1Sound p hp) (minor310Cell23Weight10Corner2Sound p hp) (minor310Cell23Weight10Corner3Sound p hp)


private def minor310Cell23Weight11Corner0 : MinorBoxPowers := ⟨⟨(8631589451019,8633179326921),(8631589451019,8633179326921)⟩,⟨(8631589451019,8633179326921),(8631589451019,8633179326921)⟩,⟨(6789313122453,6792604360262),(6789313122453,6792604360262)⟩,⟨(8957113240533,8960413214443),(8957113240533,8960413214443)⟩,⟨(43944963309796,43960088375471),(43964906839000,43980043407600)⟩⟩
private theorem minor310Cell23Weight11Corner0Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (54958193/312500000 : ℝ)≤minorWeight p (191/200 : ℝ) (191/200 : ℝ) (88589/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight11Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (191/200:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (88589/100000:ℚ))
  have h0 : (((54958193/312500000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight11Corner0.range
    (RatInterval.point (191/200:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (88589/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight11Corner1 : MinorBoxPowers := ⟨⟨(8631589451019,8633179326921),(8631589451019,8633179326921)⟩,⟨(11508512641664,11510539095588),(11508512641664,11510539095588)⟩,⟨(6789313122453,6792604360262),(6789313122453,6792604360262)⟩,⟨(9975785808870,9975866694990),(9975785808870,9975866694990)⟩,⟨(53170528208773,53191184813205),(53193534658963,53214205552652)⟩⟩
private theorem minor310Cell23Weight11Corner1Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (54958193/312500000 : ℝ)≤minorWeight p (191/200 : ℝ) (209/200 : ℝ) (88589/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight11Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (191/200:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (88589/100000:ℚ))
  have h0 : (((54958193/312500000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight11Corner1.range
    (RatInterval.point (191/200:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (88589/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight11Corner2 : MinorBoxPowers := ⟨⟨(11508512641664,11510539095588),(11508512641664,11510539095588)⟩,⟨(8631589451019,8633179326921),(8631589451019,8633179326921)⟩,⟨(6789313122453,6792604360262),(6789313122453,6792604360262)⟩,⟨(9975785808870,9975866694990),(9975785808870,9975866694990)⟩,⟨(53170528208773,53191184813205),(53193534658963,53214205552652)⟩⟩
private theorem minor310Cell23Weight11Corner2Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (54958193/312500000 : ℝ)≤minorWeight p (209/200 : ℝ) (191/200 : ℝ) (88589/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight11Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (209/200:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (88589/100000:ℚ))
  have h0 : (((54958193/312500000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight11Corner2.range
    (RatInterval.point (209/200:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (88589/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight11Corner3 : MinorBoxPowers := ⟨⟨(11508512641664,11510539095588),(11508512641664,11510539095588)⟩,⟨(11508512641664,11510539095588),(11508512641664,11510539095588)⟩,⟨(6789313122453,6792604360262),(6789313122453,6792604360262)⟩,⟨(11106398101795,11110309742891),(11106398101795,11110309742891)⟩,⟨(63099268891530,63126295053108),(63125495122958,63152538617968)⟩⟩
private theorem minor310Cell23Weight11Corner3Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (54958193/312500000 : ℝ)≤minorWeight p (209/200 : ℝ) (209/200 : ℝ) (88589/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight11Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (209/200:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (88589/100000:ℚ))
  have h0 : (((54958193/312500000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight11Corner3.range
    (RatInterval.point (209/200:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (88589/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell23Weight11 (p x y z : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(76989/100000:ℚ), (88589/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (54958193/312500000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(399/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(76989/100000:ℚ), (88589/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell23Weight11Corner0Sound p hp) (minor310Cell23Weight11Corner1Sound p hp) (minor310Cell23Weight11Corner2Sound p hp) (minor310Cell23Weight11Corner3Sound p hp)


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private theorem minor310Cell23Weight12First (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(6911/100000:ℚ), (27511/100000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(191/100 : ℝ)^p) (27511/100000 : ℝ) := by
  let v0 : ℝ := (191/100 : ℝ)
  have h0 : (⟨(191/100:ℚ), (191/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (191/100:ℚ)
  let v2 : ℝ := (27511/100000 : ℝ)
  have h2 : (⟨(27511/100000:ℚ), (27511/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (27511/100000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(149/125:ℚ), (299/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(524/125:ℚ), (1049/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(1955116737/10000000000000:ℚ), (162519079947/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6911/100000:ℚ) (1955116737,1976125538)) (right:=powerIntervalFromScaled (27511/100000:ℚ) (161682263499,162519079947)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(78896640019817/10000000000000:ℚ), (3955056081663/500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (78896640019817,79101121633260)) (right:=powerIntervalFromScaled (191/100:ℚ) (78896640019817,79101121633260)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(39449297568277/5000000000000:ℚ), (79263640713207/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(23511781350693/2500000000000:ℚ), (23699828573249/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(161682263499/10000000000000:ℚ), (162519079947/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (27511/100000:ℚ) (161682263499,162519079947)) (right:=powerIntervalFromScaled (27511/100000:ℚ) (161682263499,162519079947)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(677772048587/10000000000000:ℚ), (340965029729/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(46682597671657/5000000000000:ℚ), (94121542244409/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (46682597671657/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell23Weight12Second (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((27511/100000 : ℝ)^p+(191/100 : ℝ)^p) (27511/100000 : ℝ) := by
  let v0 : ℝ := (27511/100000 : ℝ)
  have h0 : (⟨(27511/100000:ℚ), (27511/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (27511/100000:ℚ)
  let v2 : ℝ := (191/100 : ℝ)
  have h2 : (⟨(191/100:ℚ), (191/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (191/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(149/125:ℚ), (299/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(524/125:ℚ), (1049/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(161682263499/10000000000000:ℚ), (162519079947/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (27511/100000:ℚ) (161682263499,162519079947)) (right:=powerIntervalFromScaled (27511/100000:ℚ) (161682263499,162519079947)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(78896640019817/10000000000000:ℚ), (3955056081663/500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (78896640019817,79101121633260)) (right:=powerIntervalFromScaled (191/100:ℚ) (78896640019817,79101121633260)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(19764580570829/2500000000000:ℚ), (79263640713207/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(5889845010107/625000000000:ℚ), (23699828573249/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(677772048587/10000000000000:ℚ), (340965029729/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(46777795051127/5000000000000:ℚ), (94121542244409/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (46777795051127/5000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell23Weight12Data : MinorBoxPowers := ⟨⟨(161682263499,162519079947),(161682263499,162519079947)⟩,⟨(161682263499,162519079947),(161682263499,162519079947)⟩,⟨(78896640019817,79101121633260),(78896640019817,79101121633260)⟩,⟨(456351259525,461087344750),(456351259525,461087344750)⟩,⟨(328155627735022,328422032518239),(329597309244805,329865220561577)⟩⟩

private theorem minor310Cell23Weight12 (p x y z : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(6911/100000:ℚ), (27511/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(6911/100000:ℚ), (27511/100000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(191/100 : ℝ)^p) : minorWeight p x y z≤(112407/80000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(399/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(6911/100000:ℚ), (27511/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(6911/100000:ℚ), (27511/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(191/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell23Weight12First p hp y hy)
  have boundY : minorWeight p (27511/100000 : ℝ) y (191/100 : ℝ)≤minorWeight p (27511/100000 : ℝ) (27511/100000 : ℝ) (191/100 : ℝ) := by
    rw [minorWeight_swap p (27511/100000 : ℝ) y,minorWeight_swap p (27511/100000 : ℝ) (27511/100000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(27511/100000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell23Weight12Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell23Weight12Data) (by decide +kernel) hp
    (RatInterval.point_contains (27511/100000:ℚ)) (RatInterval.point_contains (27511/100000:ℚ)) (RatInterval.point_contains (191/100:ℚ))
  have exactUpper : ((minor310Cell23Weight12Data.range (RatInterval.point (27511/100000:ℚ)) (RatInterval.point (27511/100000:ℚ)) (RatInterval.point (191/100:ℚ))).hi:ℝ)≤
      (((112407/80000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell23Weight13First (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(6911/100000 : ℝ)^p) (27511/100000 : ℝ) := by
  let v0 : ℝ := (6911/100000 : ℝ)
  have h0 : (⟨(6911/100000:ℚ), (6911/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (6911/100000:ℚ)
  let v2 : ℝ := (27511/100000 : ℝ)
  have h2 : (⟨(27511/100000:ℚ), (27511/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (27511/100000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(149/125:ℚ), (299/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(524/125:ℚ), (1049/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(78896640019817/10000000000000:ℚ), (52742114197559/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (78896640019817,79101121633260)) (right:=powerIntervalFromScaled (209/100:ℚ) (105173649784126,105484228395118)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(1955116737/10000000000000:ℚ), (988062769/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6911/100000:ℚ) (1955116737,1976125538)) (right:=powerIntervalFromScaled (6911/100000:ℚ) (1955116737,1976125538)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(39449297568277/5000000000000:ℚ), (6592887782541/625000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(23511781350693/2500000000000:ℚ), (25232300121341/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(161682263499/10000000000000:ℚ), (162519079947/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (27511/100000:ℚ) (161682263499,162519079947)) (right:=powerIntervalFromScaled (27511/100000:ℚ) (161682263499,162519079947)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(677772048587/10000000000000:ℚ), (340965029729/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(46682597671657/5000000000000:ℚ), (62741864279059/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (46682597671657/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell23Weight13Second (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((27511/100000 : ℝ)^p+(6911/100000 : ℝ)^p) (191/100 : ℝ)≤0 := by
  let v0 : ℝ := (27511/100000 : ℝ)
  have h0 : (⟨(27511/100000:ℚ), (27511/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (27511/100000:ℚ)
  let v2 : ℝ := (6911/100000 : ℝ)
  have h2 : (⟨(6911/100000:ℚ), (6911/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (6911/100000:ℚ)
  let v4 : ℝ := (191/100 : ℝ)
  have h4 : (⟨(191/100:ℚ), (191/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (191/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(149/125:ℚ), (299/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(524/125:ℚ), (1049/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(161682263499/10000000000000:ℚ), (162519079947/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (27511/100000:ℚ) (161682263499,162519079947)) (right:=powerIntervalFromScaled (27511/100000:ℚ) (161682263499,162519079947)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(1955116737/10000000000000:ℚ), (988062769/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6911/100000:ℚ) (1955116737,1976125538)) (right:=powerIntervalFromScaled (6911/100000:ℚ) (1955116737,1976125538)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(40909345059/2500000000000:ℚ), (32899041097/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(195055757241/10000000000000:ℚ), (196736265761/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(78896640019817/10000000000000:ℚ), (3955056081663/500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (78896640019817,79101121633260)) (right:=powerIntervalFromScaled (191/100:ℚ) (78896640019817,79101121633260)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(2583864960649/78125000000:ℚ), (331908306373159/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-165856625307959/5000000000000:ℚ), (-330537978697311/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-330537978697311/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell23Weight13Data : MinorBoxPowers := ⟨⟨(161682263499,162519079947),(161682263499,162519079947)⟩,⟨(78896640019817,79101121633260),(78896640019817,79101121633260)⟩,⟨(1955116737,1976125538),(1955116737,1976125538)⟩,⟨(4631967824929,4643905515204),(4631967824929,4643905515204)⟩,⟨(327040396130568,327305636525749),(328474381190466,328741118939136)⟩⟩

private theorem minor310Cell23Weight13 (p x y z : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(6911/100000:ℚ), (27511/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(6911/100000:ℚ), (27511/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(6911/100000 : ℝ)^p) : minorWeight p x y z≤(70998959/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(399/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(6911/100000:ℚ), (27511/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(6911/100000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell23Weight13First p hp y hy)
  have boundY : minorWeight p (27511/100000 : ℝ) y (6911/100000 : ℝ)≤minorWeight p (27511/100000 : ℝ) (191/100 : ℝ) (6911/100000 : ℝ) := by
    rw [minorWeight_swap p (27511/100000 : ℝ) y,minorWeight_swap p (27511/100000 : ℝ) (191/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(191/100 : ℝ)) (by norm_num : 0≤(27511/100000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell23Weight13Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell23Weight13Data) (by decide +kernel) hp
    (RatInterval.point_contains (27511/100000:ℚ)) (RatInterval.point_contains (191/100:ℚ)) (RatInterval.point_contains (6911/100000:ℚ))
  have exactUpper : ((minor310Cell23Weight13Data.range (RatInterval.point (27511/100000:ℚ)) (RatInterval.point (191/100:ℚ)) (RatInterval.point (6911/100000:ℚ))).hi:ℝ)≤
      (((70998959/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell23Weight14Corner0 : MinorBoxPowers := ⟨⟨(10790122347378,10791150649404),(10790122347378,10791150649404)⟩,⟨(10790122347378,10791150649404),(10790122347378,10791150649404)⟩,⟨(24265402857566,24292373306865),(24265402857566,24292373306865)⟩,⟨(10584401624198,10586419113878),(10584401624198,10586419113878)⟩,⟨(130443555819600,130521459072093),(130582892042905,130660910936257)⟩⟩
private theorem minor310Cell23Weight14Corner0Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (679593549/10000000000 : ℝ)≤minorWeight p (102411/100000 : ℝ) (102411/100000 : ℝ) (132011/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight14Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (102411/100000:ℚ))
    (RatInterval.point_contains (102411/100000:ℚ)) (RatInterval.point_contains (132011/100000:ℚ))
  have h0 : (((679593549/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight14Corner0.range
    (RatInterval.point (102411/100000:ℚ)) (RatInterval.point (102411/100000:ℚ))
    (RatInterval.point (132011/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight14Corner1 : MinorBoxPowers := ⟨⟨(10790122347378,10791150649404),(10790122347378,10791150649404)⟩,⟨(24265402857566,24292373306865),(24265402857566,24292373306865)⟩,⟨(24265402857566,24292373306865),(24265402857566,24292373306865)⟩,⟨(14325190944051,14342479784011),(14325190944051,14342479784011)⟩,⟨(201457208006963,201597889424202),(201772181936022,201913156632794)⟩⟩
private theorem minor310Cell23Weight14Corner1Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (679593549/10000000000 : ℝ)≤minorWeight p (102411/100000 : ℝ) (132011/100000 : ℝ) (132011/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight14Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (102411/100000:ℚ))
    (RatInterval.point_contains (132011/100000:ℚ)) (RatInterval.point_contains (132011/100000:ℚ))
  have h0 : (((679593549/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight14Corner1.range
    (RatInterval.point (102411/100000:ℚ)) (RatInterval.point (132011/100000:ℚ))
    (RatInterval.point (132011/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight14Corner2 : MinorBoxPowers := ⟨⟨(24265402857566,24292373306865),(24265402857566,24292373306865)⟩,⟨(10790122347378,10791150649404),(10790122347378,10791150649404)⟩,⟨(24265402857566,24292373306865),(24265402857566,24292373306865)⟩,⟨(14325190944051,14342479784011),(14325190944051,14342479784011)⟩,⟨(201457208006963,201597889424202),(201772181936022,201913156632794)⟩⟩
private theorem minor310Cell23Weight14Corner2Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (679593549/10000000000 : ℝ)≤minorWeight p (132011/100000 : ℝ) (102411/100000 : ℝ) (132011/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight14Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (132011/100000:ℚ))
    (RatInterval.point_contains (102411/100000:ℚ)) (RatInterval.point_contains (132011/100000:ℚ))
  have h0 : (((679593549/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight14Corner2.range
    (RatInterval.point (132011/100000:ℚ)) (RatInterval.point (102411/100000:ℚ))
    (RatInterval.point (132011/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight14Corner3 : MinorBoxPowers := ⟨⟨(24265402857566,24292373306865),(24265402857566,24292373306865)⟩,⟨(24265402857566,24292373306865),(24265402857566,24292373306865)⟩,⟨(24265402857566,24292373306865),(24265402857566,24292373306865)⟩,⟨(19388067731136,19431190484903),(19388067731136,19431190484903)⟩,⟨(284533445628675,284754994954612),(285067077620713,285289166715278)⟩⟩
private theorem minor310Cell23Weight14Corner3Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (679593549/10000000000 : ℝ)≤minorWeight p (132011/100000 : ℝ) (132011/100000 : ℝ) (132011/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight14Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (132011/100000:ℚ))
    (RatInterval.point_contains (132011/100000:ℚ)) (RatInterval.point_contains (132011/100000:ℚ))
  have h0 : (((679593549/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight14Corner3.range
    (RatInterval.point (132011/100000:ℚ)) (RatInterval.point (132011/100000:ℚ))
    (RatInterval.point (132011/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell23Weight14 (p x y z : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(102411/100000:ℚ), (132011/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(102411/100000:ℚ), (132011/100000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(102411/100000:ℚ), (132011/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (679593549/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(399/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(102411/100000:ℚ), (132011/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell23Weight14Corner0Sound p hp) (minor310Cell23Weight14Corner1Sound p hp) (minor310Cell23Weight14Corner2Sound p hp) (minor310Cell23Weight14Corner3Sound p hp)


private def minor310Cell23Weight15Corner0 : MinorBoxPowers := ⟨⟨(4042484406315,4047069459855),(4042484406315,4047069459855)⟩,⟨(8205718610342,8207749790302),(8205718610342,8207749790302)⟩,⟨(12044154611099,12046962137226),(12044154611099,12046962137226)⟩,⟨(6617009162159,6626154065707),(6617009162159,6626154065707)⟩,⟨(44686687068415,44702241350307),(44715930794178,44731502057642)⟩⟩
private theorem minor310Cell23Weight15Corner0Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (26669329/200000000 : ℝ)≤minorWeight p (225967/300000 : ℝ) (47/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight15Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (225967/300000:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((26669329/200000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight15Corner0.range
    (RatInterval.point (225967/300000:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight15Corner1 : MinorBoxPowers := ⟨⟨(4042484406315,4047069459855),(4042484406315,4047069459855)⟩,⟨(12044154611099,12046962137226),(12044154611099,12046962137226)⟩,⟨(12044154611099,12046962137226),(12044154611099,12046962137226)⟩,⟨(7639529951642,7646412434377),(7639529951642,7646412434377)⟩,⟨(57232510449222,57255724942934),(57267517999457,57290754836479)⟩⟩
private theorem minor310Cell23Weight15Corner1Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (26669329/200000000 : ℝ)≤minorWeight p (225967/300000 : ℝ) (53/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight15Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (225967/300000:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((26669329/200000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight15Corner1.range
    (RatInterval.point (225967/300000:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight15Corner2 : MinorBoxPowers := ⟨⟨(7206036093862,7208991860773),(7206036093862,7208991860773)⟩,⟨(8205718610342,8207749790302),(8205718610342,8207749790302)⟩,⟨(12044154611099,12046962137226),(12044154611099,12046962137226)⟩,⟨(8215015536482,8220419481221),(8215015536482,8220419481221)⟩,⟨(54935669667125,54957429249293),(54961977789096,54983753911174)⟩⟩
private theorem minor310Cell23Weight15Corner2Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (26669329/200000000 : ℝ)≤minorWeight p (270767/300000 : ℝ) (47/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight15Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (270767/300000:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((26669329/200000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight15Corner2.range
    (RatInterval.point (270767/300000:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight15Corner3 : MinorBoxPowers := ⟨⟨(7206036093862,7208991860773),(7206036093862,7208991860773)⟩,⟨(12044154611099,12046962137226),(12044154611099,12046962137226)⟩,⟨(12044154611099,12046962137226),(12044154611099,12046962137226)⟩,⟨(9484474889812,9486153976153),(9484474889812,9486153976153)⟩,⟨(68503159671298,68533809461956),(68534807948282,68565479261011)⟩⟩
private theorem minor310Cell23Weight15Corner3Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (26669329/200000000 : ℝ)≤minorWeight p (270767/300000 : ℝ) (53/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight15Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (270767/300000:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((26669329/200000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight15Corner3.range
    (RatInterval.point (270767/300000:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell23Weight15 (p x y z : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(225967/300000:ℚ), (270767/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (26669329/200000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(399/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell23Weight15Corner0Sound p hp) (minor310Cell23Weight15Corner1Sound p hp) (minor310Cell23Weight15Corner2Sound p hp) (minor310Cell23Weight15Corner3Sound p hp)


private def minor310Cell23Weight16Corner0 : MinorBoxPowers := ⟨⟨(8205718610342,8207749790302),(8205718610342,8207749790302)⟩,⟨(8205718610342,8207749790302),(8205718610342,8207749790302)⟩,⟨(7206036093862,7208991860773),(7206036093862,7208991860773)⟩,⟨(8624259699574,8628529792750),(8624259699574,8628529792750)⟩,⟨(42612704585147,42627066053294),(42634065180610,42648438816174)⟩⟩
private theorem minor310Cell23Weight16Corner0Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (1675805713/10000000000 : ℝ)≤minorWeight p (47/50 : ℝ) (47/50 : ℝ) (270767/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight16Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (47/50:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (270767/300000:ℚ))
  have h0 : (((1675805713/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight16Corner0.range
    (RatInterval.point (47/50:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (270767/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight16Corner1 : MinorBoxPowers := ⟨⟨(8205718610342,8207749790302),(8205718610342,8207749790302)⟩,⟨(12044154611099,12046962137226),(12044154611099,12046962137226)⟩,⟨(7206036093862,7208991860773),(7206036093862,7208991860773)⟩,⟨(9956959204835,9957102844792),(9956959204835,9957102844792)⟩,⟨(54935669667125,54957429249293),(54961977789096,54983753911174)⟩⟩
private theorem minor310Cell23Weight16Corner1Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (1675805713/10000000000 : ℝ)≤minorWeight p (47/50 : ℝ) (53/50 : ℝ) (270767/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight16Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (47/50:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (270767/300000:ℚ))
  have h0 : (((1675805713/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight16Corner1.range
    (RatInterval.point (47/50:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (270767/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight16Corner2 : MinorBoxPowers := ⟨⟨(12044154611099,12046962137226),(12044154611099,12046962137226)⟩,⟨(8205718610342,8207749790302),(8205718610342,8207749790302)⟩,⟨(7206036093862,7208991860773),(7206036093862,7208991860773)⟩,⟨(9956959204835,9957102844792),(9956959204835,9957102844792)⟩,⟨(54935669667125,54957429249293),(54961977789096,54983753911174)⟩⟩
private theorem minor310Cell23Weight16Corner2Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (1675805713/10000000000 : ℝ)≤minorWeight p (53/50 : ℝ) (47/50 : ℝ) (270767/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight16Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (53/50:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (270767/300000:ℚ))
  have h0 : (((1675805713/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight16Corner2.range
    (RatInterval.point (53/50:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (270767/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight16Corner3 : MinorBoxPowers := ⟨⟨(12044154611099,12046962137226),(12044154611099,12046962137226)⟩,⟨(12044154611099,12046962137226),(12044154611099,12046962137226)⟩,⟨(7206036093862,7208991860773),(7206036093862,7208991860773)⟩,⟨(11490242189931,11495599629457),(11490242189931,11495599629457)⟩,⟨(68503159671298,68533809461956),(68534807948282,68565479261011)⟩⟩
private theorem minor310Cell23Weight16Corner3Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (1675805713/10000000000 : ℝ)≤minorWeight p (53/50 : ℝ) (53/50 : ℝ) (270767/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight16Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (53/50:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (270767/300000:ℚ))
  have h0 : (((1675805713/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight16Corner3.range
    (RatInterval.point (53/50:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (270767/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell23Weight16 (p x y z : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(225967/300000:ℚ), (270767/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1675805713/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(399/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(225967/300000:ℚ), (270767/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell23Weight16Corner0Sound p hp) (minor310Cell23Weight16Corner1Sound p hp) (minor310Cell23Weight16Corner2Sound p hp) (minor310Cell23Weight16Corner3Sound p hp)


private theorem minor310Cell23Weight17First (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(11233/300000:ℚ), (92033/300000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(47/25 : ℝ)^p) (92033/300000 : ℝ) := by
  let v0 : ℝ := (47/25 : ℝ)
  have h0 : (⟨(47/25:ℚ), (47/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47/25:ℚ)
  let v2 : ℝ := (92033/300000 : ℝ)
  have h2 : (⟨(92033/300000:ℚ), (92033/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (92033/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(149/125:ℚ), (299/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(524/125:ℚ), (1049/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(55148653/2000000000000:ℚ), (230110724061/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (11233/300000:ℚ) (275743265,279390362)) (right:=powerIntervalFromScaled (92033/300000:ℚ) (229025662586,230110724061)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(75008737344171/10000000000000:ℚ), (75198380271473/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (75008737344171,75198380271473)) (right:=powerIntervalFromScaled (47/25:ℚ) (75008737344171,75198380271473)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(18752253271859/2500000000000:ℚ), (37714245497767/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(89410743600223/10000000000000:ℚ), (90212475230659/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(114512831293/5000000000000:ℚ), (230110724061/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (92033/300000:ℚ) (229025662586,230110724061)) (right:=powerIntervalFromScaled (92033/300000:ℚ) (229025662586,230110724061)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(24001889439/250000000000:ℚ), (12069307477/125000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(88445199002063/10000000000000:ℚ), (89252399653099/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (88445199002063/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell23Weight17Second (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((92033/300000 : ℝ)^p+(47/25 : ℝ)^p) (92033/300000 : ℝ) := by
  let v0 : ℝ := (92033/300000 : ℝ)
  have h0 : (⟨(92033/300000:ℚ), (92033/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (92033/300000:ℚ)
  let v2 : ℝ := (47/25 : ℝ)
  have h2 : (⟨(47/25:ℚ), (47/25:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47/25:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(149/125:ℚ), (299/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(524/125:ℚ), (1049/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(114512831293/5000000000000:ℚ), (230110724061/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (92033/300000:ℚ) (229025662586,230110724061)) (right:=powerIntervalFromScaled (92033/300000:ℚ) (229025662586,230110724061)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(75008737344171/10000000000000:ℚ), (75198380271473/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (75008737344171,75198380271473)) (right:=powerIntervalFromScaled (47/25:ℚ) (75008737344171,75198380271473)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(75237763006757/10000000000000:ℚ), (37714245497767/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(44841706752027/5000000000000:ℚ), (90212475230659/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(24001889439/250000000000:ℚ), (12069307477/125000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(44358934452947/5000000000000:ℚ), (89252399653099/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (44358934452947/5000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell23Weight17Data : MinorBoxPowers := ⟨⟨(229025662586,230110724061),(229025662586,230110724061)⟩,⟨(229025662586,230110724061),(229025662586,230110724061)⟩,⟨(75008737344171,75198380271473),(75008737344171,75198380271473)⟩,⟨(592214449493,597839245267),(592214449493,597839245267)⟩,⟨(302360855184624,302600560368933),(303658239856844,303899276055691)⟩⟩

private theorem minor310Cell23Weight17 (p x y z : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(11233/300000:ℚ), (92033/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(11233/300000:ℚ), (92033/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(47/25 : ℝ)^p) : minorWeight p x y z≤(2471547/1250000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(399/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(11233/300000:ℚ), (92033/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(11233/300000:ℚ), (92033/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(47/25 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell23Weight17First p hp y hy)
  have boundY : minorWeight p (92033/300000 : ℝ) y (47/25 : ℝ)≤minorWeight p (92033/300000 : ℝ) (92033/300000 : ℝ) (47/25 : ℝ) := by
    rw [minorWeight_swap p (92033/300000 : ℝ) y,minorWeight_swap p (92033/300000 : ℝ) (92033/300000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(92033/300000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell23Weight17Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell23Weight17Data) (by decide +kernel) hp
    (RatInterval.point_contains (92033/300000:ℚ)) (RatInterval.point_contains (92033/300000:ℚ)) (RatInterval.point_contains (47/25:ℚ))
  have exactUpper : ((minor310Cell23Weight17Data.range (RatInterval.point (92033/300000:ℚ)) (RatInterval.point (92033/300000:ℚ)) (RatInterval.point (47/25:ℚ))).hi:ℝ)≤
      (((2471547/1250000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell23Weight18First (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(11233/300000 : ℝ)^p) (92033/300000 : ℝ) := by
  let v0 : ℝ := (11233/300000 : ℝ)
  have h0 : (⟨(11233/300000:ℚ), (11233/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (11233/300000:ℚ)
  let v2 : ℝ := (92033/300000 : ℝ)
  have h2 : (⟨(92033/300000:ℚ), (92033/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (92033/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(149/125:ℚ), (299/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(524/125:ℚ), (1049/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(75008737344171/10000000000000:ℚ), (27600021488951/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (75008737344171,75198380271473)) (right:=powerIntervalFromScaled (53/25:ℚ) (110068758531633,110400085955804)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(55148653/2000000000000:ℚ), (139695181/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (11233/300000:ℚ) (275743265,279390362)) (right:=powerIntervalFromScaled (11233/300000:ℚ) (275743265,279390362)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(18752253271859/2500000000000:ℚ), (55200182673083/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(89410743600223/10000000000000:ℚ), (26407767390803/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(114512831293/5000000000000:ℚ), (230110724061/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (92033/300000:ℚ) (229025662586,230110724061)) (right:=powerIntervalFromScaled (92033/300000:ℚ) (229025662586,230110724061)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(24001889439/250000000000:ℚ), (12069307477/125000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(88445199002063/10000000000000:ℚ), (26215752275291/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (88445199002063/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell23Weight18Second (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((92033/300000 : ℝ)^p+(11233/300000 : ℝ)^p) (47/25 : ℝ)≤0 := by
  let v0 : ℝ := (92033/300000 : ℝ)
  have h0 : (⟨(92033/300000:ℚ), (92033/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (92033/300000:ℚ)
  let v2 : ℝ := (11233/300000 : ℝ)
  have h2 : (⟨(11233/300000:ℚ), (11233/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (11233/300000:ℚ)
  let v4 : ℝ := (47/25 : ℝ)
  have h4 : (⟨(47/25:ℚ), (47/25:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47/25:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(149/125:ℚ), (299/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(524/125:ℚ), (1049/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(114512831293/5000000000000:ℚ), (230110724061/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (92033/300000:ℚ) (229025662586,230110724061)) (right:=powerIntervalFromScaled (92033/300000:ℚ) (229025662586,230110724061)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(55148653/2000000000000:ℚ), (139695181/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (11233/300000:ℚ) (275743265,279390362)) (right:=powerIntervalFromScaled (11233/300000:ℚ) (275743265,279390362)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(229301405851/10000000000000:ℚ), (230390114423/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(136663637887/5000000000000:ℚ), (5510931537/200000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(75008737344171/10000000000000:ℚ), (75198380271473/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (75008737344171,75198380271473)) (right:=powerIntervalFromScaled (47/25:ℚ) (75008737344171,75198380271473)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(78609156736691/2500000000000:ℚ), (315532403619101/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-315259076343327/10000000000000:ℚ), (-157080540184957/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-157080540184957/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell23Weight18Data : MinorBoxPowers := ⟨⟨(229025662586,230110724061),(229025662586,230110724061)⟩,⟨(75008737344171,75198380271473),(75008737344171,75198380271473)⟩,⟨(275743265,279390362),(275743265,279390362)⟩,⟨(5177645206831,5189056110047),(5177645206831,5189056110047)⟩,⟨(300816595136363,301054717720502),(302103975810033,302343417609785)⟩⟩

private theorem minor310Cell23Weight18 (p x y z : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(11233/300000:ℚ), (92033/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(11233/300000:ℚ), (92033/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(11233/300000 : ℝ)^p) : minorWeight p x y z≤(86249499/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(399/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(11233/300000:ℚ), (92033/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(11233/300000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell23Weight18First p hp y hy)
  have boundY : minorWeight p (92033/300000 : ℝ) y (11233/300000 : ℝ)≤minorWeight p (92033/300000 : ℝ) (47/25 : ℝ) (11233/300000 : ℝ) := by
    rw [minorWeight_swap p (92033/300000 : ℝ) y,minorWeight_swap p (92033/300000 : ℝ) (47/25 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(47/25 : ℝ)) (by norm_num : 0≤(92033/300000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell23Weight18Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell23Weight18Data) (by decide +kernel) hp
    (RatInterval.point_contains (92033/300000:ℚ)) (RatInterval.point_contains (47/25:ℚ)) (RatInterval.point_contains (11233/300000:ℚ))
  have exactUpper : ((minor310Cell23Weight18Data.range (RatInterval.point (92033/300000:ℚ)) (RatInterval.point (47/25:ℚ)) (RatInterval.point (11233/300000:ℚ))).hi:ℝ)≤
      (((86249499/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell23Weight19Corner0 : MinorBoxPowers := ⟨⟨(9296783512053,9297631973740),(9296783512053,9297631973740)⟩,⟨(9296783512053,9297631973740),(9296783512053,9297631973740)⟩,⟨(27111066280918,27144971435441),(27111066280918,27144971435441)⟩,⟨(9468890199146,9470618615674),(9468890199146,9470618615674)⟩,⟨(129767518574427,129844861248064),(129938063742084,130015547756874)⟩⟩
private theorem minor310Cell23Weight19Corner0Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (19130057/312500000 : ℝ)≤minorWeight p (293233/300000 : ℝ) (293233/300000 : ℝ) (410033/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight19Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (293233/300000:ℚ))
    (RatInterval.point_contains (293233/300000:ℚ)) (RatInterval.point_contains (410033/300000:ℚ))
  have h0 : (((19130057/312500000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight19Corner0.range
    (RatInterval.point (293233/300000:ℚ)) (RatInterval.point (293233/300000:ℚ))
    (RatInterval.point (410033/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight19Corner1 : MinorBoxPowers := ⟨⟨(9296783512053,9297631973740),(9296783512053,9297631973740)⟩,⟨(27111066280918,27144971435441),(27111066280918,27144971435441)⟩,⟨(27111066280918,27144971435441),(27111066280918,27144971435441)⟩,⟨(14123445573236,14139817926547),(14123445573236,14139817926547)⟩,⟨(226084143859572,226248088291316),(226496494198052,226660833656658)⟩⟩
private theorem minor310Cell23Weight19Corner1Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (19130057/312500000 : ℝ)≤minorWeight p (293233/300000 : ℝ) (410033/300000 : ℝ) (410033/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight19Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (293233/300000:ℚ))
    (RatInterval.point_contains (410033/300000:ℚ)) (RatInterval.point_contains (410033/300000:ℚ))
  have h0 : (((19130057/312500000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight19Corner1.range
    (RatInterval.point (293233/300000:ℚ)) (RatInterval.point (410033/300000:ℚ))
    (RatInterval.point (410033/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight19Corner2 : MinorBoxPowers := ⟨⟨(27111066280918,27144971435441),(27111066280918,27144971435441)⟩,⟨(9296783512053,9297631973740),(9296783512053,9297631973740)⟩,⟨(27111066280918,27144971435441),(27111066280918,27144971435441)⟩,⟨(14123445573236,14139817926547),(14123445573236,14139817926547)⟩,⟨(226084143859572,226248088291316),(226496494198052,226660833656658)⟩⟩
private theorem minor310Cell23Weight19Corner2Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (19130057/312500000 : ℝ)≤minorWeight p (410033/300000 : ℝ) (293233/300000 : ℝ) (410033/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight19Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (410033/300000:ℚ))
    (RatInterval.point_contains (293233/300000:ℚ)) (RatInterval.point_contains (410033/300000:ℚ))
  have h0 : (((19130057/312500000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight19Corner2.range
    (RatInterval.point (410033/300000:ℚ)) (RatInterval.point (293233/300000:ℚ))
    (RatInterval.point (410033/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight19Corner3 : MinorBoxPowers := ⟨⟨(27111066280918,27144971435441),(27111066280918,27144971435441)⟩,⟨(27111066280918,27144971435441),(27111066280918,27144971435441)⟩,⟨(27111066280918,27144971435441),(27111066280918,27144971435441)⟩,⟨(21062163197037,21114876906469),(21062163197037,21114876906469)⟩,⟨(343055252890039,343337297479944),(343779208262232,344062016662301)⟩⟩
private theorem minor310Cell23Weight19Corner3Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (19130057/312500000 : ℝ)≤minorWeight p (410033/300000 : ℝ) (410033/300000 : ℝ) (410033/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight19Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (410033/300000:ℚ))
    (RatInterval.point_contains (410033/300000:ℚ)) (RatInterval.point_contains (410033/300000:ℚ))
  have h0 : (((19130057/312500000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight19Corner3.range
    (RatInterval.point (410033/300000:ℚ)) (RatInterval.point (410033/300000:ℚ))
    (RatInterval.point (410033/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell23Weight19 (p x y z : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(293233/300000:ℚ), (410033/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(293233/300000:ℚ), (410033/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(293233/300000:ℚ), (410033/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (19130057/312500000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(399/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(293233/300000:ℚ), (410033/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell23Weight19Corner0Sound p hp) (minor310Cell23Weight19Corner1Sound p hp) (minor310Cell23Weight19Corner2Sound p hp) (minor310Cell23Weight19Corner3Sound p hp)


private def minor310Cell23Weight20Corner0 : MinorBoxPowers := ⟨⟨(3763491178922,3768097032332),(3763491178922,3768097032332)⟩,⟨(7794512858489,7796943926481),(7794512858489,7796943926481)⟩,⟨(12596671907672,12600316433383),(12596671907672,12600316433383)⟩,⟨(6319519894116,6329227316115),(6319519894116,6329227316115)⟩,⟨(44260323251526,44275630454777),(44293341312318,44308667615589)⟩⟩
private theorem minor310Cell23Weight20Corner0Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (78577431/625000000 : ℝ)≤minorWeight p (220967/300000 : ℝ) (37/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight20Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (220967/300000:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((78577431/625000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight20Corner0.range
    (RatInterval.point (220967/300000:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight20Corner1 : MinorBoxPowers := ⟨⟨(3763491178922,3768097032332),(3763491178922,3768097032332)⟩,⟨(12596671907672,12600316433383),(12596671907672,12600316433383)⟩,⟨(12596671907672,12600316433383),(12596671907672,12600316433383)⟩,⟨(7563853284052,7570919661929),(7563853284052,7570919661929)⟩,⟨(60095689109862,60120747190645),(60137333510555,60162418643839)⟩⟩
private theorem minor310Cell23Weight20Corner1Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (78577431/625000000 : ℝ)≤minorWeight p (220967/300000 : ℝ) (43/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight20Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (220967/300000:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((78577431/625000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight20Corner1.range
    (RatInterval.point (220967/300000:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight20Corner2 : MinorBoxPowers := ⟨⟨(7640005009403,7642579396436),(7640005009403,7642579396436)⟩,⟨(7794512858489,7796943926481),(7794512858489,7796943926481)⟩,⟨(12596671907672,12600316433383),(12596671907672,12600316433383)⟩,⟨(8236772596516,8242117943367),(8236772596516,8242117943367)⟩,⟨(56891120594266,56914117460010),(56920735221954,56943750947489)⟩⟩
private theorem minor310Cell23Weight20Corner2Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (78577431/625000000 : ℝ)≤minorWeight p (275767/300000 : ℝ) (37/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight20Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (275767/300000:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((78577431/625000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight20Corner2.range
    (RatInterval.point (275767/300000:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight20Corner3 : MinorBoxPowers := ⟨⟨(7640005009403,7642579396436),(7640005009403,7642579396436)⟩,⟨(12596671907672,12600316433383),(12596671907672,12600316433383)⟩,⟨(12596671907672,12600316433383),(12596671907672,12600316433383)⟩,⟨(9858619087844,9859088586453),(9858619087844,9859088586453)⟩,⟨(74280956123249,74315589882388),(74318598549223,74353258615932)⟩⟩
private theorem minor310Cell23Weight20Corner3Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (78577431/625000000 : ℝ)≤minorWeight p (275767/300000 : ℝ) (43/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight20Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (275767/300000:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((78577431/625000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight20Corner3.range
    (RatInterval.point (275767/300000:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell23Weight20 (p x y z : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(220967/300000:ℚ), (275767/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (78577431/625000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(399/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell23Weight20Corner0Sound p hp) (minor310Cell23Weight20Corner1Sound p hp) (minor310Cell23Weight20Corner2Sound p hp) (minor310Cell23Weight20Corner3Sound p hp)


private def minor310Cell23Weight21Corner0 : MinorBoxPowers := ⟨⟨(7794512858489,7796943926481),(7794512858489,7796943926481)⟩,⟨(7794512858489,7796943926481),(7794512858489,7796943926481)⟩,⟨(7640005009403,7642579396436),(7640005009403,7642579396436)⟩,⟨(8298718338230,8303895799628),(8298718338230,8303895799628)⟩,⟨(41437236423924,41450932196781),(41459614334000,41473322708263)⟩⟩
private theorem minor310Cell23Weight21Corner0Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (399500917/2500000000 : ℝ)≤minorWeight p (37/40 : ℝ) (37/40 : ℝ) (275767/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight21Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (37/40:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (275767/300000:ℚ))
  have h0 : (((399500917/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight21Corner0.range
    (RatInterval.point (37/40:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (275767/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight21Corner1 : MinorBoxPowers := ⟨⟨(7794512858489,7796943926481),(7794512858489,7796943926481)⟩,⟨(12596671907672,12600316433383),(12596671907672,12600316433383)⟩,⟨(7640005009403,7642579396436),(7640005009403,7642579396436)⟩,⟨(9932762141391,9932986261995),(9932762141391,9932986261995)⟩,⟨(56891120594266,56914117460010),(56920735221954,56943750947489)⟩⟩
private theorem minor310Cell23Weight21Corner1Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (399500917/2500000000 : ℝ)≤minorWeight p (37/40 : ℝ) (43/40 : ℝ) (275767/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight21Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (37/40:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (275767/300000:ℚ))
  have h0 : (((399500917/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight21Corner1.range
    (RatInterval.point (37/40:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (275767/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight21Corner2 : MinorBoxPowers := ⟨⟨(12596671907672,12600316433383),(12596671907672,12600316433383)⟩,⟨(7794512858489,7796943926481),(7794512858489,7796943926481)⟩,⟨(7640005009403,7642579396436),(7640005009403,7642579396436)⟩,⟨(9932762141391,9932986261995),(9932762141391,9932986261995)⟩,⟨(56891120594266,56914117460010),(56920735221954,56943750947489)⟩⟩
private theorem minor310Cell23Weight21Corner2Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (399500917/2500000000 : ℝ)≤minorWeight p (43/40 : ℝ) (37/40 : ℝ) (275767/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight21Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (43/40:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (275767/300000:ℚ))
  have h0 : (((399500917/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight21Corner2.range
    (RatInterval.point (43/40:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (275767/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight21Corner3 : MinorBoxPowers := ⟨⟨(12596671907672,12600316433383),(12596671907672,12600316433383)⟩,⟨(12596671907672,12600316433383),(12596671907672,12600316433383)⟩,⟨(7640005009403,7642579396436),(7640005009403,7642579396436)⟩,⟨(11881678005326,11888554320848),(11881678005326,11888554320848)⟩,⟨(74280956123249,74315589882388),(74318598549223,74353258615932)⟩⟩
private theorem minor310Cell23Weight21Corner3Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (399500917/2500000000 : ℝ)≤minorWeight p (43/40 : ℝ) (43/40 : ℝ) (275767/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight21Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (43/40:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (275767/300000:ℚ))
  have h0 : (((399500917/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight21Corner3.range
    (RatInterval.point (43/40:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (275767/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell23Weight21 (p x y z : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(220967/300000:ℚ), (275767/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (399500917/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(399/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(220967/300000:ℚ), (275767/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell23Weight21Corner0Sound p hp) (minor310Cell23Weight21Corner1Sound p hp) (minor310Cell23Weight21Corner2Sound p hp) (minor310Cell23Weight21Corner3Sound p hp)


private theorem minor310Cell23Weight22First (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(1733/300000:ℚ), (101533/300000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(37/20 : ℝ)^p) (101533/300000 : ℝ) := by
  let v0 : ℝ := (37/20 : ℝ)
  have h0 : (⟨(37/20:ℚ), (37/20:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37/20:ℚ)
  let v2 : ℝ := (101533/300000 : ℝ)
  have h2 : (⟨(101533/300000:ℚ), (101533/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (101533/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(149/125:ℚ), (299/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(524/125:ℚ), (1049/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(175493/2500000000000:ℚ), (157430618147/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1733/300000:ℚ) (701972,716597)) (right:=powerIntervalFromScaled (101533/300000:ℚ) (313499707681,314861236294)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(71254477050421/10000000000000:ℚ), (71430031883471/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (71254477050421,71430031883471)) (right:=powerIntervalFromScaled (37/20:ℚ) (71254477050421,71430031883471)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(71254477752393/10000000000000:ℚ), (14348978623953/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(21233834370213/2500000000000:ℚ), (85806892171239/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(313499707681/10000000000000:ℚ), (157430618147/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (101533/300000:ℚ) (313499707681,314861236294)) (right:=powerIntervalFromScaled (101533/300000:ℚ) (313499707681,314861236294)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(657095387299/5000000000000:ℚ), (132115774749/1000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(41807089866681/5000000000000:ℚ), (84492701396641/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (41807089866681/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell23Weight22Second (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((101533/300000 : ℝ)^p+(37/20 : ℝ)^p) (101533/300000 : ℝ) := by
  let v0 : ℝ := (101533/300000 : ℝ)
  have h0 : (⟨(101533/300000:ℚ), (101533/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (101533/300000:ℚ)
  let v2 : ℝ := (37/20 : ℝ)
  have h2 : (⟨(37/20:ℚ), (37/20:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37/20:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(149/125:ℚ), (299/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(524/125:ℚ), (1049/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(313499707681/10000000000000:ℚ), (157430618147/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (101533/300000:ℚ) (313499707681,314861236294)) (right:=powerIntervalFromScaled (101533/300000:ℚ) (313499707681,314861236294)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(71254477050421/10000000000000:ℚ), (71430031883471/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (71254477050421,71430031883471)) (right:=powerIntervalFromScaled (37/20:ℚ) (71254477050421,71430031883471)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(35783988379051/5000000000000:ℚ), (14348978623953/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(85309028295657/10000000000000:ℚ), (85806892171239/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(657095387299/5000000000000:ℚ), (132115774749/1000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(83987870548167/10000000000000:ℚ), (84492701396641/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (83987870548167/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell23Weight22Data : MinorBoxPowers := ⟨⟨(313499707681,314861236294),(313499707681,314861236294)⟩,⟨(313499707681,314861236294),(313499707681,314861236294)⟩,⟨(71254477050421,71430031883471),(71254477050421,71430031883471)⟩,⟨(749083835193,755604503370),(749083835193,755604503370)⟩,⟨(278528897271983,278744389155886),(279695069007050,279911734998487)⟩⟩

private theorem minor310Cell23Weight22 (p x y z : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(1733/300000:ℚ), (101533/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(1733/300000:ℚ), (101533/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(37/20 : ℝ)^p) : minorWeight p x y z≤(27128407/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(399/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(1733/300000:ℚ), (101533/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(1733/300000:ℚ), (101533/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(37/20 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell23Weight22First p hp y hy)
  have boundY : minorWeight p (101533/300000 : ℝ) y (37/20 : ℝ)≤minorWeight p (101533/300000 : ℝ) (101533/300000 : ℝ) (37/20 : ℝ) := by
    rw [minorWeight_swap p (101533/300000 : ℝ) y,minorWeight_swap p (101533/300000 : ℝ) (101533/300000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(101533/300000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell23Weight22Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell23Weight22Data) (by decide +kernel) hp
    (RatInterval.point_contains (101533/300000:ℚ)) (RatInterval.point_contains (101533/300000:ℚ)) (RatInterval.point_contains (37/20:ℚ))
  have exactUpper : ((minor310Cell23Weight22Data.range (RatInterval.point (101533/300000:ℚ)) (RatInterval.point (101533/300000:ℚ)) (RatInterval.point (37/20:ℚ))).hi:ℝ)≤
      (((27128407/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell23Weight23First (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(1733/300000 : ℝ)^p) (101533/300000 : ℝ) := by
  let v0 : ℝ := (1733/300000 : ℝ)
  have h0 : (⟨(1733/300000:ℚ), (1733/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1733/300000:ℚ)
  let v2 : ℝ := (101533/300000 : ℝ)
  have h2 : (⟨(101533/300000:ℚ), (101533/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (101533/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(149/125:ℚ), (299/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(524/125:ℚ), (1049/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(71254477050421/10000000000000:ℚ), (57735551978589/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (71254477050421,71430031883471)) (right:=powerIntervalFromScaled (43/20:ℚ) (115118087012107,115471103957178)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(175493/2500000000000:ℚ), (716597/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1733/300000:ℚ) (701972,716597)) (right:=powerIntervalFromScaled (1733/300000:ℚ) (701972,716597)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(71254477752393/10000000000000:ℚ), (4618844186951/400000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(21233834370213/2500000000000:ℚ), (27620688237967/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(313499707681/10000000000000:ℚ), (157430618147/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (101533/300000:ℚ) (313499707681,314861236294)) (right:=powerIntervalFromScaled (101533/300000:ℚ) (313499707681,314861236294)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(657095387299/5000000000000:ℚ), (132115774749/1000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(41807089866681/5000000000000:ℚ), (136789250415237/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (41807089866681/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell23Weight23Second (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((101533/300000 : ℝ)^p+(1733/300000 : ℝ)^p) (37/20 : ℝ)≤0 := by
  let v0 : ℝ := (101533/300000 : ℝ)
  have h0 : (⟨(101533/300000:ℚ), (101533/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (101533/300000:ℚ)
  let v2 : ℝ := (1733/300000 : ℝ)
  have h2 : (⟨(1733/300000:ℚ), (1733/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1733/300000:ℚ)
  let v4 : ℝ := (37/20 : ℝ)
  have h4 : (⟨(37/20:ℚ), (37/20:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37/20:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(149/125:ℚ), (299/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(524/125:ℚ), (1049/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(313499707681/10000000000000:ℚ), (157430618147/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (101533/300000:ℚ) (313499707681,314861236294)) (right:=powerIntervalFromScaled (101533/300000:ℚ) (313499707681,314861236294)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(175493/2500000000000:ℚ), (716597/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1733/300000:ℚ) (701972,716597)) (right:=powerIntervalFromScaled (1733/300000:ℚ) (701972,716597)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(313500409653/10000000000000:ℚ), (314861952891/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(186846244153/5000000000000:ℚ), (188287447829/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(71254477050421/10000000000000:ℚ), (71430031883471/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (71254477050421,71430031883471)) (right:=powerIntervalFromScaled (37/20:ℚ) (71254477050421,71430031883471)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(74674691948841/2500000000000:ℚ), (59944082756609/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-299346721294739/10000000000000:ℚ), (-149161096449853/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-149161096449853/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell23Weight23Data : MinorBoxPowers := ⟨⟨(313499707681,314861236294),(313499707681,314861236294)⟩,⟨(71254477050421,71430031883471),(71254477050421,71430031883471)⟩,⟨(701972,716597),(701972,716597)⟩,⟨(5712189411327,5722897520155),(5712189411327,5722897520155)⟩,⟨(276483015813304,276696450641466),(277636809845891,277851404338457)⟩⟩

private theorem minor310Cell23Weight23 (p x y z : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(1733/300000:ℚ), (101533/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(1733/300000:ℚ), (101533/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(1733/300000 : ℝ)^p) : minorWeight p x y z≤(206989117/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(399/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(1733/300000:ℚ), (101533/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(1733/300000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell23Weight23First p hp y hy)
  have boundY : minorWeight p (101533/300000 : ℝ) y (1733/300000 : ℝ)≤minorWeight p (101533/300000 : ℝ) (37/20 : ℝ) (1733/300000 : ℝ) := by
    rw [minorWeight_swap p (101533/300000 : ℝ) y,minorWeight_swap p (101533/300000 : ℝ) (37/20 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(37/20 : ℝ)) (by norm_num : 0≤(101533/300000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell23Weight23Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell23Weight23Data) (by decide +kernel) hp
    (RatInterval.point_contains (101533/300000:ℚ)) (RatInterval.point_contains (37/20:ℚ)) (RatInterval.point_contains (1733/300000:ℚ))
  have exactUpper : ((minor310Cell23Weight23Data.range (RatInterval.point (101533/300000:ℚ)) (RatInterval.point (37/20:ℚ)) (RatInterval.point (1733/300000:ℚ))).hi:ℝ)≤
      (((206989117/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private def minor310Cell23Weight24Corner0 : MinorBoxPowers := ⟨⟨(7951154241562,7953436102260),(7951154241562,7953436102260)⟩,⟨(7951154241562,7953436102260),(7951154241562,7953436102260)⟩,⟨(30177875220121,30219673797205),(30177875220121,30219673797205)⟩,⟨(8423225089184,8428060458667),(8423225089184,8428060458667)⟩,⟨(131571112187908,131649952236262),(131794471190276,131873497077045)⟩⟩
private theorem minor310Cell23Weight24Corner0Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (270528121/5000000000 : ℝ)≤minorWeight p (279233/300000 : ℝ) (279233/300000 : ℝ) (424033/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight24Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (279233/300000:ℚ))
    (RatInterval.point_contains (279233/300000:ℚ)) (RatInterval.point_contains (424033/300000:ℚ))
  have h0 : (((270528121/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight24Corner0.range
    (RatInterval.point (279233/300000:ℚ)) (RatInterval.point (279233/300000:ℚ))
    (RatInterval.point (424033/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight24Corner1 : MinorBoxPowers := ⟨⟨(7951154241562,7953436102260),(7951154241562,7953436102260)⟩,⟨(30177875220121,30219673797205),(30177875220121,30219673797205)⟩,⟨(30177875220121,30219673797205),(30177875220121,30219673797205)⟩,⟨(13867420221931,13882643510866),(13867420221931,13882643510866)⟩,⟨(255567404809523,255760016664948),(256109602288945,256302749046820)⟩⟩
private theorem minor310Cell23Weight24Corner1Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (270528121/5000000000 : ℝ)≤minorWeight p (279233/300000 : ℝ) (424033/300000 : ℝ) (424033/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight24Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (279233/300000:ℚ))
    (RatInterval.point_contains (424033/300000:ℚ)) (RatInterval.point_contains (424033/300000:ℚ))
  have h0 : (((270528121/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight24Corner1.range
    (RatInterval.point (279233/300000:ℚ)) (RatInterval.point (424033/300000:ℚ))
    (RatInterval.point (424033/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight24Corner2 : MinorBoxPowers := ⟨⟨(30177875220121,30219673797205),(30177875220121,30219673797205)⟩,⟨(7951154241562,7953436102260),(7951154241562,7953436102260)⟩,⟨(30177875220121,30219673797205),(30177875220121,30219673797205)⟩,⟨(13867420221931,13882643510866),(13867420221931,13882643510866)⟩,⟨(255567404809523,255760016664948),(256109602288945,256302749046820)⟩⟩
private theorem minor310Cell23Weight24Corner2Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (270528121/5000000000 : ℝ)≤minorWeight p (424033/300000 : ℝ) (279233/300000 : ℝ) (424033/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight24Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (424033/300000:ℚ))
    (RatInterval.point_contains (279233/300000:ℚ)) (RatInterval.point_contains (424033/300000:ℚ))
  have h0 : (((270528121/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight24Corner2.range
    (RatInterval.point (424033/300000:ℚ)) (RatInterval.point (279233/300000:ℚ))
    (RatInterval.point (424033/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight24Corner3 : MinorBoxPowers := ⟨⟨(30177875220121,30219673797205),(30177875220121,30219673797205)⟩,⟨(30177875220121,30219673797205),(30177875220121,30219673797205)⟩,⟨(30177875220121,30219673797205),(30177875220121,30219673797205)⟩,⟨(22817271489068,22880522461307),(22817271489068,22880522461307)⟩,⟨(411024157037378,411379368223233),(411984859306390,412341124519642)⟩⟩
private theorem minor310Cell23Weight24Corner3Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (270528121/5000000000 : ℝ)≤minorWeight p (424033/300000 : ℝ) (424033/300000 : ℝ) (424033/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight24Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (424033/300000:ℚ))
    (RatInterval.point_contains (424033/300000:ℚ)) (RatInterval.point_contains (424033/300000:ℚ))
  have h0 : (((270528121/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight24Corner3.range
    (RatInterval.point (424033/300000:ℚ)) (RatInterval.point (424033/300000:ℚ))
    (RatInterval.point (424033/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell23Weight24 (p x y z : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(279233/300000:ℚ), (424033/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(279233/300000:ℚ), (424033/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(279233/300000:ℚ), (424033/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (270528121/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(399/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(279233/300000:ℚ), (424033/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell23Weight24Corner0Sound p hp) (minor310Cell23Weight24Corner1Sound p hp) (minor310Cell23Weight24Corner2Sound p hp) (minor310Cell23Weight24Corner3Sound p hp)


private def minor310Cell23Weight25Corner0 : MinorBoxPowers := ⟨⟨(3498022398724,3502624018954),(3498022398724,3502624018954)⟩,⟨(7397692752596,7400484004776),(7397692752596,7400484004776)⟩,⟨(13166349566545,13170888931581),(13166349566545,13170888931581)⟩,⟨(6029812526156,6040022820754),(6029812526156,6040022820754)⟩,⟨(43974467566977,43989609650709),(44011255525807,44026418835285)⟩⟩
private theorem minor310Cell23Weight25Corner0Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (1182788279/10000000000 : ℝ)≤minorWeight p (71989/100000 : ℝ) (91/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight25Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (71989/100000:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((1182788279/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight25Corner0.range
    (RatInterval.point (71989/100000:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight25Corner1 : MinorBoxPowers := ⟨⟨(3498022398724,3502624018954),(3498022398724,3502624018954)⟩,⟨(13166349566545,13170888931581),(13166349566545,13170888931581)⟩,⟨(13166349566545,13170888931581),(13166349566545,13170888931581)⟩,⟨(7482597697196,7489858713942),(7482597697196,7489858713942)⟩,⟨(63186359076030,63213442806988),(63235243143735,63262359200853)⟩⟩
private theorem minor310Cell23Weight25Corner1Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (1182788279/10000000000 : ℝ)≤minorWeight p (71989/100000 : ℝ) (109/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight25Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (71989/100000:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((1182788279/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight25Corner1.range
    (RatInterval.point (71989/100000:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight25Corner2 : MinorBoxPowers := ⟨⟨(8091601434481,8093746230339),(8091601434481,8093746230339)⟩,⟨(7397692752596,7400484004776),(7397692752596,7400484004776)⟩,⟨(13166349566545,13170888931581),(13166349566545,13170888931581)⟩,⟨(8252744013447,8258046222740),(8252744013447,8258046222740)⟩,⟨(59045128240608,59069506102723),(59078063684792,59102462806378)⟩⟩
private theorem minor310Cell23Weight25Corner2Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (1182788279/10000000000 : ℝ)≤minorWeight p (93589/100000 : ℝ) (91/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight25Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (93589/100000:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((1182788279/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight25Corner2.range
    (RatInterval.point (93589/100000:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight25Corner3 : MinorBoxPowers := ⟨⟨(8091601434481,8093746230339),(8091601434481,8093746230339)⟩,⟨(13166349566545,13170888931581),(13166349566545,13170888931581)⟩,⟨(13166349566545,13170888931581),(13166349566545,13170888931581)⟩,⟨(10240292346079,10241108340055),(10240292346079,10241108340055)⟩,⟨(80452477288877,80491481894956),(80496725365010,80535761716965)⟩⟩
private theorem minor310Cell23Weight25Corner3Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (1182788279/10000000000 : ℝ)≤minorWeight p (93589/100000 : ℝ) (109/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight25Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (93589/100000:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((1182788279/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight25Corner3.range
    (RatInterval.point (93589/100000:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell23Weight25 (p x y z : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(71989/100000:ℚ), (93589/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1182788279/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(399/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell23Weight25Corner0Sound p hp) (minor310Cell23Weight25Corner1Sound p hp) (minor310Cell23Weight25Corner2Sound p hp) (minor310Cell23Weight25Corner3Sound p hp)


private def minor310Cell23Weight26Corner0 : MinorBoxPowers := ⟨⟨(7397692752596,7400484004776),(7397692752596,7400484004776)⟩,⟨(7397692752596,7400484004776),(7397692752596,7400484004776)⟩,⟨(8091601434481,8093746230339),(8091601434481,8093746230339)⟩,⟨(7980443191477,7986466591637),(7980443191477,7986466591637)⟩,⟨(40413286210044,40426408409442),(40436303587569,40449438614593)⟩⟩
private theorem minor310Cell23Weight26Corner0Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (762440583/5000000000 : ℝ)≤minorWeight p (91/100 : ℝ) (91/100 : ℝ) (93589/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight26Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (91/100:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (93589/100000:ℚ))
  have h0 : (((762440583/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight26Corner0.range
    (RatInterval.point (91/100:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (93589/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight26Corner1 : MinorBoxPowers := ⟨⟨(7397692752596,7400484004776),(7397692752596,7400484004776)⟩,⟨(13166349566545,13170888931581),(13166349566545,13170888931581)⟩,⟨(8091601434481,8093746230339),(8091601434481,8093746230339)⟩,⟨(9903201067715,9903523243231),(9903201067715,9903523243231)⟩,⟨(59045128240608,59069506102723),(59078063684792,59102462806378)⟩⟩
private theorem minor310Cell23Weight26Corner1Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (762440583/5000000000 : ℝ)≤minorWeight p (91/100 : ℝ) (109/100 : ℝ) (93589/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight26Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (91/100:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (93589/100000:ℚ))
  have h0 : (((762440583/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight26Corner1.range
    (RatInterval.point (91/100:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (93589/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight26Corner2 : MinorBoxPowers := ⟨⟨(13166349566545,13170888931581),(13166349566545,13170888931581)⟩,⟨(7397692752596,7400484004776),(7397692752596,7400484004776)⟩,⟨(8091601434481,8093746230339),(8091601434481,8093746230339)⟩,⟨(9903201067715,9903523243231),(9903201067715,9903523243231)⟩,⟨(59045128240608,59069506102723),(59078063684792,59102462806378)⟩⟩
private theorem minor310Cell23Weight26Corner2Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (762440583/5000000000 : ℝ)≤minorWeight p (109/100 : ℝ) (91/100 : ℝ) (93589/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight26Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (109/100:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (93589/100000:ℚ))
  have h0 : (((762440583/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight26Corner2.range
    (RatInterval.point (109/100:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (93589/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight26Corner3 : MinorBoxPowers := ⟨⟨(13166349566545,13170888931581),(13166349566545,13170888931581)⟩,⟨(13166349566545,13170888931581),(13166349566545,13170888931581)⟩,⟨(8091601434481,8093746230339),(8091601434481,8093746230339)⟩,⟨(12280746623531,12289216154355),(12280746623531,12289216154355)⟩,⟨(80452477288877,80491481894956),(80496725365010,80535761716965)⟩⟩
private theorem minor310Cell23Weight26Corner3Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (762440583/5000000000 : ℝ)≤minorWeight p (109/100 : ℝ) (109/100 : ℝ) (93589/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight26Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (109/100:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (93589/100000:ℚ))
  have h0 : (((762440583/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight26Corner3.range
    (RatInterval.point (109/100:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (93589/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell23Weight26 (p x y z : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(71989/100000:ℚ), (93589/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (762440583/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(399/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(71989/100000:ℚ), (93589/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell23Weight26Corner0Sound p hp) (minor310Cell23Weight26Corner1Sound p hp) (minor310Cell23Weight26Corner2Sound p hp) (minor310Cell23Weight26Corner3Sound p hp)


private theorem minor310Cell23Weight27First (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (37011/100000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(91/50 : ℝ)^p) (37011/100000 : ℝ) := by
  let v0 : ℝ := (91/50 : ℝ)
  have h0 : (⟨(91/50:ℚ), (91/50:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (91/50:ℚ)
  let v2 : ℝ := (37011/100000 : ℝ)
  have h2 : (⟨(37011/100000:ℚ), (37011/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37011/100000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(149/125:ℚ), (299/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(524/125:ℚ), (1049/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (418901558081/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (37011/100000:ℚ) (417239387287,418901558081)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(67631321021733/10000000000000:ℚ), (529636840741/78125000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (67631321021733,67793515614848)) (right:=powerIntervalFromScaled (91/50:ℚ) (67631321021733,67793515614848)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(67631321021733/10000000000000:ℚ), (68212417172929/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(16123306931581/2000000000000:ℚ), (10197756367353/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(417239387287/10000000000000:ℚ), (418901558081/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37011/100000:ℚ) (417239387287,418901558081)) (right:=powerIntervalFromScaled (37011/100000:ℚ) (417239387287,418901558081)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1749067511507/10000000000000:ℚ), (439427734427/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(78858823720197/10000000000000:ℚ), (79832983427317/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (78858823720197/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell23Weight27Second (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((37011/100000 : ℝ)^p+(91/50 : ℝ)^p) (37011/100000 : ℝ) := by
  let v0 : ℝ := (37011/100000 : ℝ)
  have h0 : (⟨(37011/100000:ℚ), (37011/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37011/100000:ℚ)
  let v2 : ℝ := (91/50 : ℝ)
  have h2 : (⟨(91/50:ℚ), (91/50:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (91/50:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(149/125:ℚ), (299/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(524/125:ℚ), (1049/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(417239387287/10000000000000:ℚ), (418901558081/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37011/100000:ℚ) (417239387287,418901558081)) (right:=powerIntervalFromScaled (37011/100000:ℚ) (417239387287,418901558081)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(67631321021733/10000000000000:ℚ), (529636840741/78125000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (67631321021733,67793515614848)) (right:=powerIntervalFromScaled (91/50:ℚ) (67631321021733,67793515614848)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(3402428020451/500000000000:ℚ), (68212417172929/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(81113884007551/10000000000000:ℚ), (10197756367353/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(1749067511507/10000000000000:ℚ), (439427734427/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(79356173069843/10000000000000:ℚ), (79832983427317/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (79356173069843/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell23Weight27Data : MinorBoxPowers := ⟨⟨(417239387287,418901558081),(417239387287,418901558081)⟩,⟨(417239387287,418901558081),(417239387287,418901558081)⟩,⟨(67631321021733,67793515614848),(67631321021733,67793515614848)⟩,⟨(927784943102,935191764282),(927784943102,935191764282)⟩,⟨(256570957607887,256764559724096),(257618047387410,257812683698361)⟩⟩

private theorem minor310Cell23Weight27 (p x y z : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (37011/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (37011/100000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(91/50 : ℝ)^p) : minorWeight p x y z≤(7289927/2000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(399/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (37011/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (37011/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(91/50 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell23Weight27First p hp y hy)
  have boundY : minorWeight p (37011/100000 : ℝ) y (91/50 : ℝ)≤minorWeight p (37011/100000 : ℝ) (37011/100000 : ℝ) (91/50 : ℝ) := by
    rw [minorWeight_swap p (37011/100000 : ℝ) y,minorWeight_swap p (37011/100000 : ℝ) (37011/100000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(37011/100000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell23Weight27Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell23Weight27Data) (by decide +kernel) hp
    (RatInterval.point_contains (37011/100000:ℚ)) (RatInterval.point_contains (37011/100000:ℚ)) (RatInterval.point_contains (91/50:ℚ))
  have exactUpper : ((minor310Cell23Weight27Data.range (RatInterval.point (37011/100000:ℚ)) (RatInterval.point (37011/100000:ℚ)) (RatInterval.point (91/50:ℚ))).hi:ℝ)≤
      (((7289927/2000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell23Weight28First (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (37011/100000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (37011/100000 : ℝ)
  have h2 : (⟨(37011/100000:ℚ), (37011/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37011/100000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(149/125:ℚ), (299/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(524/125:ℚ), (1049/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(67631321021733/10000000000000:ℚ), (60349956013711/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (67631321021733,67793515614848)) (right:=powerIntervalFromScaled (109/50:ℚ) (120324240096317,120699912027422)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(67631321021733/10000000000000:ℚ), (3771872250857/312500000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(16123306931581/2000000000000:ℚ), (180446368481/12500000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(417239387287/10000000000000:ℚ), (418901558081/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37011/100000:ℚ) (417239387287,418901558081)) (right:=powerIntervalFromScaled (37011/100000:ℚ) (417239387287,418901558081)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1749067511507/10000000000000:ℚ), (439427734427/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(78858823720197/10000000000000:ℚ), (142608027273293/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (78858823720197/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell23Weight28Second (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((37011/100000 : ℝ)^p+(0 : ℝ)^p) (91/50 : ℝ)≤0 := by
  let v0 : ℝ := (37011/100000 : ℝ)
  have h0 : (⟨(37011/100000:ℚ), (37011/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37011/100000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (91/50 : ℝ)
  have h4 : (⟨(91/50:ℚ), (91/50:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (91/50:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(149/125:ℚ), (299/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(524/125:ℚ), (1049/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(417239387287/10000000000000:ℚ), (418901558081/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37011/100000:ℚ) (417239387287,418901558081)) (right:=powerIntervalFromScaled (37011/100000:ℚ) (417239387287,418901558081)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(417239387287/10000000000000:ℚ), (418901558083/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(248674674823/5000000000000:ℚ), (125251565867/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(67631321021733/10000000000000:ℚ), (529636840741/78125000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (67631321021733,67793515614848)) (right:=powerIntervalFromScaled (91/50:ℚ) (67631321021733,67793515614848)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(8859703053847/312500000000:ℚ), (284461591519903/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-283964242170257/10000000000000:ℚ), (-70752372864909/2500000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-70752372864909/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell23Weight28Data : MinorBoxPowers := ⟨⟨(417239387287,418901558081),(417239387287,418901558081)⟩,⟨(67631321021733,67793515614848),(67631321021733,67793515614848)⟩,⟨(0,2),(0,2)⟩,⟨(6234032184697,6243892701053),(6234032184697,6243892701053)⟩,⟨(253939169041944,254130176179896),(254971398203727,255163422380400)⟩⟩

private theorem minor310Cell23Weight28 (p x y z : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (37011/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (37011/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(122940717/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(399/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (37011/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell23Weight28First p hp y hy)
  have boundY : minorWeight p (37011/100000 : ℝ) y (0 : ℝ)≤minorWeight p (37011/100000 : ℝ) (91/50 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (37011/100000 : ℝ) y,minorWeight_swap p (37011/100000 : ℝ) (91/50 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(91/50 : ℝ)) (by norm_num : 0≤(37011/100000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell23Weight28Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell23Weight28Data) (by decide +kernel) hp
    (RatInterval.point_contains (37011/100000:ℚ)) (RatInterval.point_contains (91/50:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell23Weight28Data.range (RatInterval.point (37011/100000:ℚ)) (RatInterval.point (91/50:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((122940717/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell23Weight29Corner0 : MinorBoxPowers := ⟨⟨(6745810605226,6749135052359),(6745810605226,6749135052359)⟩,⟨(6745810605226,6749135052359),(6745810605226,6749135052359)⟩,⟨(33474859014552,33525579915042),(33474859014552,33525579915042)⟩,⟨(7448058452615,7455401314500),(7448058452615,7455401314500)⟩,⟨(135867668992927,135950099146911),(136147719048143,136230384313952)⟩⟩
private theorem minor310Cell23Weight29Corner0Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (465237367/10000000000 : ℝ)≤minorWeight p (88411/100000 : ℝ) (88411/100000 : ℝ) (146011/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight29Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (88411/100000:ℚ))
    (RatInterval.point_contains (88411/100000:ℚ)) (RatInterval.point_contains (146011/100000:ℚ))
  have h0 : (((465237367/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight29Corner0.range
    (RatInterval.point (88411/100000:ℚ)) (RatInterval.point (88411/100000:ℚ))
    (RatInterval.point (146011/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight29Corner1 : MinorBoxPowers := ⟨⟨(6745810605226,6749135052359),(6745810605226,6749135052359)⟩,⟨(33474859014552,33525579915042),(33474859014552,33525579915042)⟩,⟨(33474859014552,33525579915042),(33474859014552,33525579915042)⟩,⟨(13557609438712,13571463603237),(13557609438712,13571463603237)⟩,⟨(290487557118096,290715142124203),(291184443312317,291412736619401)⟩⟩
private theorem minor310Cell23Weight29Corner1Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (465237367/10000000000 : ℝ)≤minorWeight p (88411/100000 : ℝ) (146011/100000 : ℝ) (146011/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight29Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (88411/100000:ℚ))
    (RatInterval.point_contains (146011/100000:ℚ)) (RatInterval.point_contains (146011/100000:ℚ))
  have h0 : (((465237367/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight29Corner1.range
    (RatInterval.point (88411/100000:ℚ)) (RatInterval.point (146011/100000:ℚ))
    (RatInterval.point (146011/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight29Corner2 : MinorBoxPowers := ⟨⟨(33474859014552,33525579915042),(33474859014552,33525579915042)⟩,⟨(6745810605226,6749135052359),(6745810605226,6749135052359)⟩,⟨(33474859014552,33525579915042),(33474859014552,33525579915042)⟩,⟨(13557609438712,13571463603237),(13557609438712,13571463603237)⟩,⟨(290487557118096,290715142124203),(291184443312317,291412736619401)⟩⟩
private theorem minor310Cell23Weight29Corner2Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (465237367/10000000000 : ℝ)≤minorWeight p (146011/100000 : ℝ) (88411/100000 : ℝ) (146011/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight29Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (146011/100000:ℚ))
    (RatInterval.point_contains (88411/100000:ℚ)) (RatInterval.point_contains (146011/100000:ℚ))
  have h0 : (((465237367/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight29Corner2.range
    (RatInterval.point (146011/100000:ℚ)) (RatInterval.point (88411/100000:ℚ))
    (RatInterval.point (146011/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight29Corner3 : MinorBoxPowers := ⟨⟨(33474859014552,33525579915042),(33474859014552,33525579915042)⟩,⟨(33474859014552,33525579915042),(33474859014552,33525579915042)⟩,⟨(33474859014552,33525579915042),(33474859014552,33525579915042)⟩,⟨(24654443931170,24729213056760),(24654443931170,24729213056760)⟩,⟨(489576282118405,490019299934350),(490828144492295,491272586762494)⟩⟩
private theorem minor310Cell23Weight29Corner3Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (465237367/10000000000 : ℝ)≤minorWeight p (146011/100000 : ℝ) (146011/100000 : ℝ) (146011/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight29Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (146011/100000:ℚ))
    (RatInterval.point_contains (146011/100000:ℚ)) (RatInterval.point_contains (146011/100000:ℚ))
  have h0 : (((465237367/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight29Corner3.range
    (RatInterval.point (146011/100000:ℚ)) (RatInterval.point (146011/100000:ℚ))
    (RatInterval.point (146011/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell23Weight29 (p x y z : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(88411/100000:ℚ), (146011/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(88411/100000:ℚ), (146011/100000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(88411/100000:ℚ), (146011/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (465237367/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(399/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(88411/100000:ℚ), (146011/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell23Weight29Corner0Sound p hp) (minor310Cell23Weight29Corner1Sound p hp) (minor310Cell23Weight29Corner2Sound p hp) (minor310Cell23Weight29Corner3Sound p hp)


private def minor310Cell23Weight30Corner0 : MinorBoxPowers := ⟨⟨(3245712878215,3250287110577),(3245712878215,3250287110577)⟩,⟨(7014979736633,7018093157940),(7014979736633,7018093157940)⟩,⟨(13753473387572,13758967365227),(13753473387572,13758967365227)⟩,⟨(5747829858029,5758484985868),(5747829858029,5758484985868)⟩,⟨(43826918410591,43841975434088),(43867503508362,43882583917155)⟩⟩
private theorem minor310Cell23Weight30Corner0Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (222092013/2000000000 : ℝ)≤minorWeight p (210967/300000 : ℝ) (179/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight30Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (210967/300000:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((222092013/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight30Corner0.range
    (RatInterval.point (210967/300000:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight30Corner1 : MinorBoxPowers := ⟨⟨(3245712878215,3250287110577),(3245712878215,3250287110577)⟩,⟨(13753473387572,13758967365227),(13753473387572,13758967365227)⟩,⟨(13753473387572,13758967365227),(13753473387572,13758967365227)⟩,⟨(7395794551439,7403260242309),(7395794551439,7403260242309)⟩,⟨(66515048480163,66544353160787),(66571832416755,66601175326247)⟩⟩
private theorem minor310Cell23Weight30Corner1Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (222092013/2000000000 : ℝ)≤minorWeight p (210967/300000 : ℝ) (221/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight30Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (210967/300000:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((222092013/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight30Corner1.range
    (RatInterval.point (210967/300000:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight30Corner2 : MinorBoxPowers := ⟨⟨(8561208293020,8562872948284),(8561208293020,8562872948284)⟩,⟨(7014979736633,7018093157940),(7014979736633,7018093157940)⟩,⟨(13753473387572,13758967365227),(13753473387572,13758967365227)⟩,⟨(8262924261430,8268198920850),(8262924261430,8268198920850)⟩,⟨(61406542826582,61432455643350),(61442822159274,61468758725024)⟩⟩
private theorem minor310Cell23Weight30Corner2Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (222092013/2000000000 : ℝ)≤minorWeight p (285767/300000 : ℝ) (179/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight30Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (285767/300000:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((222092013/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight30Corner2.range
    (RatInterval.point (285767/300000:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight30Corner3 : MinorBoxPowers := ⟨⟨(8561208293020,8562872948284),(8561208293020,8562872948284)⟩,⟨(13753473387572,13758967365227),(13753473387572,13758967365227)⟩,⟨(13753473387572,13758967365227),(13753473387572,13758967365227)⟩,⟨(10629814698908,10631993594294),(10629814698908,10631993594294)⟩,⟨(87038276933814,87082067176319),(87089783307214,87133611446074)⟩⟩
private theorem minor310Cell23Weight30Corner3Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (222092013/2000000000 : ℝ)≤minorWeight p (285767/300000 : ℝ) (221/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight30Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (285767/300000:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((222092013/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight30Corner3.range
    (RatInterval.point (285767/300000:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell23Weight30 (p x y z : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(210967/300000:ℚ), (285767/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (222092013/2000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(399/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell23Weight30Corner0Sound p hp) (minor310Cell23Weight30Corner1Sound p hp) (minor310Cell23Weight30Corner2Sound p hp) (minor310Cell23Weight30Corner3Sound p hp)


private def minor310Cell23Weight31Corner0 : MinorBoxPowers := ⟨⟨(7014979736633,7018093157940),(7014979736633,7018093157940)⟩,⟨(7014979736633,7018093157940),(7014979736633,7018093157940)⟩,⟨(8561208293020,8562872948284),(8561208293020,8562872948284)⟩,⟨(7669387838800,7676197077095),(7669387838800,7676197077095)⟩,⟨(39536144570355,39548780225403),(39559442071019,39572090590954)⟩⟩
private theorem minor310Cell23Weight31Corner0Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (1456095823/10000000000 : ℝ)≤minorWeight p (179/200 : ℝ) (179/200 : ℝ) (285767/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight31Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (179/200:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (285767/300000:ℚ))
  have h0 : (((1456095823/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight31Corner0.range
    (RatInterval.point (179/200:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (285767/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight31Corner1 : MinorBoxPowers := ⟨⟨(7014979736633,7018093157940),(7014979736633,7018093157940)⟩,⟨(13753473387572,13758967365227),(13753473387572,13758967365227)⟩,⟨(8561208293020,8562872948284),(8561208293020,8562872948284)⟩,⟨(9868283890109,9868721507906),(9868283890109,9868721507906)⟩,⟨(61406542826582,61432455643350),(61442822159274,61468758725024)⟩⟩
private theorem minor310Cell23Weight31Corner1Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (1456095823/10000000000 : ℝ)≤minorWeight p (179/200 : ℝ) (221/200 : ℝ) (285767/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight31Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (179/200:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (285767/300000:ℚ))
  have h0 : (((1456095823/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight31Corner1.range
    (RatInterval.point (179/200:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (285767/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight31Corner2 : MinorBoxPowers := ⟨⟨(13753473387572,13758967365227),(13753473387572,13758967365227)⟩,⟨(7014979736633,7018093157940),(7014979736633,7018093157940)⟩,⟨(8561208293020,8562872948284),(8561208293020,8562872948284)⟩,⟨(9868283890109,9868721507906),(9868283890109,9868721507906)⟩,⟨(61406542826582,61432455643350),(61442822159274,61468758725024)⟩⟩
private theorem minor310Cell23Weight31Corner2Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (1456095823/10000000000 : ℝ)≤minorWeight p (221/200 : ℝ) (179/200 : ℝ) (285767/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight31Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (221/200:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (285767/300000:ℚ))
  have h0 : (((1456095823/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight31Corner2.range
    (RatInterval.point (221/200:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (285767/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight31Corner3 : MinorBoxPowers := ⟨⟨(13753473387572,13758967365227),(13753473387572,13758967365227)⟩,⟨(13753473387572,13758967365227),(13753473387572,13758967365227)⟩,⟨(8561208293020,8562872948284),(8561208293020,8562872948284)⟩,⟨(12687488768519,12697627109575),(12687488768519,12697627109575)⟩,⟨(87038276933814,87082067176319),(87089783307214,87133611446074)⟩⟩
private theorem minor310Cell23Weight31Corner3Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (1456095823/10000000000 : ℝ)≤minorWeight p (221/200 : ℝ) (221/200 : ℝ) (285767/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight31Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (221/200:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (285767/300000:ℚ))
  have h0 : (((1456095823/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight31Corner3.range
    (RatInterval.point (221/200:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (285767/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell23Weight31 (p x y z : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(210967/300000:ℚ), (285767/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1456095823/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(399/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(210967/300000:ℚ), (285767/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell23Weight31Corner0Sound p hp) (minor310Cell23Weight31Corner1Sound p hp) (minor310Cell23Weight31Corner2Sound p hp) (minor310Cell23Weight31Corner3Sound p hp)


private theorem minor310Cell23Weight32First (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (120533/300000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(179/100 : ℝ)^p) (120533/300000 : ℝ) := by
  let v0 : ℝ := (179/100 : ℝ)
  have h0 : (⟨(179/100:ℚ), (179/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (179/100:ℚ)
  let v2 : ℝ := (120533/300000 : ℝ)
  have h2 : (⟨(120533/300000:ℚ), (120533/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (120533/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(149/125:ℚ), (299/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(524/125:ℚ), (1049/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (544401356349/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (120533/300000:ℚ) (542419304359,544401356349)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(64136739032039/10000000000000:ℚ), (16071569684561/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (64136739032039,64286278738244)) (right:=powerIntervalFromScaled (179/100:ℚ) (64136739032039,64286278738244)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(64136739032039/10000000000000:ℚ), (64830680094593/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(7645099292619/1000000000000:ℚ), (38768746696567/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(542419304359/10000000000000:ℚ), (544401356349/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (120533/300000:ℚ) (542419304359,544401356349)) (right:=powerIntervalFromScaled (120533/300000:ℚ) (542419304359,544401356349)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(71056928871/312500000000:ℚ), (2284308091241/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(74166684834949/10000000000000:ℚ), (37631835834631/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (74166684834949/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell23Weight32Second (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((120533/300000 : ℝ)^p+(179/100 : ℝ)^p) (120533/300000 : ℝ) := by
  let v0 : ℝ := (120533/300000 : ℝ)
  have h0 : (⟨(120533/300000:ℚ), (120533/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (120533/300000:ℚ)
  let v2 : ℝ := (179/100 : ℝ)
  have h2 : (⟨(179/100:ℚ), (179/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (179/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(149/125:ℚ), (299/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(524/125:ℚ), (1049/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(542419304359/10000000000000:ℚ), (544401356349/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (120533/300000:ℚ) (542419304359,544401356349)) (right:=powerIntervalFromScaled (120533/300000:ℚ) (542419304359,544401356349)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(64136739032039/10000000000000:ℚ), (16071569684561/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (64136739032039,64286278738244)) (right:=powerIntervalFromScaled (179/100:ℚ) (64136739032039,64286278738244)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(32339579168199/5000000000000:ℚ), (64830680094593/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(38548778368493/5000000000000:ℚ), (38768746696567/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(71056928871/312500000000:ℚ), (2284308091241/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(14962649729149/2000000000000:ℚ), (37631835834631/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (14962649729149/2000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell23Weight32Data : MinorBoxPowers := ⟨⟨(542419304359,544401356349),(542419304359,544401356349)⟩,⟨(542419304359,544401356349),(542419304359,544401356349)⟩,⟨(64136739032039,64286278738244),(64136739032039,64286278738244)⟩,⟨(1129097457584,1137364193843),(1129097457584,1137364193843)⟩,⟨(236400004501808,236573883168512),(237339226471996,237514014887798)⟩⟩

private theorem minor310Cell23Weight32 (p x y z : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (120533/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (120533/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(179/100 : ℝ)^p) : minorWeight p x y z≤(12027963/2500000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(399/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (120533/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (120533/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(179/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell23Weight32First p hp y hy)
  have boundY : minorWeight p (120533/300000 : ℝ) y (179/100 : ℝ)≤minorWeight p (120533/300000 : ℝ) (120533/300000 : ℝ) (179/100 : ℝ) := by
    rw [minorWeight_swap p (120533/300000 : ℝ) y,minorWeight_swap p (120533/300000 : ℝ) (120533/300000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(120533/300000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell23Weight32Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell23Weight32Data) (by decide +kernel) hp
    (RatInterval.point_contains (120533/300000:ℚ)) (RatInterval.point_contains (120533/300000:ℚ)) (RatInterval.point_contains (179/100:ℚ))
  have exactUpper : ((minor310Cell23Weight32Data.range (RatInterval.point (120533/300000:ℚ)) (RatInterval.point (120533/300000:ℚ)) (RatInterval.point (179/100:ℚ))).hi:ℝ)≤
      (((12027963/2500000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell23Weight33First (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (120533/300000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (120533/300000 : ℝ)
  have h2 : (⟨(120533/300000:ℚ), (120533/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (120533/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(149/125:ℚ), (299/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(524/125:ℚ), (1049/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(64136739032039/10000000000000:ℚ), (126089146996687/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (64136739032039,64286278738244)) (right:=powerIntervalFromScaled (221/100:ℚ) (125689829643405,126089146996687)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(64136739032039/10000000000000:ℚ), (126089146996689/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(7645099292619/1000000000000:ℚ), (150802619808041/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(542419304359/10000000000000:ℚ), (544401356349/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (120533/300000:ℚ) (542419304359,544401356349)) (right:=powerIntervalFromScaled (120533/300000:ℚ) (542419304359,544401356349)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(71056928871/312500000000:ℚ), (2284308091241/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(74166684834949/10000000000000:ℚ), (148528798084169/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (74166684834949/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell23Weight33Second (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((120533/300000 : ℝ)^p+(0 : ℝ)^p) (179/100 : ℝ)≤0 := by
  let v0 : ℝ := (120533/300000 : ℝ)
  have h0 : (⟨(120533/300000:ℚ), (120533/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (120533/300000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (179/100 : ℝ)
  have h4 : (⟨(179/100:ℚ), (179/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (179/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(149/125:ℚ), (299/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(524/125:ℚ), (1049/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(542419304359/10000000000000:ℚ), (544401356349/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (120533/300000:ℚ) (542419304359,544401356349)) (right:=powerIntervalFromScaled (120533/300000:ℚ) (542419304359,544401356349)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(542419304359/10000000000000:ℚ), (544401356351/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(129312762159/2000000000000:ℚ), (162776005549/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(64136739032039/10000000000000:ℚ), (16071569684561/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (64136739032039,64286278738244)) (right:=powerIntervalFromScaled (179/100:ℚ) (64136739032039,64286278738244)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(268861210022307/10000000000000:ℚ), (33718153198209/1250000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-269098661774877/10000000000000:ℚ), (-268210106000111/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-268210106000111/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell23Weight33Data : MinorBoxPowers := ⟨⟨(542419304359,544401356349),(542419304359,544401356349)⟩,⟨(64136739032039,64286278738244),(64136739032039,64286278738244)⟩,⟨(0,2),(0,2)⟩,⟨(6741832212388,6750727674508),(6741832212388,6750727674508)⟩,⟨(233093337397021,233264020092935),(234015126945196,234186699481518)⟩⟩

private theorem minor310Cell23Weight33 (p x y z : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (120533/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (120533/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(57922957/2000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(399/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (120533/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell23Weight33First p hp y hy)
  have boundY : minorWeight p (120533/300000 : ℝ) y (0 : ℝ)≤minorWeight p (120533/300000 : ℝ) (179/100 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (120533/300000 : ℝ) y,minorWeight_swap p (120533/300000 : ℝ) (179/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(179/100 : ℝ)) (by norm_num : 0≤(120533/300000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell23Weight33Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell23Weight33Data) (by decide +kernel) hp
    (RatInterval.point_contains (120533/300000:ℚ)) (RatInterval.point_contains (179/100:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell23Weight33Data.range (RatInterval.point (120533/300000:ℚ)) (RatInterval.point (179/100:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((57922957/2000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell23Weight34Corner0 : MinorBoxPowers := ⟨⟨(5672383081878,5676409671496),(5672383081878,5676409671496)⟩,⟨(5672383081878,5676409671496),(5672383081878,5676409671496)⟩,⟨(37011104441470,37071848405949),(37011104441470,37071848405949)⟩,⟨(6541982644614,6551273705712),(6541982644614,6551273705712)⟩,⟨(142715771749376,142803988978532),(143058419126339,143146927953565)⟩⟩
private theorem minor310Cell23Weight34Corner0Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (396675577/10000000000 : ℝ)≤minorWeight p (251233/300000 : ℝ) (251233/300000 : ℝ) (452033/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight34Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (251233/300000:ℚ))
    (RatInterval.point_contains (251233/300000:ℚ)) (RatInterval.point_contains (452033/300000:ℚ))
  have h0 : (((396675577/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight34Corner0.range
    (RatInterval.point (251233/300000:ℚ)) (RatInterval.point (251233/300000:ℚ))
    (RatInterval.point (452033/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight34Corner1 : MinorBoxPowers := ⟨⟨(5672383081878,5676409671496),(5672383081878,5676409671496)⟩,⟨(37011104441470,37071848405949),(37011104441470,37071848405949)⟩,⟨(37011104441470,37071848405949),(37011104441470,37071848405949)⟩,⟨(13194627817819,13206908281936),(13194627817819,13206908281936)⟩,⟨(331478359177996,331748238366556),(332359402398431,332630204150745)⟩⟩
private theorem minor310Cell23Weight34Corner1Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (396675577/10000000000 : ℝ)≤minorWeight p (251233/300000 : ℝ) (452033/300000 : ℝ) (452033/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight34Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (251233/300000:ℚ))
    (RatInterval.point_contains (452033/300000:ℚ)) (RatInterval.point_contains (452033/300000:ℚ))
  have h0 : (((396675577/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight34Corner1.range
    (RatInterval.point (251233/300000:ℚ)) (RatInterval.point (452033/300000:ℚ))
    (RatInterval.point (452033/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight34Corner2 : MinorBoxPowers := ⟨⟨(37011104441470,37071848405949),(37011104441470,37071848405949)⟩,⟨(5672383081878,5676409671496),(5672383081878,5676409671496)⟩,⟨(37011104441470,37071848405949),(37011104441470,37071848405949)⟩,⟨(13194627817819,13206908281936),(13194627817819,13206908281936)⟩,⟨(331478359177996,331748238366556),(332359402398431,332630204150745)⟩⟩
private theorem minor310Cell23Weight34Corner2Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (396675577/10000000000 : ℝ)≤minorWeight p (452033/300000 : ℝ) (251233/300000 : ℝ) (452033/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight34Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (452033/300000:ℚ))
    (RatInterval.point_contains (251233/300000:ℚ)) (RatInterval.point_contains (452033/300000:ℚ))
  have h0 : (((396675577/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight34Corner2.range
    (RatInterval.point (452033/300000:ℚ)) (RatInterval.point (251233/300000:ℚ))
    (RatInterval.point (452033/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight34Corner3 : MinorBoxPowers := ⟨⟨(37011104441470,37071848405949),(37011104441470,37071848405949)⟩,⟨(37011104441470,37071848405949),(37011104441470,37071848405949)⟩,⟨(37011104441470,37071848405949),(37011104441470,37071848405949)⟩,⟨(26574710670238,26662013007783),(26574710670238,26662013007783)⟩,⟨(579940763327880,580488408513894),(581547118294540,582096654664401)⟩⟩
private theorem minor310Cell23Weight34Corner3Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (396675577/10000000000 : ℝ)≤minorWeight p (452033/300000 : ℝ) (452033/300000 : ℝ) (452033/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight34Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (452033/300000:ℚ))
    (RatInterval.point_contains (452033/300000:ℚ)) (RatInterval.point_contains (452033/300000:ℚ))
  have h0 : (((396675577/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight34Corner3.range
    (RatInterval.point (452033/300000:ℚ)) (RatInterval.point (452033/300000:ℚ))
    (RatInterval.point (452033/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell23Weight34 (p x y z : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(251233/300000:ℚ), (452033/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(251233/300000:ℚ), (452033/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(251233/300000:ℚ), (452033/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (396675577/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(399/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(251233/300000:ℚ), (452033/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell23Weight34Corner0Sound p hp) (minor310Cell23Weight34Corner1Sound p hp) (minor310Cell23Weight34Corner2Sound p hp) (minor310Cell23Weight34Corner3Sound p hp)


private def minor310Cell23Weight35Corner0 : MinorBoxPowers := ⟨⟨(3006199083505,3010724609678),(3006199083505,3010724609678)⟩,⟨(6646096153135,6649495393651),(6646096153135,6649495393651)⟩,⟨(14358329926791,14364840244909),(14358329926791,14364840244909)⟩,⟨(5473514043423,5484557581737),(5473514043423,5484557581737)⟩,⟨(43816019080991,43831069825740),(43860459750394,43875536099919)⟩⟩
private theorem minor310Cell23Weight35Corner0Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (260132657/2500000000 : ℝ)≤minorWeight p (205967/300000 : ℝ) (22/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight35Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (205967/300000:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((260132657/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight35Corner0.range
    (RatInterval.point (205967/300000:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight35Corner1 : MinorBoxPowers := ⟨⟨(3006199083505,3010724609678),(3006199083505,3010724609678)⟩,⟨(14358329926791,14364840244909),(14358329926791,14364840244909)⟩,⟨(14358329926791,14364840244909),(14358329926791,14364840244909)⟩,⟨(7303477840595,7311157474958),(7303477840595,7311157474958)⟩,⟨(70092751923028,70124486870794),(70158156414114,70189936192093)⟩⟩
private theorem minor310Cell23Weight35Corner1Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (260132657/2500000000 : ℝ)≤minorWeight p (205967/300000 : ℝ) (28/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight35Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (205967/300000:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((260132657/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight35Corner1.range
    (RatInterval.point (205967/300000:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight35Corner2 : MinorBoxPowers := ⟨⟨(9049209847974,9050341439723),(9049209847974,9050341439723)⟩,⟨(6646096153135,6649495393651),(6646096153135,6649495393651)⟩,⟨(14358329926791,14364840244909),(14358329926791,14364840244909)⟩,⟨(8267309825437,8272572603710),(8267309825437,8272572603710)⟩,⟨(63984816708820,64012429542306),(64024471090342,64052110261685)⟩⟩
private theorem minor310Cell23Weight35Corner2Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (260132657/2500000000 : ℝ)≤minorWeight p (290767/300000 : ℝ) (22/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight35Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (290767/300000:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((260132657/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight35Corner2.range
    (RatInterval.point (290767/300000:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight35Corner3 : MinorBoxPowers := ⟨⟨(9049209847974,9050341439723),(9049209847974,9050341439723)⟩,⟨(14358329926791,14364840244909),(14358329926791,14364840244909)⟩,⟨(14358329926791,14364840244909),(14358329926791,14364840244909)⟩,⟨(11027704628380,11031325330019),(11027704628380,11031325330019)⟩,⟨(94059659257466,94108679252426),(94119119512798,94168184329681)⟩⟩
private theorem minor310Cell23Weight35Corner3Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (260132657/2500000000 : ℝ)≤minorWeight p (290767/300000 : ℝ) (28/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight35Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (290767/300000:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((260132657/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight35Corner3.range
    (RatInterval.point (290767/300000:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell23Weight35 (p x y z : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(205967/300000:ℚ), (290767/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (260132657/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(399/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell23Weight35Corner0Sound p hp) (minor310Cell23Weight35Corner1Sound p hp) (minor310Cell23Weight35Corner2Sound p hp) (minor310Cell23Weight35Corner3Sound p hp)


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private def minor310Cell23Weight36Corner0 : MinorBoxPowers := ⟨⟨(6646096153135,6649495393651),(6646096153135,6649495393651)⟩,⟨(6646096153135,6649495393651),(6646096153135,6649495393651)⟩,⟨(9049209847974,9050341439723),(9049209847974,9050341439723)⟩,⟨(7365505392059,7373041704071),(7365505392059,7373041704071)⟩,⟨(38801670018744,38813901743724),(38824903391380,38837147844530)⟩⟩
private theorem minor310Cell23Weight36Corner0Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (347833637/2500000000 : ℝ)≤minorWeight p (22/25 : ℝ) (22/25 : ℝ) (290767/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight36Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (22/25:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (290767/300000:ℚ))
  have h0 : (((347833637/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight36Corner0.range
    (RatInterval.point (22/25:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (290767/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight36Corner1 : MinorBoxPowers := ⟨⟨(6646096153135,6649495393651),(6646096153135,6649495393651)⟩,⟨(14358329926791,14364840244909),(14358329926791,14364840244909)⟩,⟨(9049209847974,9050341439723),(9049209847974,9050341439723)⟩,⟨(9828019986598,9828590212526),(9828019986598,9828590212526)⟩,⟨(63984816708820,64012429542306),(64024471090342,64052110261685)⟩⟩
private theorem minor310Cell23Weight36Corner1Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (347833637/2500000000 : ℝ)≤minorWeight p (22/25 : ℝ) (28/25 : ℝ) (290767/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight36Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (22/25:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (290767/300000:ℚ))
  have h0 : (((347833637/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight36Corner1.range
    (RatInterval.point (22/25:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (290767/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight36Corner2 : MinorBoxPowers := ⟨⟨(14358329926791,14364840244909),(14358329926791,14364840244909)⟩,⟨(6646096153135,6649495393651),(6646096153135,6649495393651)⟩,⟨(9049209847974,9050341439723),(9049209847974,9050341439723)⟩,⟨(9828019986598,9828590212526),(9828019986598,9828590212526)⟩,⟨(63984816708820,64012429542306),(64024471090342,64052110261685)⟩⟩
private theorem minor310Cell23Weight36Corner2Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (347833637/2500000000 : ℝ)≤minorWeight p (28/25 : ℝ) (22/25 : ℝ) (290767/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight36Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (28/25:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (290767/300000:ℚ))
  have h0 : (((347833637/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight36Corner2.range
    (RatInterval.point (28/25:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (290767/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight36Corner3 : MinorBoxPowers := ⟨⟨(14358329926791,14364840244909),(14358329926791,14364840244909)⟩,⟨(14358329926791,14364840244909),(14358329926791,14364840244909)⟩,⟨(9049209847974,9050341439723),(9049209847974,9050341439723)⟩,⟨(13101944820469,13113828816300),(13101944820469,13113828816300)⟩,⟨(94059659257466,94108679252426),(94119119512798,94168184329681)⟩⟩
private theorem minor310Cell23Weight36Corner3Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (347833637/2500000000 : ℝ)≤minorWeight p (28/25 : ℝ) (28/25 : ℝ) (290767/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight36Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (28/25:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (290767/300000:ℚ))
  have h0 : (((347833637/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight36Corner3.range
    (RatInterval.point (28/25:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (290767/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell23Weight36 (p x y z : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(205967/300000:ℚ), (290767/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (347833637/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(399/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(205967/300000:ℚ), (290767/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell23Weight36Corner0Sound p hp) (minor310Cell23Weight36Corner1Sound p hp) (minor310Cell23Weight36Corner2Sound p hp) (minor310Cell23Weight36Corner3Sound p hp)


private theorem minor310Cell23Weight37First (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (130033/300000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(44/25 : ℝ)^p) (130033/300000 : ℝ) := by
  let v0 : ℝ := (44/25 : ℝ)
  have h0 : (⟨(44/25:ℚ), (44/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44/25:ℚ)
  let v2 : ℝ := (130033/300000 : ℝ)
  have h2 : (⟨(130033/300000:ℚ), (130033/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (130033/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(149/125:ℚ), (299/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(524/125:ℚ), (1049/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (173391577709/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (130033/300000:ℚ) (691250914625,693566310836)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(60768208850977/10000000000000:ℚ), (60905776760899/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (60768208850977,60905776760899)) (right:=powerIntervalFromScaled (44/25:ℚ) (60768208850977,60905776760899)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(60768208850977/10000000000000:ℚ), (12319868614347/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(18108926237591/2500000000000:ℚ), (18418203578449/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(5530007317/80000000000:ℚ), (173391577709/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (130033/300000:ℚ) (691250914625,693566310836)) (right:=powerIntervalFromScaled (130033/300000:ℚ) (691250914625,693566310836)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(724430958527/2500000000000:ℚ), (727551060067/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(4345343794381/625000000000:ℚ), (8846886309961/1250000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (4345343794381/625000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell23Weight37Second (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((130033/300000 : ℝ)^p+(44/25 : ℝ)^p) (130033/300000 : ℝ) := by
  let v0 : ℝ := (130033/300000 : ℝ)
  have h0 : (⟨(130033/300000:ℚ), (130033/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (130033/300000:ℚ)
  let v2 : ℝ := (44/25 : ℝ)
  have h2 : (⟨(44/25:ℚ), (44/25:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44/25:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(149/125:ℚ), (299/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(524/125:ℚ), (1049/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(5530007317/80000000000:ℚ), (173391577709/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (130033/300000:ℚ) (691250914625,693566310836)) (right:=powerIntervalFromScaled (130033/300000:ℚ) (691250914625,693566310836)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(60768208850977/10000000000000:ℚ), (60905776760899/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (60768208850977,60905776760899)) (right:=powerIntervalFromScaled (44/25:ℚ) (60768208850977,60905776760899)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(30729729882801/5000000000000:ℚ), (12319868614347/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(73259676040597/10000000000000:ℚ), (18418203578449/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(724430958527/2500000000000:ℚ), (727551060067/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(70349471800329/10000000000000:ℚ), (8846886309961/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (70349471800329/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell23Weight37Data : MinorBoxPowers := ⟨⟨(691250914625,693566310836),(691250914625,693566310836)⟩,⟨(691250914625,693566310836),(691250914625,693566310836)⟩,⟨(60768208850977,60905776760899),(60768208850977,60905776760899)⟩,⟨(1353761402302,1362845639478),(1353761402302,1362845639478)⟩,⟨(217930923308734,218087093404608),(218772612062818,218929581492785)⟩⟩

private theorem minor310Cell23Weight37 (p x y z : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (130033/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (130033/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(44/25 : ℝ)^p) : minorWeight p x y z≤(62535671/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(399/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (130033/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (130033/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(44/25 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell23Weight37First p hp y hy)
  have boundY : minorWeight p (130033/300000 : ℝ) y (44/25 : ℝ)≤minorWeight p (130033/300000 : ℝ) (130033/300000 : ℝ) (44/25 : ℝ) := by
    rw [minorWeight_swap p (130033/300000 : ℝ) y,minorWeight_swap p (130033/300000 : ℝ) (130033/300000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(130033/300000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell23Weight37Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell23Weight37Data) (by decide +kernel) hp
    (RatInterval.point_contains (130033/300000:ℚ)) (RatInterval.point_contains (130033/300000:ℚ)) (RatInterval.point_contains (44/25:ℚ))
  have exactUpper : ((minor310Cell23Weight37Data.range (RatInterval.point (130033/300000:ℚ)) (RatInterval.point (130033/300000:ℚ)) (RatInterval.point (44/25:ℚ))).hi:ℝ)≤
      (((62535671/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell23Weight38First (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (130033/300000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (130033/300000 : ℝ)
  have h2 : (⟨(130033/300000:ℚ), (130033/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (130033/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(149/125:ℚ), (299/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(524/125:ℚ), (1049/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(60768208850977/10000000000000:ℚ), (131641452817293/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (60768208850977,60905776760899)) (right:=powerIntervalFromScaled (56/25:ℚ) (131217474423071,131641452817293)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(60768208850977/10000000000000:ℚ), (26328290563459/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(18108926237591/2500000000000:ℚ), (31488635513897/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(5530007317/80000000000:ℚ), (173391577709/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (130033/300000:ℚ) (691250914625,693566310836)) (right:=powerIntervalFromScaled (130033/300000:ℚ) (691250914625,693566310836)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(724430958527/2500000000000:ℚ), (727551060067/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(4345343794381/625000000000:ℚ), (154545453735377/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (4345343794381/625000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell23Weight38Second (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((130033/300000 : ℝ)^p+(0 : ℝ)^p) (44/25 : ℝ)≤0 := by
  let v0 : ℝ := (130033/300000 : ℝ)
  have h0 : (⟨(130033/300000:ℚ), (130033/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (130033/300000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (44/25 : ℝ)
  have h4 : (⟨(44/25:ℚ), (44/25:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44/25:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(149/125:ℚ), (299/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(524/125:ℚ), (1049/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(5530007317/80000000000:ℚ), (173391577709/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (130033/300000:ℚ) (691250914625,693566310836)) (right:=powerIntervalFromScaled (130033/300000:ℚ) (691250914625,693566310836)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(5530007317/80000000000:ℚ), (346783155419/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(823971090233/10000000000000:ℚ), (829505307763/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(60768208850977/10000000000000:ℚ), (60905776760899/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (60768208850977,60905776760899)) (right:=powerIntervalFromScaled (44/25:ℚ) (60768208850977,60905776760899)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(50948066300659/2000000000000:ℚ), (255560639288733/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-509473336397/20000000000:ℚ), (-63477706548883/2500000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-63477706548883/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell23Weight38Data : MinorBoxPowers := ⟨⟨(691250914625,693566310836),(691250914625,693566310836)⟩,⟨(60768208850977,60905776760899),(60768208850977,60905776760899)⟩,⟨(0,2),(0,2)⟩,⟨(7234428262702,7242265376425),(7234428262702,7242265376425)⟩,⟨(213858180288170,214010493323972),(214679825578608,214832915305091)⟩⟩

private theorem minor310Cell23Weight38 (p x y z : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (130033/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (130033/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(338648041/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(399/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (130033/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell23Weight38First p hp y hy)
  have boundY : minorWeight p (130033/300000 : ℝ) y (0 : ℝ)≤minorWeight p (130033/300000 : ℝ) (44/25 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (130033/300000 : ℝ) y,minorWeight_swap p (130033/300000 : ℝ) (44/25 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(44/25 : ℝ)) (by norm_num : 0≤(130033/300000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell23Weight38Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell23Weight38Data) (by decide +kernel) hp
    (RatInterval.point_contains (130033/300000:ℚ)) (RatInterval.point_contains (44/25:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell23Weight38Data.range (RatInterval.point (130033/300000:ℚ)) (RatInterval.point (44/25:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((338648041/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell23Weight39Corner0 : MinorBoxPowers := ⟨⟨(4722588359916,4727024758178),(4722588359916,4727024758178)⟩,⟨(4722588359916,4727024758178),(4722588359916,4727024758178)⟩,⟨(40795754227171,40867695456730),(40795754227171,40867695456730)⟩,⟨(5703544049471,5714264898243),(5703544049471,5714264898243)⟩,⟨(152224921177507,152321300303202),(152638155843480,152734892854764)⟩⟩
private theorem minor310Cell23Weight39Corner0Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (167858969/5000000000 : ℝ)≤minorWeight p (237233/300000 : ℝ) (237233/300000 : ℝ) (466033/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight39Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (237233/300000:ℚ))
    (RatInterval.point_contains (237233/300000:ℚ)) (RatInterval.point_contains (466033/300000:ℚ))
  have h0 : (((167858969/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight39Corner0.range
    (RatInterval.point (237233/300000:ℚ)) (RatInterval.point (237233/300000:ℚ))
    (RatInterval.point (466033/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight39Corner1 : MinorBoxPowers := ⟨⟨(4722588359916,4727024758178),(4722588359916,4727024758178)⟩,⟨(40795754227171,40867695456730),(40795754227171,40867695456730)⟩,⟨(40795754227171,40867695456730),(40795754227171,40867695456730)⟩,⟨(12779219214232,12789740036399),(12779219214232,12789740036399)⟩,⟨(379231822731895,379552455643164),(380331632824978,380653451852392)⟩⟩
private theorem minor310Cell23Weight39Corner1Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (167858969/5000000000 : ℝ)≤minorWeight p (237233/300000 : ℝ) (466033/300000 : ℝ) (466033/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight39Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (237233/300000:ℚ))
    (RatInterval.point_contains (466033/300000:ℚ)) (RatInterval.point_contains (466033/300000:ℚ))
  have h0 : (((167858969/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight39Corner1.range
    (RatInterval.point (237233/300000:ℚ)) (RatInterval.point (466033/300000:ℚ))
    (RatInterval.point (466033/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight39Corner2 : MinorBoxPowers := ⟨⟨(40795754227171,40867695456730),(40795754227171,40867695456730)⟩,⟨(4722588359916,4727024758178),(4722588359916,4727024758178)⟩,⟨(40795754227171,40867695456730),(40795754227171,40867695456730)⟩,⟨(12779219214232,12789740036399),(12779219214232,12789740036399)⟩,⟨(379231822731895,379552455643164),(380331632824978,380653451852392)⟩⟩
private theorem minor310Cell23Weight39Corner2Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (167858969/5000000000 : ℝ)≤minorWeight p (466033/300000 : ℝ) (237233/300000 : ℝ) (466033/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight39Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (466033/300000:ℚ))
    (RatInterval.point_contains (237233/300000:ℚ)) (RatInterval.point_contains (466033/300000:ℚ))
  have h0 : (((167858969/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight39Corner2.range
    (RatInterval.point (466033/300000:ℚ)) (RatInterval.point (237233/300000:ℚ))
    (RatInterval.point (466033/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight39Corner3 : MinorBoxPowers := ⟨⟨(40795754227171,40867695456730),(40795754227171,40867695456730)⟩,⟨(40795754227171,40867695456730),(40795754227171,40867695456730)⟩,⟨(40795754227171,40867695456730),(40795754227171,40867695456730)⟩,⟨(28579081760054,28679966136801),(28579081760054,28679966136801)⟩,⟨(683444023281734,684115522996179),(685478116458987,686152088731103)⟩⟩
private theorem minor310Cell23Weight39Corner3Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (167858969/5000000000 : ℝ)≤minorWeight p (466033/300000 : ℝ) (466033/300000 : ℝ) (466033/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight39Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (466033/300000:ℚ))
    (RatInterval.point_contains (466033/300000:ℚ)) (RatInterval.point_contains (466033/300000:ℚ))
  have h0 : (((167858969/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight39Corner3.range
    (RatInterval.point (466033/300000:ℚ)) (RatInterval.point (466033/300000:ℚ))
    (RatInterval.point (466033/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell23Weight39 (p x y z : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(237233/300000:ℚ), (466033/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(237233/300000:ℚ), (466033/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(237233/300000:ℚ), (466033/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (167858969/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(399/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(237233/300000:ℚ), (466033/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell23Weight39Corner0Sound p hp) (minor310Cell23Weight39Corner1Sound p hp) (minor310Cell23Weight39Corner2Sound p hp) (minor310Cell23Weight39Corner3Sound p hp)


private def minor310Cell23Weight40Corner0 : MinorBoxPowers := ⟨⟨(2779119165776,2783576461148),(2779119165776,2783576461148)⟩,⟨(6290765255295,6294415606337),(6290765255295,6294415606337)⟩,⟨(14981206488112,14988796849895),(14981206488112,14988796849895)⟩,⟨(5206806571151,5218183724072),(5206806571151,5218183724072)⟩,⟨(43940645570792,43955768146382),(43989031121094,44004181606783)⟩⟩
private theorem minor310Cell23Weight40Corner0Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (973212767/10000000000 : ℝ)≤minorWeight p (66989/100000 : ℝ) (173/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight40Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (66989/100000:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((973212767/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight40Corner0.range
    (RatInterval.point (66989/100000:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight40Corner1 : MinorBoxPowers := ⟨⟨(2779119165776,2783576461148),(2779119165776,2783576461148)⟩,⟨(14981206488112,14988796849895),(14981206488112,14988796849895)⟩,⟨(14981206488112,14988796849895),(14981206488112,14988796849895)⟩,⟨(7205684291911,7213586314084),(7205684291911,7213586314084)⟩,⟨(73930923319626,73965312660330),(74005732758931,74040174304712)⟩⟩
private theorem minor310Cell23Weight40Corner1Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (973212767/10000000000 : ℝ)≤minorWeight p (66989/100000 : ℝ) (227/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight40Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (66989/100000:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((973212767/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight40Corner1.range
    (RatInterval.point (66989/100000:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight40Corner2 : MinorBoxPowers := ⟨⟨(9555991682452,9556534879284),(9555991682452,9556534879284)⟩,⟨(6290765255295,6294415606337),(6290765255295,6294415606337)⟩,⟨(14981206488112,14988796849895),(14981206488112,14988796849895)⟩,⟨(8265899192935,8271165793669),(8265899192935,8271165793669)⟩,⟨(66790003106370,66819493000471),(66833071155084,66862590084334)⟩⟩
private theorem minor310Cell23Weight40Corner2Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (973212767/10000000000 : ℝ)≤minorWeight p (98589/100000 : ℝ) (173/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight40Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (98589/100000:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((973212767/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight40Corner2.range
    (RatInterval.point (98589/100000:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight40Corner3 : MinorBoxPowers := ⟨⟨(9555991682452,9556534879284),(9555991682452,9556534879284)⟩,⟨(14981206488112,14988796849895),(14981206488112,14988796849895)⟩,⟨(14981206488112,14988796849895),(14981206488112,14988796849895)⟩,⟨(11434010668402,11439153569307),(11434010668402,11439153569307)⟩,⟨(101538694695598,101593419345219),(101606849190465,101661626429249)⟩⟩
private theorem minor310Cell23Weight40Corner3Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (973212767/10000000000 : ℝ)≤minorWeight p (98589/100000 : ℝ) (227/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight40Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (98589/100000:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((973212767/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight40Corner3.range
    (RatInterval.point (98589/100000:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell23Weight40 (p x y z : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(66989/100000:ℚ), (98589/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (973212767/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(399/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell23Weight40Corner0Sound p hp) (minor310Cell23Weight40Corner1Sound p hp) (minor310Cell23Weight40Corner2Sound p hp) (minor310Cell23Weight40Corner3Sound p hp)


private def minor310Cell23Weight41Corner0 : MinorBoxPowers := ⟨⟨(6290765255295,6294415606337),(6290765255295,6294415606337)⟩,⟨(6290765255295,6294415606337),(6290765255295,6294415606337)⟩,⟨(9555991682452,9556534879284),(9555991682452,9556534879284)⟩,⟨(7068748482815,7076954447853),(7068748482815,7076954447853)⟩,⟨(38206292467081,38218199129789),(38229129142253,38241048233669)⟩⟩
private theorem minor310Cell23Weight41Corner0Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (41572209/312500000 : ℝ)≤minorWeight p (173/200 : ℝ) (173/200 : ℝ) (98589/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight41Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (173/200:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (98589/100000:ℚ))
  have h0 : (((41572209/312500000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight41Corner0.range
    (RatInterval.point (173/200:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (98589/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight41Corner1 : MinorBoxPowers := ⟨⟨(6290765255295,6294415606337),(6290765255295,6294415606337)⟩,⟨(14981206488112,14988796849895),(14981206488112,14988796849895)⟩,⟨(9555991682452,9556534879284),(9555991682452,9556534879284)⟩,⟨(9782420224387,9783139967826),(9782420224387,9783139967826)⟩,⟨(66790003106370,66819493000471),(66833071155084,66862590084334)⟩⟩
private theorem minor310Cell23Weight41Corner1Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (41572209/312500000 : ℝ)≤minorWeight p (173/200 : ℝ) (227/200 : ℝ) (98589/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight41Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (173/200:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (98589/100000:ℚ))
  have h0 : (((41572209/312500000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight41Corner1.range
    (RatInterval.point (173/200:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (98589/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight41Corner2 : MinorBoxPowers := ⟨⟨(14981206488112,14988796849895),(14981206488112,14988796849895)⟩,⟨(6290765255295,6294415606337),(6290765255295,6294415606337)⟩,⟨(9555991682452,9556534879284),(9555991682452,9556534879284)⟩,⟨(9782420224387,9783139967826),(9782420224387,9783139967826)⟩,⟨(66790003106370,66819493000471),(66833071155084,66862590084334)⟩⟩
private theorem minor310Cell23Weight41Corner2Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (41572209/312500000 : ℝ)≤minorWeight p (227/200 : ℝ) (173/200 : ℝ) (98589/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight41Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (227/200:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (98589/100000:ℚ))
  have h0 : (((41572209/312500000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight41Corner2.range
    (RatInterval.point (227/200:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (98589/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight41Corner3 : MinorBoxPowers := ⟨⟨(14981206488112,14988796849895),(14981206488112,14988796849895)⟩,⟨(14981206488112,14988796849895),(14981206488112,14988796849895)⟩,⟨(9555991682452,9556534879284),(9555991682452,9556534879284)⟩,⟨(13524154823279,13537862562114),(13524154823279,13537862562114)⟩,⟨(101538694695598,101593419345219),(101606849190465,101661626429249)⟩⟩
private theorem minor310Cell23Weight41Corner3Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (41572209/312500000 : ℝ)≤minorWeight p (227/200 : ℝ) (227/200 : ℝ) (98589/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight41Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (227/200:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (98589/100000:ℚ))
  have h0 : (((41572209/312500000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight41Corner3.range
    (RatInterval.point (227/200:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (98589/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell23Weight41 (p x y z : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(66989/100000:ℚ), (98589/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (41572209/312500000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(399/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(66989/100000:ℚ), (98589/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell23Weight41Corner0Sound p hp) (minor310Cell23Weight41Corner1Sound p hp) (minor310Cell23Weight41Corner2Sound p hp) (minor310Cell23Weight41Corner3Sound p hp)


private theorem minor310Cell23Weight42First (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (46511/100000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(173/100 : ℝ)^p) (46511/100000 : ℝ) := by
  let v0 : ℝ := (173/100 : ℝ)
  have h0 : (⟨(173/100:ℚ), (173/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (173/100:ℚ)
  let v2 : ℝ := (46511/100000 : ℝ)
  have h2 : (⟨(46511/100000:ℚ), (46511/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (46511/100000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(149/125:ℚ), (299/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(524/125:ℚ), (1049/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (54289737097/625000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (46511/100000:ℚ) (865980163322,868635793552)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(57523216352021/10000000000000:ℚ), (57649473535453/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (57523216352021,57649473535453)) (right:=powerIntervalFromScaled (173/100:ℚ) (57523216352021,57649473535453)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(57523216352021/10000000000000:ℚ), (11703621865801/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(68567673891609/10000000000000:ℚ), (6998765875749/1000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(432990081661/5000000000000:ℚ), (54289737097/625000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (46511/100000:ℚ) (865980163322,868635793552)) (right:=powerIntervalFromScaled (46511/100000:ℚ) (865980163322,868635793552)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(726037768929/2000000000000:ℚ), (728959157949/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(8115359762733/1250000000000:ℚ), (13271493982569/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (8115359762733/1250000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell23Weight42Second (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((46511/100000 : ℝ)^p+(173/100 : ℝ)^p) (46511/100000 : ℝ) := by
  let v0 : ℝ := (46511/100000 : ℝ)
  have h0 : (⟨(46511/100000:ℚ), (46511/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (46511/100000:ℚ)
  let v2 : ℝ := (173/100 : ℝ)
  have h2 : (⟨(173/100:ℚ), (173/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (173/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(149/125:ℚ), (299/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(524/125:ℚ), (1049/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(432990081661/5000000000000:ℚ), (54289737097/625000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (46511/100000:ℚ) (865980163322,868635793552)) (right:=powerIntervalFromScaled (46511/100000:ℚ) (865980163322,868635793552)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(57523216352021/10000000000000:ℚ), (57649473535453/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (57523216352021,57649473535453)) (right:=powerIntervalFromScaled (173/100:ℚ) (57523216352021,57649473535453)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(58389196515343/10000000000000:ℚ), (11703621865801/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(4349995140393/625000000000:ℚ), (6998765875749/1000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(726037768929/2000000000000:ℚ), (728959157949/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(65955126456543/10000000000000:ℚ), (13271493982569/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (65955126456543/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell23Weight42Data : MinorBoxPowers := ⟨⟨(865980163322,868635793552),(865980163322,868635793552)⟩,⟨(865980163322,868635793552),(865980163322,868635793552)⟩,⟨(57523216352021,57649473535453),(57523216352021,57649473535453)⟩,⟨(1602482072235,1612325542468),(1602482072235,1612325542468)⟩,⟨(201080715266746,201221046273212),(201834363918532,201975396527917)⟩⟩

private theorem minor310Cell23Weight42 (p x y z : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (46511/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (46511/100000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(173/100 : ℝ)^p) : minorWeight p x y z≤(80183003/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(399/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (46511/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (46511/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(173/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell23Weight42First p hp y hy)
  have boundY : minorWeight p (46511/100000 : ℝ) y (173/100 : ℝ)≤minorWeight p (46511/100000 : ℝ) (46511/100000 : ℝ) (173/100 : ℝ) := by
    rw [minorWeight_swap p (46511/100000 : ℝ) y,minorWeight_swap p (46511/100000 : ℝ) (46511/100000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(46511/100000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell23Weight42Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell23Weight42Data) (by decide +kernel) hp
    (RatInterval.point_contains (46511/100000:ℚ)) (RatInterval.point_contains (46511/100000:ℚ)) (RatInterval.point_contains (173/100:ℚ))
  have exactUpper : ((minor310Cell23Weight42Data.range (RatInterval.point (46511/100000:ℚ)) (RatInterval.point (46511/100000:ℚ)) (RatInterval.point (173/100:ℚ))).hi:ℝ)≤
      (((80183003/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell23Weight43First (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (46511/100000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (46511/100000 : ℝ)
  have h2 : (⟨(46511/100000:ℚ), (46511/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (46511/100000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(149/125:ℚ), (299/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(524/125:ℚ), (1049/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(57523216352021/10000000000000:ℚ), (137359480485883/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (57523216352021,57649473535453)) (right:=powerIntervalFromScaled (227/100:ℚ) (136909800039671,137359480485883)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(57523216352021/10000000000000:ℚ), (27471896097177/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(68567673891609/10000000000000:ℚ), (164281938661119/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(432990081661/5000000000000:ℚ), (54289737097/625000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (46511/100000:ℚ) (865980163322,868635793552)) (right:=powerIntervalFromScaled (46511/100000:ℚ) (865980163322,868635793552)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(726037768929/2000000000000:ℚ), (728959157949/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(8115359762733/1250000000000:ℚ), (80325874908237/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (8115359762733/1250000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell23Weight43Second (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((46511/100000 : ℝ)^p+(0 : ℝ)^p) (173/100 : ℝ)≤0 := by
  let v0 : ℝ := (46511/100000 : ℝ)
  have h0 : (⟨(46511/100000:ℚ), (46511/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (46511/100000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (173/100 : ℝ)
  have h4 : (⟨(173/100:ℚ), (173/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (173/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(149/125:ℚ), (299/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(524/125:ℚ), (1049/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(432990081661/5000000000000:ℚ), (54289737097/625000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (46511/100000:ℚ) (865980163322,868635793552)) (right:=powerIntervalFromScaled (46511/100000:ℚ) (865980163322,868635793552)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(432990081661/5000000000000:ℚ), (434317896777/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(1032248354679/10000000000000:ℚ), (1038888409091/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(57523216352021/10000000000000:ℚ), (57649473535453/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (57523216352021,57649473535453)) (right:=powerIntervalFromScaled (173/100:ℚ) (57523216352021,57649473535453)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(30142165368459/1250000000000:ℚ), (241897190954761/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-120432471300041/5000000000000:ℚ), (-240098434538581/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-240098434538581/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell23Weight43Data : MinorBoxPowers := ⟨⟨(865980163322,868635793552),(865980163322,868635793552)⟩,⟨(57523216352021,57649473535453),(57523216352021,57649473535453)⟩,⟨(0,2),(0,2)⟩,⟨(7710805156385,7717512152021),(7710805156385,7717512152021)⟩,⟨(196148907860600,196284663978615),(196879913416736,197016345832815)⟩⟩

private theorem minor310Cell23Weight43 (p x y z : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (46511/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (46511/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(196725851/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(399/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (46511/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell23Weight43First p hp y hy)
  have boundY : minorWeight p (46511/100000 : ℝ) y (0 : ℝ)≤minorWeight p (46511/100000 : ℝ) (173/100 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (46511/100000 : ℝ) y,minorWeight_swap p (46511/100000 : ℝ) (173/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(173/100 : ℝ)) (by norm_num : 0≤(46511/100000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell23Weight43Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell23Weight43Data) (by decide +kernel) hp
    (RatInterval.point_contains (46511/100000:ℚ)) (RatInterval.point_contains (173/100:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell23Weight43Data.range (RatInterval.point (46511/100000:ℚ)) (RatInterval.point (173/100:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((196725851/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell23Weight44Corner0 : MinorBoxPowers := ⟨⟨(3888233186094,3892832828990),(3888233186094,3892832828990)⟩,⟨(3888233186094,3892832828990),(3888233186094,3892832828990)⟩,⟨(44838005641829,44922393385210),(44838005641829,44922393385210)⟩,⟨(4931238880783,4942912745365),(4931238880783,4942912745365)⟩,⟨(164550905935207,164658069294693),(165044895759218,165152495908311)⟩⟩
private theorem minor310Cell23Weight44Corner0Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (17639793/625000000 : ℝ)≤minorWeight p (74411/100000 : ℝ) (74411/100000 : ℝ) (160011/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight44Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (74411/100000:ℚ))
    (RatInterval.point_contains (74411/100000:ℚ)) (RatInterval.point_contains (160011/100000:ℚ))
  have h0 : (((17639793/625000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight44Corner0.range
    (RatInterval.point (74411/100000:ℚ)) (RatInterval.point (74411/100000:ℚ))
    (RatInterval.point (160011/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight44Corner1 : MinorBoxPowers := ⟨⟨(3888233186094,3892832828990),(3888233186094,3892832828990)⟩,⟨(44838005641829,44922393385210),(44838005641829,44922393385210)⟩,⟨(44838005641829,44922393385210),(44838005641829,44922393385210)⟩,⟨(12312268579457,12320865837204),(12312268579457,12320865837204)⟩,⟨(434497618614609,434878730254060),(435856503379047,436239123596795)⟩⟩
private theorem minor310Cell23Weight44Corner1Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (17639793/625000000 : ℝ)≤minorWeight p (74411/100000 : ℝ) (160011/100000 : ℝ) (160011/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight44Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (74411/100000:ℚ))
    (RatInterval.point_contains (160011/100000:ℚ)) (RatInterval.point_contains (160011/100000:ℚ))
  have h0 : (((17639793/625000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight44Corner1.range
    (RatInterval.point (74411/100000:ℚ)) (RatInterval.point (160011/100000:ℚ))
    (RatInterval.point (160011/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight44Corner2 : MinorBoxPowers := ⟨⟨(44838005641829,44922393385210),(44838005641829,44922393385210)⟩,⟨(3888233186094,3892832828990),(3888233186094,3892832828990)⟩,⟨(44838005641829,44922393385210),(44838005641829,44922393385210)⟩,⟨(12312268579457,12320865837204),(12312268579457,12320865837204)⟩,⟨(434497618614609,434878730254060),(435856503379047,436239123596795)⟩⟩
private theorem minor310Cell23Weight44Corner2Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (17639793/625000000 : ℝ)≤minorWeight p (160011/100000 : ℝ) (74411/100000 : ℝ) (160011/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight44Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (160011/100000:ℚ))
    (RatInterval.point_contains (74411/100000:ℚ)) (RatInterval.point_contains (160011/100000:ℚ))
  have h0 : (((17639793/625000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight44Corner2.range
    (RatInterval.point (160011/100000:ℚ)) (RatInterval.point (74411/100000:ℚ))
    (RatInterval.point (160011/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight44Corner3 : MinorBoxPowers := ⟨⟨(44838005641829,44922393385210),(44838005641829,44922393385210)⟩,⟨(44838005641829,44922393385210),(44838005641829,44922393385210)⟩,⟨(44838005641829,44922393385210),(44838005641829,44922393385210)⟩,⟨(30668548158149,30784096785476),(30668548158149,30784096785476)⟩,⟨(801514101115621,802331328699759),(804060151105218,804880568052379)⟩⟩
private theorem minor310Cell23Weight44Corner3Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (17639793/625000000 : ℝ)≤minorWeight p (160011/100000 : ℝ) (160011/100000 : ℝ) (160011/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight44Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (160011/100000:ℚ))
    (RatInterval.point_contains (160011/100000:ℚ)) (RatInterval.point_contains (160011/100000:ℚ))
  have h0 : (((17639793/625000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight44Corner3.range
    (RatInterval.point (160011/100000:ℚ)) (RatInterval.point (160011/100000:ℚ))
    (RatInterval.point (160011/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell23Weight44 (p x y z : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(74411/100000:ℚ), (160011/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(74411/100000:ℚ), (160011/100000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(74411/100000:ℚ), (160011/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (17639793/625000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(399/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(74411/100000:ℚ), (160011/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell23Weight44Corner0Sound p hp) (minor310Cell23Weight44Corner1Sound p hp) (minor310Cell23Weight44Corner2Sound p hp) (minor310Cell23Weight44Corner3Sound p hp)


private def minor310Cell23Weight45Corner0 : MinorBoxPowers := ⟨⟨(2564112994096,2568484284453),(2564112994096,2568484284453)⟩,⟨(5948711219426,5952579589377),(5948711219426,5952579589377)⟩,⟨(15622391115216,15631127219848),(15622391115216,15631127219848)⟩,⟨(4947648245499,4959305854586),(4947648245499,4959305854586)⟩,⟨(44200193147008,44215465581402),(44252643615863,44267946377481)⟩⟩
private theorem minor310Cell23Weight45Corner0Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (908661849/10000000000 : ℝ)≤minorWeight p (195967/300000 : ℝ) (17/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight45Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (195967/300000:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((908661849/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight45Corner0.range
    (RatInterval.point (195967/300000:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight45Corner1 : MinorBoxPowers := ⟨⟨(2564112994096,2568484284453),(2564112994096,2568484284453)⟩,⟨(15622391115216,15631127219848),(15622391115216,15631127219848)⟩,⟨(15622391115216,15631127219848),(15622391115216,15631127219848)⟩,⟨(7102453477204,7110585445350),(7102453477204,7110585445350)⟩,⟨(78041469176541,78078752643232),(78126535011969,78163878912570)⟩⟩
private theorem minor310Cell23Weight45Corner1Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (908661849/10000000000 : ℝ)≤minorWeight p (195967/300000 : ℝ) (23/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight45Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (195967/300000:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((908661849/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight45Corner1.range
    (RatInterval.point (195967/300000:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight45Corner2 : MinorBoxPowers := ⟨⟨(10081837708890,10081940681436),(10081837708890,10081940681436)⟩,⟨(5948711219426,5952579589377),(5948711219426,5952579589377)⟩,⟨(15622391115216,15631127219848),(15622391115216,15631127219848)⟩,⟨(8258692850325,8263978965909),(8258692850325,8263978965909)⟩,⟨(69832371312437,69863927928362),(69879664988612,69911253978701)⟩⟩
private theorem minor310Cell23Weight45Corner2Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (908661849/10000000000 : ℝ)≤minorWeight p (300767/300000 : ℝ) (17/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight45Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (300767/300000:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((908661849/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight45Corner2.range
    (RatInterval.point (300767/300000:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight45Corner3 : MinorBoxPowers := ⟨⟨(10081837708890,10081940681436),(10081837708890,10081940681436)⟩,⟨(15622391115216,15631127219848),(15622391115216,15631127219848)⟩,⟨(15622391115216,15631127219848),(15622391115216,15631127219848)⟩,⟨(11848780913827,11855527887481),(11848780913827,11855527887481)⟩,⟨(109497775622859,109558711756686),(109576331885689,109637330014425)⟩⟩
private theorem minor310Cell23Weight45Corner3Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (908661849/10000000000 : ℝ)≤minorWeight p (300767/300000 : ℝ) (23/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight45Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (300767/300000:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((908661849/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight45Corner3.range
    (RatInterval.point (300767/300000:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell23Weight45 (p x y z : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(195967/300000:ℚ), (300767/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (908661849/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(399/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell23Weight45Corner0Sound p hp) (minor310Cell23Weight45Corner1Sound p hp) (minor310Cell23Weight45Corner2Sound p hp) (minor310Cell23Weight45Corner3Sound p hp)


private def minor310Cell23Weight46Corner0 : MinorBoxPowers := ⟨⟨(5948711219426,5952579589377),(5948711219426,5952579589377)⟩,⟨(5948711219426,5952579589377),(5948711219426,5952579589377)⟩,⟨(10081837708890,10081940681436),(10081837708890,10081940681436)⟩,⟨(6779069249102,6787888797856),(6779069249102,6787888797856)⟩,⟨(37746717184140,37758374403490),(37769429509624,37781099026087)⟩⟩
private theorem minor310Cell23Weight46Corner0Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (1272756139/10000000000 : ℝ)≤minorWeight p (17/20 : ℝ) (17/20 : ℝ) (300767/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight46Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (17/20:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (300767/300000:ℚ))
  have h0 : (((1272756139/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight46Corner0.range
    (RatInterval.point (17/20:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (300767/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight46Corner1 : MinorBoxPowers := ⟨⟨(5948711219426,5952579589377),(5948711219426,5952579589377)⟩,⟨(15622391115216,15631127219848),(15622391115216,15631127219848)⟩,⟨(10081837708890,10081940681436),(10081837708890,10081940681436)⟩,⟨(9731496980265,9732382858793),(9731496980265,9732382858793)⟩,⟨(69832371312437,69863927928362),(69879664988612,69911253978701)⟩⟩
private theorem minor310Cell23Weight46Corner1Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (1272756139/10000000000 : ℝ)≤minorWeight p (17/20 : ℝ) (23/20 : ℝ) (300767/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight46Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (17/20:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (300767/300000:ℚ))
  have h0 : (((1272756139/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight46Corner1.range
    (RatInterval.point (17/20:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (300767/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight46Corner2 : MinorBoxPowers := ⟨⟨(15622391115216,15631127219848),(15622391115216,15631127219848)⟩,⟨(5948711219426,5952579589377),(5948711219426,5952579589377)⟩,⟨(10081837708890,10081940681436),(10081837708890,10081940681436)⟩,⟨(9731496980265,9732382858793),(9731496980265,9732382858793)⟩,⟨(69832371312437,69863927928362),(69879664988612,69911253978701)⟩⟩
private theorem minor310Cell23Weight46Corner2Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (1272756139/10000000000 : ℝ)≤minorWeight p (23/20 : ℝ) (17/20 : ℝ) (300767/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight46Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (23/20:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (300767/300000:ℚ))
  have h0 : (((1272756139/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight46Corner2.range
    (RatInterval.point (23/20:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (300767/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight46Corner3 : MinorBoxPowers := ⟨⟨(15622391115216,15631127219848),(15622391115216,15631127219848)⟩,⟨(15622391115216,15631127219848),(15622391115216,15631127219848)⟩,⟨(10081837708890,10081940681436),(10081837708890,10081940681436)⟩,⟨(13954158491817,13969769299742),(13954158491817,13969769299742)⟩,⟨(109497775622859,109558711756686),(109576331885689,109637330014425)⟩⟩
private theorem minor310Cell23Weight46Corner3Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (1272756139/10000000000 : ℝ)≤minorWeight p (23/20 : ℝ) (23/20 : ℝ) (300767/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight46Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (23/20:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (300767/300000:ℚ))
  have h0 : (((1272756139/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight46Corner3.range
    (RatInterval.point (23/20:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (300767/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell23Weight46 (p x y z : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(195967/300000:ℚ), (300767/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1272756139/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(399/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(195967/300000:ℚ), (300767/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell23Weight46Corner0Sound p hp) (minor310Cell23Weight46Corner1Sound p hp) (minor310Cell23Weight46Corner2Sound p hp) (minor310Cell23Weight46Corner3Sound p hp)


private theorem minor310Cell23Weight47First (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (149033/300000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(17/10 : ℝ)^p) (149033/300000 : ℝ) := by
  let v0 : ℝ := (17/10 : ℝ)
  have h0 : (⟨(17/10:ℚ), (17/10:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17/10:ℚ)
  let v2 : ℝ := (149033/300000 : ℝ)
  have h2 : (⟨(149033/300000:ℚ), (149033/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (149033/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(149/125:ℚ), (299/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(524/125:ℚ), (1049/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (1071880858717/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (149033/300000:ℚ) (1068885437457,1071880858717)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(54399255623921/10000000000000:ℚ), (27257420687071/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (54399255623921,54514841374142)) (right:=powerIntervalFromScaled (17/10:ℚ) (54399255623921,54514841374142)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(54399255623921/10000000000000:ℚ), (55586722232859/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(64843912703713/10000000000000:ℚ), (132963439581/20000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(1068885437457/10000000000000:ℚ), (1071880858717/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (149033/300000:ℚ) (1068885437457,1071880858717)) (right:=powerIntervalFromScaled (149033/300000:ℚ) (1068885437457,1071880858717)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(4480767753819/10000000000000:ℚ), (4497612083177/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(7543287577567/1250000000000:ℚ), (62000952036681/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (7543287577567/1250000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell23Weight47Second (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((149033/300000 : ℝ)^p+(17/10 : ℝ)^p) (149033/300000 : ℝ) := by
  let v0 : ℝ := (149033/300000 : ℝ)
  have h0 : (⟨(149033/300000:ℚ), (149033/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (149033/300000:ℚ)
  let v2 : ℝ := (17/10 : ℝ)
  have h2 : (⟨(17/10:ℚ), (17/10:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17/10:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(149/125:ℚ), (299/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(524/125:ℚ), (1049/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(1068885437457/10000000000000:ℚ), (1071880858717/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (149033/300000:ℚ) (1068885437457,1071880858717)) (right:=powerIntervalFromScaled (149033/300000:ℚ) (1068885437457,1071880858717)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(54399255623921/10000000000000:ℚ), (27257420687071/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (54399255623921,54514841374142)) (right:=powerIntervalFromScaled (17/10:ℚ) (54399255623921,54514841374142)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(27734070530689/5000000000000:ℚ), (55586722232859/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(33059012072581/5000000000000:ℚ), (132963439581/20000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(4480767753819/10000000000000:ℚ), (4497612083177/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(12324082412397/2000000000000:ℚ), (62000952036681/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (12324082412397/2000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell23Weight47Data : MinorBoxPowers := ⟨⟨(1068885437457,1071880858717),(1068885437457,1071880858717)⟩,⟨(1068885437457,1071880858717),(1068885437457,1071880858717)⟩,⟨(54399255623921,54514841374142),(54399255623921,54514841374142)⟩,⟨(1875934041014,1886462926687),(1875934041014,1886462926687)⟩,⟨(185768743117443,185894965467377),(186443041764782,186569879411722)⟩⟩

private theorem minor310Cell23Weight47 (p x y z : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (149033/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (149033/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(17/10 : ℝ)^p) : minorWeight p x y z≤(25387249/2500000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(399/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (149033/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (149033/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(17/10 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell23Weight47First p hp y hy)
  have boundY : minorWeight p (149033/300000 : ℝ) y (17/10 : ℝ)≤minorWeight p (149033/300000 : ℝ) (149033/300000 : ℝ) (17/10 : ℝ) := by
    rw [minorWeight_swap p (149033/300000 : ℝ) y,minorWeight_swap p (149033/300000 : ℝ) (149033/300000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(149033/300000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell23Weight47Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell23Weight47Data) (by decide +kernel) hp
    (RatInterval.point_contains (149033/300000:ℚ)) (RatInterval.point_contains (149033/300000:ℚ)) (RatInterval.point_contains (17/10:ℚ))
  have exactUpper : ((minor310Cell23Weight47Data.range (RatInterval.point (149033/300000:ℚ)) (RatInterval.point (149033/300000:ℚ)) (RatInterval.point (17/10:ℚ))).hi:ℝ)≤
      (((25387249/2500000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private theorem minor310Cell23Weight48First (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (149033/300000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (149033/300000 : ℝ)
  have h2 : (⟨(149033/300000:ℚ), (149033/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (149033/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(149/125:ℚ), (299/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(524/125:ℚ), (1049/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(54399255623921/10000000000000:ℚ), (71622943983733/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (54399255623921,54514841374142)) (right:=powerIntervalFromScaled (23/10:ℚ) (142769438858146,143245887967466)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(54399255623921/10000000000000:ℚ), (35811471991867/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(64843912703713/10000000000000:ℚ), (42830520502273/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(1068885437457/10000000000000:ℚ), (1071880858717/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (149033/300000:ℚ) (1068885437457,1071880858717)) (right:=powerIntervalFromScaled (149033/300000:ℚ) (1068885437457,1071880858717)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(4480767753819/10000000000000:ℚ), (4497612083177/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(7543287577567/1250000000000:ℚ), (166841314255273/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (7543287577567/1250000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell23Weight48Second (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((149033/300000 : ℝ)^p+(0 : ℝ)^p) (17/10 : ℝ)≤0 := by
  let v0 : ℝ := (149033/300000 : ℝ)
  have h0 : (⟨(149033/300000:ℚ), (149033/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (149033/300000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (17/10 : ℝ)
  have h4 : (⟨(17/10:ℚ), (17/10:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17/10:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(149/125:ℚ), (299/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(524/125:ℚ), (1049/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(1068885437457/10000000000000:ℚ), (1071880858717/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (149033/300000:ℚ) (1068885437457,1071880858717)) (right:=powerIntervalFromScaled (149033/300000:ℚ) (1068885437457,1071880858717)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(1068885437457/10000000000000:ℚ), (1071880858719/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(159263930181/1250000000000:ℚ), (320492376757/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(54399255623921/10000000000000:ℚ), (27257420687071/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (54399255623921,54514841374142)) (right:=powerIntervalFromScaled (17/10:ℚ) (54399255623921,54514841374142)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(57010419893869/2500000000000:ℚ), (2287442744059/100000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-56867540741113/2500000000000:ℚ), (-7086240939639/312500000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-7086240939639/312500000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell23Weight48Data : MinorBoxPowers := ⟨⟨(1068885437457,1071880858717),(1068885437457,1071880858717)⟩,⟨(54399255623921,54514841374142),(54399255623921,54514841374142)⟩,⟨(0,2),(0,2)⟩,⟨(8170068392922,8175592783737),(8170068392922,8175592783737)⟩,⟨(179883302904062,180004179201224),(180532421047864,180653884800909)⟩⟩

private theorem minor310Cell23Weight48 (p x y z : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (149033/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (149033/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(28405891/625000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(399/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (149033/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell23Weight48First p hp y hy)
  have boundY : minorWeight p (149033/300000 : ℝ) y (0 : ℝ)≤minorWeight p (149033/300000 : ℝ) (17/10 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (149033/300000 : ℝ) y,minorWeight_swap p (149033/300000 : ℝ) (17/10 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(17/10 : ℝ)) (by norm_num : 0≤(149033/300000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell23Weight48Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell23Weight48Data) (by decide +kernel) hp
    (RatInterval.point_contains (149033/300000:ℚ)) (RatInterval.point_contains (17/10:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell23Weight48Data.range (RatInterval.point (149033/300000:ℚ)) (RatInterval.point (17/10:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((28405891/625000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell23Weight49Corner0 : MinorBoxPowers := ⟨⟨(3161218623019,3165778286582),(3161218623019,3165778286582)⟩,⟨(3161218623019,3165778286582),(3161218623019,3165778286582)⟩,⟨(49147109170957,49245269279725),(49147109170957,49245269279725)⟩,⟨(4223508321189,4235700875872),(4223508321189,4235700875872)⟩,⟨(179890990303052,180011873554172),(180478211458058,180599626130284)⟩⟩
private theorem minor310Cell23Weight49Corner0Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (116930151/5000000000 : ℝ)≤minorWeight p (209233/300000 : ℝ) (209233/300000 : ℝ) (494033/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight49Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (209233/300000:ℚ))
    (RatInterval.point_contains (209233/300000:ℚ)) (RatInterval.point_contains (494033/300000:ℚ))
  have h0 : (((116930151/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight49Corner0.range
    (RatInterval.point (209233/300000:ℚ)) (RatInterval.point (209233/300000:ℚ))
    (RatInterval.point (494033/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight49Corner1 : MinorBoxPowers := ⟨⟨(3161218623019,3165778286582),(3161218623019,3165778286582)⟩,⟨(49147109170957,49245269279725),(49147109170957,49245269279725)⟩,⟨(49147109170957,49245269279725),(49147109170957,49245269279725)⟩,⟨(11794817066254,11801352536392),(11794817066254,11801352536392)⟩,⟨(498082736294911,498535447904482),(499747297871792,500201910357665)⟩⟩
private theorem minor310Cell23Weight49Corner1Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (116930151/5000000000 : ℝ)≤minorWeight p (209233/300000 : ℝ) (494033/300000 : ℝ) (494033/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight49Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (209233/300000:ℚ))
    (RatInterval.point_contains (494033/300000:ℚ)) (RatInterval.point_contains (494033/300000:ℚ))
  have h0 : (((116930151/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight49Corner1.range
    (RatInterval.point (209233/300000:ℚ)) (RatInterval.point (494033/300000:ℚ))
    (RatInterval.point (494033/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight49Corner2 : MinorBoxPowers := ⟨⟨(49147109170957,49245269279725),(49147109170957,49245269279725)⟩,⟨(3161218623019,3165778286582),(3161218623019,3165778286582)⟩,⟨(49147109170957,49245269279725),(49147109170957,49245269279725)⟩,⟨(11794817066254,11801352536392),(11794817066254,11801352536392)⟩,⟨(498082736294911,498535447904482),(499747297871792,500201910357665)⟩⟩
private theorem minor310Cell23Weight49Corner2Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (116930151/5000000000 : ℝ)≤minorWeight p (494033/300000 : ℝ) (209233/300000 : ℝ) (494033/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight49Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (494033/300000:ℚ))
    (RatInterval.point_contains (209233/300000:ℚ)) (RatInterval.point_contains (494033/300000:ℚ))
  have h0 : (((116930151/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight49Corner2.range
    (RatInterval.point (494033/300000:ℚ)) (RatInterval.point (209233/300000:ℚ))
    (RatInterval.point (494033/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight49Corner3 : MinorBoxPowers := ⟨⟨(49147109170957,49245269279725),(49147109170957,49245269279725)⟩,⟨(49147109170957,49245269279725),(49147109170957,49245269279725)⟩,⟨(49147109170957,49245269279725),(49147109170957,49245269279725)⟩,⟨(32844082644962,32975410747844),(32844082644962,32975410747844)⟩,⟨(935685033393796,936672762526854),(938839359358683,939831153530394)⟩⟩
private theorem minor310Cell23Weight49Corner3Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (116930151/5000000000 : ℝ)≤minorWeight p (494033/300000 : ℝ) (494033/300000 : ℝ) (494033/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight49Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (494033/300000:ℚ))
    (RatInterval.point_contains (494033/300000:ℚ)) (RatInterval.point_contains (494033/300000:ℚ))
  have h0 : (((116930151/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight49Corner3.range
    (RatInterval.point (494033/300000:ℚ)) (RatInterval.point (494033/300000:ℚ))
    (RatInterval.point (494033/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell23Weight49 (p x y z : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(209233/300000:ℚ), (494033/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(209233/300000:ℚ), (494033/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(209233/300000:ℚ), (494033/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (116930151/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(399/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(209233/300000:ℚ), (494033/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell23Weight49Corner0Sound p hp) (minor310Cell23Weight49Corner1Sound p hp) (minor310Cell23Weight49Corner2Sound p hp) (minor310Cell23Weight49Corner3Sound p hp)


private def minor310Cell23Weight50Corner0 : MinorBoxPowers := ⟨⟨(2360822189720,2365091407226),(2360822189720,2365091407226)⟩,⟨(5619659157812,5623714047672),(5619659157812,5623714047672)⟩,⟨(16282172583643,16292122146737),(16282172583643,16292122146737)⟩,⟨(4695979165704,4707865720696),(4695979165704,4707865720696)⟩,⟨(44594561800625,44610062615301),(44651227968156,44666761665233)⟩⟩
private theorem minor310Cell23Weight50Corner0Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (846982239/10000000000 : ℝ)≤minorWeight p (190967/300000 : ℝ) (167/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight50Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (190967/300000:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((846982239/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight50Corner0.range
    (RatInterval.point (190967/300000:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight50Corner1 : MinorBoxPowers := ⟨⟨(2360822189720,2365091407226),(2360822189720,2365091407226)⟩,⟨(16282172583643,16292122146737),(16282172583643,16292122146737)⟩,⟨(16282172583643,16292122146737),(16282172583643,16292122146737)⟩,⟨(6993827936318,7002196459207),(6993827936318,7002196459207)⟩,⟨(82436742334544,82477176074942),(82532986531528,82573489874936)⟩⟩
private theorem minor310Cell23Weight50Corner1Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (846982239/10000000000 : ℝ)≤minorWeight p (190967/300000 : ℝ) (233/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight50Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (190967/300000:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((846982239/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight50Corner1.range
    (RatInterval.point (190967/300000:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight50Corner2 : MinorBoxPowers := ⟨⟨(10626635620420,10627445014043),(10626635620420,10627445014043)⟩,⟨(5619659157812,5623714047672),(5619659157812,5623714047672)⟩,⟨(16282172583643,16292122146737),(16282172583643,16292122146737)⟩,⟨(8245693284080,8251014549568),(8245693284080,8251014549568)⟩,⟨(73121251857799,73155077307151),(73177428778467,73211293284868)⟩⟩
private theorem minor310Cell23Weight50Corner2Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (846982239/10000000000 : ℝ)≤minorWeight p (305767/300000 : ℝ) (167/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight50Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (305767/300000:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((846982239/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight50Corner2.range
    (RatInterval.point (305767/300000:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight50Corner3 : MinorBoxPowers := ⟨⟨(10626635620420,10627445014043),(10626635620420,10627445014043)⟩,⟨(16282172583643,16292122146737),(16282172583643,16292122146737)⟩,⟨(16282172583643,16292122146737),(16282172583643,16292122146737)⟩,⟨(12272063030568,12280497423347),(12272063030568,12280497423347)⟩,⟨(117958204751913,118025891122140),(118053615610050,118121378929513)⟩⟩
private theorem minor310Cell23Weight50Corner3Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (846982239/10000000000 : ℝ)≤minorWeight p (305767/300000 : ℝ) (233/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight50Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (305767/300000:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((846982239/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight50Corner3.range
    (RatInterval.point (305767/300000:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell23Weight50 (p x y z : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(190967/300000:ℚ), (305767/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (846982239/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(399/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell23Weight50Corner0Sound p hp) (minor310Cell23Weight50Corner1Sound p hp) (minor310Cell23Weight50Corner2Sound p hp) (minor310Cell23Weight50Corner3Sound p hp)


private def minor310Cell23Weight51Corner0 : MinorBoxPowers := ⟨⟨(5619659157812,5623714047672),(5619659157812,5623714047672)⟩,⟨(5619659157812,5623714047672),(5619659157812,5623714047672)⟩,⟨(10626635620420,10627445014043),(10626635620420,10627445014043)⟩,⟨(6496419321579,6505797743927),(6496419321579,6505797743927)⟩,⟨(37419080756827,37430560938887),(37444829277195,37456323348303)⟩⟩
private theorem minor310Cell23Weight51Corner0Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (243681463/2000000000 : ℝ)≤minorWeight p (167/200 : ℝ) (167/200 : ℝ) (305767/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight51Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (167/200:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (305767/300000:ℚ))
  have h0 : (((243681463/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight51Corner0.range
    (RatInterval.point (167/200:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (305767/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight51Corner1 : MinorBoxPowers := ⟨⟨(5619659157812,5623714047672),(5619659157812,5623714047672)⟩,⟨(16282172583643,16292122146737),(16282172583643,16292122146737)⟩,⟨(10626635620420,10627445014043),(10626635620420,10627445014043)⟩,⟨(9675264164100,9676332467721),(9675264164100,9676332467721)⟩,⟨(73121251857799,73155077307151),(73177428778467,73211293284868)⟩⟩
private theorem minor310Cell23Weight51Corner1Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (243681463/2000000000 : ℝ)≤minorWeight p (167/200 : ℝ) (233/200 : ℝ) (305767/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight51Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (167/200:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (305767/300000:ℚ))
  have h0 : (((243681463/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight51Corner1.range
    (RatInterval.point (167/200:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (305767/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight51Corner2 : MinorBoxPowers := ⟨⟨(16282172583643,16292122146737),(16282172583643,16292122146737)⟩,⟨(5619659157812,5623714047672),(5619659157812,5623714047672)⟩,⟨(10626635620420,10627445014043),(10626635620420,10627445014043)⟩,⟨(9675264164100,9676332467721),(9675264164100,9676332467721)⟩,⟨(73121251857799,73155077307151),(73177428778467,73211293284868)⟩⟩
private theorem minor310Cell23Weight51Corner2Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (243681463/2000000000 : ℝ)≤minorWeight p (233/200 : ℝ) (167/200 : ℝ) (305767/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight51Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (233/200:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (305767/300000:ℚ))
  have h0 : (((243681463/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight51Corner2.range
    (RatInterval.point (233/200:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (305767/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight51Corner3 : MinorBoxPowers := ⟨⟨(16282172583643,16292122146737),(16282172583643,16292122146737)⟩,⟨(16282172583643,16292122146737),(16282172583643,16292122146737)⟩,⟨(10626635620420,10627445014043),(10626635620420,10627445014043)⟩,⟨(14391995218918,14409589654131),(14391995218918,14409589654131)⟩,⟨(117958204751913,118025891122140),(118053615610050,118121378929513)⟩⟩
private theorem minor310Cell23Weight51Corner3Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (243681463/2000000000 : ℝ)≤minorWeight p (233/200 : ℝ) (233/200 : ℝ) (305767/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight51Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (233/200:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (305767/300000:ℚ))
  have h0 : (((243681463/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight51Corner3.range
    (RatInterval.point (233/200:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (305767/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell23Weight51 (p x y z : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(190967/300000:ℚ), (305767/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (243681463/2000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(399/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(190967/300000:ℚ), (305767/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell23Weight51Corner0Sound p hp) (minor310Cell23Weight51Corner1Sound p hp) (minor310Cell23Weight51Corner2Sound p hp) (minor310Cell23Weight51Corner3Sound p hp)


private theorem minor310Cell23Weight52First (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (158533/300000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(167/100 : ℝ)^p) (158533/300000 : ℝ) := by
  let v0 : ℝ := (167/100 : ℝ)
  have h0 : (⟨(167/100:ℚ), (167/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (167/100:ℚ)
  let v2 : ℝ := (158533/300000 : ℝ)
  have h2 : (⟨(158533/300000:ℚ), (158533/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (158533/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(149/125:ℚ), (299/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(524/125:ℚ), (1049/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (261120496599/2000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (158533/300000:ℚ) (1302275772537,1305602482995)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(1027876581713/200000000000:ℚ), (6437420145821/1250000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (51393829085650,51499361166568)) (right:=powerIntervalFromScaled (167/100:ℚ) (51393829085650,51499361166568)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(1027876581713/200000000000:ℚ), (52804963649563/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(30630722135047/5000000000000:ℚ), (31577368262439/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(1302275772537/10000000000000:ℚ), (261120496599/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (158533/300000:ℚ) (1302275772537,1305602482995)) (right:=powerIntervalFromScaled (158533/300000:ℚ) (1302275772537,1305602482995)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(218365601539/400000000000:ℚ), (684788502331/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(27891568125723/5000000000000:ℚ), (57695596486403/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (27891568125723/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell23Weight52Second (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((158533/300000 : ℝ)^p+(167/100 : ℝ)^p) (158533/300000 : ℝ) := by
  let v0 : ℝ := (158533/300000 : ℝ)
  have h0 : (⟨(158533/300000:ℚ), (158533/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (158533/300000:ℚ)
  let v2 : ℝ := (167/100 : ℝ)
  have h2 : (⟨(167/100:ℚ), (167/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (167/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(149/125:ℚ), (299/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(524/125:ℚ), (1049/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(1302275772537/10000000000000:ℚ), (261120496599/2000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (158533/300000:ℚ) (1302275772537,1305602482995)) (right:=powerIntervalFromScaled (158533/300000:ℚ) (1302275772537,1305602482995)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(1027876581713/200000000000:ℚ), (6437420145821/1250000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (51393829085650,51499361166568)) (right:=powerIntervalFromScaled (167/100:ℚ) (51393829085650,51499361166568)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(52696104858187/10000000000000:ℚ), (52804963649563/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(31406878495479/5000000000000:ℚ), (31577368262439/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(218365601539/400000000000:ℚ), (684788502331/1250000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(5733544897231/1000000000000:ℚ), (57695596486403/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (5733544897231/1000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell23Weight52Data : MinorBoxPowers := ⟨⟨(1302275772537,1305602482995),(1302275772537,1305602482995)⟩,⟨(1302275772537,1305602482995),(1302275772537,1305602482995)⟩,⟨(51393829085650,51499361166568),(51393829085650,51499361166568)⟩,⟨(2174764467607,2185889687992),(2174764467607,2185889687992)⟩,⟨(171917024273283,172030736041633),(172519898447542,172634149459846)⟩⟩

private theorem minor310Cell23Weight52 (p x y z : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (158533/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (158533/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(167/100 : ℝ)^p) : minorWeight p x y z≤(127147949/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(399/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (158533/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (158533/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(167/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell23Weight52First p hp y hy)
  have boundY : minorWeight p (158533/300000 : ℝ) y (167/100 : ℝ)≤minorWeight p (158533/300000 : ℝ) (158533/300000 : ℝ) (167/100 : ℝ) := by
    rw [minorWeight_swap p (158533/300000 : ℝ) y,minorWeight_swap p (158533/300000 : ℝ) (158533/300000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(158533/300000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell23Weight52Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell23Weight52Data) (by decide +kernel) hp
    (RatInterval.point_contains (158533/300000:ℚ)) (RatInterval.point_contains (158533/300000:ℚ)) (RatInterval.point_contains (167/100:ℚ))
  have exactUpper : ((minor310Cell23Weight52Data.range (RatInterval.point (158533/300000:ℚ)) (RatInterval.point (158533/300000:ℚ)) (RatInterval.point (167/100:ℚ))).hi:ℝ)≤
      (((127147949/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell23Weight53First (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (158533/300000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (158533/300000 : ℝ)
  have h2 : (⟨(158533/300000:ℚ), (158533/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (158533/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(149/125:ℚ), (299/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(524/125:ℚ), (1049/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(1027876581713/200000000000:ℚ), (29860668024253/2000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (51393829085650,51499361166568)) (right:=powerIntervalFromScaled (233/100:ℚ) (148799029931735,149303340121265)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(1027876581713/200000000000:ℚ), (149303340121267/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(30630722135047/5000000000000:ℚ), (44641698696259/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(1302275772537/10000000000000:ℚ), (261120496599/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (158533/300000:ℚ) (1302275772537,1305602482995)) (right:=powerIntervalFromScaled (158533/300000:ℚ) (1302275772537,1305602482995)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(218365601539/400000000000:ℚ), (684788502331/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(27891568125723/5000000000000:ℚ), (173107654746561/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (27891568125723/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell23Weight53Second (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((158533/300000 : ℝ)^p+(0 : ℝ)^p) (167/100 : ℝ)≤0 := by
  let v0 : ℝ := (158533/300000 : ℝ)
  have h0 : (⟨(158533/300000:ℚ), (158533/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (158533/300000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (167/100 : ℝ)
  have h4 : (⟨(167/100:ℚ), (167/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (167/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(149/125:ℚ), (299/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(524/125:ℚ), (1049/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(1302275772537/10000000000000:ℚ), (261120496599/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (158533/300000:ℚ) (1302275772537,1305602482995)) (right:=powerIntervalFromScaled (158533/300000:ℚ) (1302275772537,1305602482995)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(1302275772537/10000000000000:ℚ), (1305602482997/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(48509772527/312500000000:ℚ), (312300113933/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(1027876581713/200000000000:ℚ), (6437420145821/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (51393829085650,51499361166568)) (right:=powerIntervalFromScaled (167/100:ℚ) (51393829085650,51499361166568)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(53860732881761/2500000000000:ℚ), (5402282986373/250000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-26817375841757/1250000000000:ℚ), (-213881430957379/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-213881430957379/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell23Weight53Data : MinorBoxPowers := ⟨⟨(1302275772537,1305602482995),(1302275772537,1305602482995)⟩,⟨(51393829085650,51499361166568),(51393829085650,51499361166568)⟩,⟨(0,2),(0,2)⟩,⟨(8611424807921,8615731461657),(8611424807921,8615731461657)⟩,⟨(164981763200262,165089307507866),(165557032203933,165665085551196)⟩⟩

private theorem minor310Cell23Weight53 (p x y z : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (158533/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (158533/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(522223263/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(399/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (158533/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell23Weight53First p hp y hy)
  have boundY : minorWeight p (158533/300000 : ℝ) y (0 : ℝ)≤minorWeight p (158533/300000 : ℝ) (167/100 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (158533/300000 : ℝ) y,minorWeight_swap p (158533/300000 : ℝ) (167/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(167/100 : ℝ)) (by norm_num : 0≤(158533/300000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell23Weight53Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell23Weight53Data) (by decide +kernel) hp
    (RatInterval.point_contains (158533/300000:ℚ)) (RatInterval.point_contains (167/100:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell23Weight53Data.range (RatInterval.point (158533/300000:ℚ)) (RatInterval.point (167/100:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((522223263/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell23Weight54Corner0 : MinorBoxPowers := ⟨⟨(2533544787117,2537902059148),(2533544787117,2537902059148)⟩,⟨(2533544787117,2537902059148),(2533544787117,2537902059148)⟩,⟨(53732367257177,53845703710449),(53732367257177,53845703710449)⟩,⟨(3578732848564,3591053074147),(3578732848564,3591053074147)⟩,⟨(198479148651506,198617062817017),(199174548234794,199313107649968)⟩⟩
private theorem minor310Cell23Weight54Corner0Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (179553311/10000000000 : ℝ)≤minorWeight p (195233/300000 : ℝ) (195233/300000 : ℝ) (508033/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight54Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (195233/300000:ℚ))
    (RatInterval.point_contains (195233/300000:ℚ)) (RatInterval.point_contains (508033/300000:ℚ))
  have h0 : (((179553311/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight54Corner0.range
    (RatInterval.point (195233/300000:ℚ)) (RatInterval.point (195233/300000:ℚ))
    (RatInterval.point (508033/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight54Corner1 : MinorBoxPowers := ⟨⟨(2533544787117,2537902059148),(2533544787117,2537902059148)⟩,⟨(53732367257177,53845703710449),(53732367257177,53845703710449)⟩,⟨(53732367257177,53845703710449),(53732367257177,53845703710449)⟩,⟨(11228081310414,11232446521756),(11228081310414,11232446521756)⟩,⟨(570851399654837,571388363399190),(572875169285773,573414508383835)⟩⟩
private theorem minor310Cell23Weight54Corner1Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (179553311/10000000000 : ℝ)≤minorWeight p (195233/300000 : ℝ) (508033/300000 : ℝ) (508033/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight54Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (195233/300000:ℚ))
    (RatInterval.point_contains (508033/300000:ℚ)) (RatInterval.point_contains (508033/300000:ℚ))
  have h0 : (((179553311/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight54Corner1.range
    (RatInterval.point (195233/300000:ℚ)) (RatInterval.point (508033/300000:ℚ))
    (RatInterval.point (508033/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight54Corner2 : MinorBoxPowers := ⟨⟨(53732367257177,53845703710449),(53732367257177,53845703710449)⟩,⟨(2533544787117,2537902059148),(2533544787117,2537902059148)⟩,⟨(53732367257177,53845703710449),(53732367257177,53845703710449)⟩,⟨(11228081310414,11232446521756),(11228081310414,11232446521756)⟩,⟨(570851399654837,571388363399190),(572875169285773,573414508383835)⟩⟩
private theorem minor310Cell23Weight54Corner2Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (179553311/10000000000 : ℝ)≤minorWeight p (508033/300000 : ℝ) (195233/300000 : ℝ) (508033/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight54Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (508033/300000:ℚ))
    (RatInterval.point_contains (195233/300000:ℚ)) (RatInterval.point_contains (508033/300000:ℚ))
  have h0 : (((179553311/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight54Corner2.range
    (RatInterval.point (508033/300000:ℚ)) (RatInterval.point (195233/300000:ℚ))
    (RatInterval.point (508033/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight54Corner3 : MinorBoxPowers := ⟨⟨(53732367257177,53845703710449),(53732367257177,53845703710449)⟩,⟨(53732367257177,53845703710449),(53732367257177,53845703710449)⟩,⟨(53732367257177,53845703710449),(53732367257177,53845703710449)⟩,⟨(35106640673439,35254896133042),(35106640673439,35254896133042)⟩,⟨(1087601285862970,1088787459441970),(1091473504525876,1092664803993502)⟩⟩
private theorem minor310Cell23Weight54Corner3Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (179553311/10000000000 : ℝ)≤minorWeight p (508033/300000 : ℝ) (508033/300000 : ℝ) (508033/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight54Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (508033/300000:ℚ))
    (RatInterval.point_contains (508033/300000:ℚ)) (RatInterval.point_contains (508033/300000:ℚ))
  have h0 : (((179553311/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight54Corner3.range
    (RatInterval.point (508033/300000:ℚ)) (RatInterval.point (508033/300000:ℚ))
    (RatInterval.point (508033/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell23Weight54 (p x y z : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(195233/300000:ℚ), (508033/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(195233/300000:ℚ), (508033/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(195233/300000:ℚ), (508033/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (179553311/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(399/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(195233/300000:ℚ), (508033/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell23Weight54Corner0Sound p hp) (minor310Cell23Weight54Corner1Sound p hp) (minor310Cell23Weight54Corner2Sound p hp) (minor310Cell23Weight54Corner3Sound p hp)


private def minor310Cell23Weight55Corner0 : MinorBoxPowers := ⟨⟨(2168890161952,2173042900410),(2168890161952,2173042900410)⟩,⟨(5303335131963,5307546610630),(5303335131963,5307546610630)⟩,⟨(16960840393071,16972073166931),(16960840393071,16972073166931)⟩,⟨(4451738704494,4463804354304),(4451738704494,4463804354304)⟩,⟨(45124140665802,45139949436253),(45185204225809,45201048598651)⟩⟩
private theorem minor310Cell23Weight55Corner0Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (788233751/10000000000 : ℝ)≤minorWeight p (61989/100000 : ℝ) (41/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight55Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (61989/100000:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((788233751/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight55Corner0.range
    (RatInterval.point (61989/100000:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight55Corner1 : MinorBoxPowers := ⟨⟨(2168890161952,2173042900410),(2168890161952,2173042900410)⟩,⟨(16960840393071,16972073166931),(16960840393071,16972073166931)⟩,⟨(16960840393071,16972073166931),(16960840393071,16972073166931)⟩,⟨(6879853314224,6888463985632),(6879853314224,6888463985632)⟩,⟨(87129536200832,87173393593147),(87237954818787,87281892015894)⟩⟩
private theorem minor310Cell23Weight55Corner1Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (788233751/10000000000 : ℝ)≤minorWeight p (61989/100000 : ℝ) (59/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight55Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (61989/100000:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((788233751/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight55Corner1.range
    (RatInterval.point (61989/100000:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight55Corner2 : MinorBoxPowers := ⟨⟨(11191315538875,11192894116345),(11191315538875,11192894116345)⟩,⟨(5303335131963,5307546610630),(5303335131963,5307546610630)⟩,⟨(16960840393071,16972073166931),(16960840393071,16972073166931)⟩,⟨(8226904986626,8232276933514),(8226904986626,8232276933514)⟩,⟨(76670445262624,76706757695108),(76736258063041,76772616978247)⟩⟩
private theorem minor310Cell23Weight55Corner2Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (788233751/10000000000 : ℝ)≤minorWeight p (103589/100000 : ℝ) (41/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight55Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (103589/100000:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((788233751/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight55Corner2.range
    (RatInterval.point (103589/100000:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight55Corner3 : MinorBoxPowers := ⟨⟨(11191315538875,11192894116345),(11191315538875,11192894116345)⟩,⟨(16960840393071,16972073166931),(16960840393071,16972073166931)⟩,⟨(16960840393071,16972073166931),(16960840393071,16972073166931)⟩,⟨(12703904265333,12714110889060),(12703904265333,12714110889060)⟩,⟨(126946759418761,127021771973532),(127060902754411,127136009317592)⟩⟩
private theorem minor310Cell23Weight55Corner3Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (788233751/10000000000 : ℝ)≤minorWeight p (103589/100000 : ℝ) (59/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight55Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (103589/100000:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((788233751/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight55Corner3.range
    (RatInterval.point (103589/100000:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell23Weight55 (p x y z : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(61989/100000:ℚ), (103589/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (788233751/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(399/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell23Weight55Corner0Sound p hp) (minor310Cell23Weight55Corner1Sound p hp) (minor310Cell23Weight55Corner2Sound p hp) (minor310Cell23Weight55Corner3Sound p hp)


private def minor310Cell23Weight56Corner0 : MinorBoxPowers := ⟨⟨(5303335131963,5307546610630),(5303335131963,5307546610630)⟩,⟨(5303335131963,5307546610630),(5303335131963,5307546610630)⟩,⟨(11191315538875,11192894116345),(11191315538875,11192894116345)⟩,⟨(6220749809062,6230633762021),(6220749809062,6230633762021)⟩,⟨(37223102325382,37234476929674),(37251914327041,37263304437956)⟩⟩
private theorem minor310Cell23Weight56Corner0Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (1167073291/10000000000 : ℝ)≤minorWeight p (41/50 : ℝ) (41/50 : ℝ) (103589/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight56Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (41/50:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (103589/100000:ℚ))
  have h0 : (((1167073291/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight56Corner0.range
    (RatInterval.point (41/50:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (103589/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight56Corner1 : MinorBoxPowers := ⟨⟨(5303335131963,5307546610630),(5303335131963,5307546610630)⟩,⟨(16960840393071,16972073166931),(16960840393071,16972073166931)⟩,⟨(11191315538875,11192894116345),(11191315538875,11192894116345)⟩,⟨(9613737245545,9615003900421),(9613737245545,9615003900421)⟩,⟨(76670445262624,76706757695108),(76736258063041,76772616978247)⟩⟩
private theorem minor310Cell23Weight56Corner1Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (1167073291/10000000000 : ℝ)≤minorWeight p (41/50 : ℝ) (59/50 : ℝ) (103589/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight56Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (41/50:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (103589/100000:ℚ))
  have h0 : (((1167073291/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight56Corner1.range
    (RatInterval.point (41/50:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (103589/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight56Corner2 : MinorBoxPowers := ⟨⟨(16960840393071,16972073166931),(16960840393071,16972073166931)⟩,⟨(5303335131963,5307546610630),(5303335131963,5307546610630)⟩,⟨(11191315538875,11192894116345),(11191315538875,11192894116345)⟩,⟨(9613737245545,9615003900421),(9613737245545,9615003900421)⟩,⟨(76670445262624,76706757695108),(76736258063041,76772616978247)⟩⟩
private theorem minor310Cell23Weight56Corner2Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (1167073291/10000000000 : ℝ)≤minorWeight p (59/50 : ℝ) (41/50 : ℝ) (103589/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight56Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (59/50:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (103589/100000:ℚ))
  have h0 : (((1167073291/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight56Corner2.range
    (RatInterval.point (59/50:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (103589/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight56Corner3 : MinorBoxPowers := ⟨⟨(16960840393071,16972073166931),(16960840393071,16972073166931)⟩,⟨(16960840393071,16972073166931),(16960840393071,16972073166931)⟩,⟨(11191315538875,11192894116345),(11191315538875,11192894116345)⟩,⟨(14837704082146,14857363929306),(14837704082146,14857363929306)⟩,⟨(126946759418761,127021771973532),(127060902754411,127136009317592)⟩⟩
private theorem minor310Cell23Weight56Corner3Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (1167073291/10000000000 : ℝ)≤minorWeight p (59/50 : ℝ) (59/50 : ℝ) (103589/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight56Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (59/50:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (103589/100000:ℚ))
  have h0 : (((1167073291/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight56Corner3.range
    (RatInterval.point (59/50:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (103589/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell23Weight56 (p x y z : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(61989/100000:ℚ), (103589/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1167073291/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(399/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(61989/100000:ℚ), (103589/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell23Weight56Corner0Sound p hp) (minor310Cell23Weight56Corner1Sound p hp) (minor310Cell23Weight56Corner2Sound p hp) (minor310Cell23Weight56Corner3Sound p hp)


private theorem minor310Cell23Weight57First (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (56011/100000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(41/25 : ℝ)^p) (56011/100000 : ℝ) := by
  let v0 : ℝ := (41/25 : ℝ)
  have h0 : (⟨(41/25:ℚ), (41/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/25:ℚ)
  let v2 : ℝ := (56011/100000 : ℝ)
  have h2 : (⟨(56011/100000:ℚ), (56011/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (56011/100000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(149/125:ℚ), (299/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(524/125:ℚ), (1049/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (1572130010669/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (56011/100000:ℚ) (1568489267702,1572130010669)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(24252223802501/5000000000000:ℚ), (24300261250603/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (48504447605002,48600522501206)) (right:=powerIntervalFromScaled (41/25:ℚ) (48504447605002,48600522501206)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(24252223802501/5000000000000:ℚ), (80276244019/16000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(28908650772581/5000000000000:ℚ), (60006492404203/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(784244633851/5000000000000:ℚ), (1572130010669/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (56011/100000:ℚ) (1568489267702,1572130010669)) (right:=powerIntervalFromScaled (56011/100000:ℚ) (1568489267702,1572130010669)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(3287553505103/5000000000000:ℚ), (206145547649/312500000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(25610322010197/5000000000000:ℚ), (53431385393997/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (25610322010197/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell23Weight57Second (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((56011/100000 : ℝ)^p+(41/25 : ℝ)^p) (56011/100000 : ℝ) := by
  let v0 : ℝ := (56011/100000 : ℝ)
  have h0 : (⟨(56011/100000:ℚ), (56011/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (56011/100000:ℚ)
  let v2 : ℝ := (41/25 : ℝ)
  have h2 : (⟨(41/25:ℚ), (41/25:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/25:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(149/125:ℚ), (299/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(524/125:ℚ), (1049/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(784244633851/5000000000000:ℚ), (1572130010669/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (56011/100000:ℚ) (1568489267702,1572130010669)) (right:=powerIntervalFromScaled (56011/100000:ℚ) (1568489267702,1572130010669)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(24252223802501/5000000000000:ℚ), (24300261250603/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (48504447605002,48600522501206)) (right:=powerIntervalFromScaled (41/25:ℚ) (48504447605002,48600522501206)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(195597409659/39062500000:ℚ), (80276244019/16000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(59686940752263/10000000000000:ℚ), (60006492404203/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(3287553505103/5000000000000:ℚ), (206145547649/312500000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(10618056645499/2000000000000:ℚ), (53431385393997/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (10618056645499/2000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell23Weight57Data : MinorBoxPowers := ⟨⟨(1568489267702,1572130010669),(1568489267702,1572130010669)⟩,⟨(1568489267702,1572130010669),(1568489267702,1572130010669)⟩,⟨(48504447605002,48600522501206),(48504447605002,48600522501206)⟩,⟨(2499595861360,2511213343282),(2499595861360,2511213343282)⟩,⟨(159450572422250,159553246390689),(159989221111927,160092367435237)⟩⟩

private theorem minor310Cell23Weight57 (p x y z : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (56011/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (56011/100000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(41/25 : ℝ)^p) : minorWeight p x y z≤(157491649/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(399/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (56011/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (56011/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(41/25 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell23Weight57First p hp y hy)
  have boundY : minorWeight p (56011/100000 : ℝ) y (41/25 : ℝ)≤minorWeight p (56011/100000 : ℝ) (56011/100000 : ℝ) (41/25 : ℝ) := by
    rw [minorWeight_swap p (56011/100000 : ℝ) y,minorWeight_swap p (56011/100000 : ℝ) (56011/100000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(56011/100000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell23Weight57Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell23Weight57Data) (by decide +kernel) hp
    (RatInterval.point_contains (56011/100000:ℚ)) (RatInterval.point_contains (56011/100000:ℚ)) (RatInterval.point_contains (41/25:ℚ))
  have exactUpper : ((minor310Cell23Weight57Data.range (RatInterval.point (56011/100000:ℚ)) (RatInterval.point (56011/100000:ℚ)) (RatInterval.point (41/25:ℚ))).hi:ℝ)≤
      (((157491649/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell23Weight58First (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (56011/100000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (56011/100000 : ℝ)
  have h2 : (⟨(56011/100000:ℚ), (56011/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (56011/100000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(149/125:ℚ), (299/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(524/125:ℚ), (1049/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(24252223802501/5000000000000:ℚ), (155534508628323/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (48504447605002,48600522501206)) (right:=powerIntervalFromScaled (59/25:ℚ) (155001218931388,155534508628323)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(24252223802501/5000000000000:ℚ), (6221380345133/400000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(28908650772581/5000000000000:ℚ), (186019272319477/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(784244633851/5000000000000:ℚ), (1572130010669/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (56011/100000:ℚ) (1568489267702,1572130010669)) (right:=powerIntervalFromScaled (56011/100000:ℚ) (1568489267702,1572130010669)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(3287553505103/5000000000000:ℚ), (206145547649/312500000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(25610322010197/5000000000000:ℚ), (179444165309271/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (25610322010197/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell23Weight58Second (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((56011/100000 : ℝ)^p+(0 : ℝ)^p) (41/25 : ℝ)≤0 := by
  let v0 : ℝ := (56011/100000 : ℝ)
  have h0 : (⟨(56011/100000:ℚ), (56011/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (56011/100000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (41/25 : ℝ)
  have h4 : (⟨(41/25:ℚ), (41/25:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/25:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(149/125:ℚ), (299/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(524/125:ℚ), (1049/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(784244633851/5000000000000:ℚ), (1572130010669/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (56011/100000:ℚ) (1568489267702,1572130010669)) (right:=powerIntervalFromScaled (56011/100000:ℚ) (1568489267702,1572130010669)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(784244633851/5000000000000:ℚ), (1572130010671/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(18696392071/100000000000:ℚ), (1880267492763/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(24252223802501/5000000000000:ℚ), (24300261250603/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (48504447605002,48600522501206)) (right:=powerIntervalFromScaled (41/25:ℚ) (48504447605002,48600522501206)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(25416330545021/1250000000000:ℚ), (203927792415061/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-202058153207961/10000000000000:ℚ), (-40290075373481/2000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-40290075373481/2000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell23Weight58Data : MinorBoxPowers := ⟨⟨(1568489267702,1572130010669),(1568489267702,1572130010669)⟩,⟨(48504447605002,48600522501206),(48504447605002,48600522501206)⟩,⟨(0,2),(0,2)⟩,⟨(9034167547708,9037237006254),(9034167547708,9037237006254)⟩,⟨(151367359960473,151462997221213),(151876141577018,151972218842088)⟩⟩

private theorem minor310Cell23Weight58 (p x y z : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (56011/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (56011/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(59704001/1000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(399/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (56011/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell23Weight58First p hp y hy)
  have boundY : minorWeight p (56011/100000 : ℝ) y (0 : ℝ)≤minorWeight p (56011/100000 : ℝ) (41/25 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (56011/100000 : ℝ) y,minorWeight_swap p (56011/100000 : ℝ) (41/25 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(41/25 : ℝ)) (by norm_num : 0≤(56011/100000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell23Weight58Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell23Weight58Data) (by decide +kernel) hp
    (RatInterval.point_contains (56011/100000:ℚ)) (RatInterval.point_contains (41/25:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell23Weight58Data.range (RatInterval.point (56011/100000:ℚ)) (RatInterval.point (41/25:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((59704001/1000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell23Weight59Corner0 : MinorBoxPowers := ⟨⟨(1997316157148,2001346799877),(1997316157148,2001346799877)⟩,⟨(1997316157148,2001346799877),(1997316157148,2001346799877)⟩,⟨(58603133106680,58733129506852),(58603133106680,58733129506852)⟩,⟨(2995225547077,3007326651390),(2995225547077,3007326651390)⟩,⟨(220581535129685,220740225001865),(221402721549817,221562193582122)⟩⟩
private theorem minor310Cell23Weight59Corner0Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (135186671/10000000000 : ℝ)≤minorWeight p (60411/100000 : ℝ) (60411/100000 : ℝ) (174011/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight59Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (60411/100000:ℚ))
    (RatInterval.point_contains (60411/100000:ℚ)) (RatInterval.point_contains (174011/100000:ℚ))
  have h0 : (((135186671/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight59Corner0.range
    (RatInterval.point (60411/100000:ℚ)) (RatInterval.point (60411/100000:ℚ))
    (RatInterval.point (174011/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight59Corner1 : MinorBoxPowers := ⟨⟨(1997316157148,2001346799877),(1997316157148,2001346799877)⟩,⟨(58603133106680,58733129506852),(58603133106680,58733129506852)⟩,⟨(58603133106680,58733129506852),(58603133106680,58733129506852)⟩,⟨(10613478177779,10615598935031),(10613478177779,10615598935031)⟩,⟨(653725231559472,654360769263051),(656169341174590,656807824761362)⟩⟩
private theorem minor310Cell23Weight59Corner1Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (135186671/10000000000 : ℝ)≤minorWeight p (60411/100000 : ℝ) (174011/100000 : ℝ) (174011/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight59Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (60411/100000:ℚ))
    (RatInterval.point_contains (174011/100000:ℚ)) (RatInterval.point_contains (174011/100000:ℚ))
  have h0 : (((135186671/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight59Corner1.range
    (RatInterval.point (60411/100000:ℚ)) (RatInterval.point (174011/100000:ℚ))
    (RatInterval.point (174011/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight59Corner2 : MinorBoxPowers := ⟨⟨(58603133106680,58733129506852),(58603133106680,58733129506852)⟩,⟨(1997316157148,2001346799877),(1997316157148,2001346799877)⟩,⟨(58603133106680,58733129506852),(58603133106680,58733129506852)⟩,⟨(10613478177779,10615598935031),(10613478177779,10615598935031)⟩,⟨(653725231559472,654360769263051),(656169341174590,656807824761362)⟩⟩
private theorem minor310Cell23Weight59Corner2Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (135186671/10000000000 : ℝ)≤minorWeight p (174011/100000 : ℝ) (60411/100000 : ℝ) (174011/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight59Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (174011/100000:ℚ))
    (RatInterval.point_contains (60411/100000:ℚ)) (RatInterval.point_contains (174011/100000:ℚ))
  have h0 : (((135186671/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight59Corner2.range
    (RatInterval.point (174011/100000:ℚ)) (RatInterval.point (60411/100000:ℚ))
    (RatInterval.point (174011/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell23Weight59Corner3 : MinorBoxPowers := ⟨⟨(58603133106680,58733129506852),(58603133106680,58733129506852)⟩,⟨(58603133106680,58733129506852),(58603133106680,58733129506852)⟩,⟨(58603133106680,58733129506852),(58603133106680,58733129506852)⟩,⟨(37457161156142,37623524164760),(37457161156142,37623524164760)⟩,⟨(1259022235131733,1260438249206125),(1263736528873628,1265158944252404)⟩⟩
private theorem minor310Cell23Weight59Corner3Sound (p : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p) :
    (135186671/10000000000 : ℝ)≤minorWeight p (174011/100000 : ℝ) (174011/100000 : ℝ) (174011/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell23Weight59Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (174011/100000:ℚ))
    (RatInterval.point_contains (174011/100000:ℚ)) (RatInterval.point_contains (174011/100000:ℚ))
  have h0 : (((135186671/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell23Weight59Corner3.range
    (RatInterval.point (174011/100000:ℚ)) (RatInterval.point (174011/100000:ℚ))
    (RatInterval.point (174011/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell23Weight59 (p x y z : ℝ) (hp : (⟨(399/125:ℚ), (799/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(60411/100000:ℚ), (174011/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(60411/100000:ℚ), (174011/100000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(60411/100000:ℚ), (174011/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (135186671/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(399/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(60411/100000:ℚ), (174011/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell23Weight59Corner0Sound p hp) (minor310Cell23Weight59Corner1Sound p hp) (minor310Cell23Weight59Corner2Sound p hp) (minor310Cell23Weight59Corner3Sound p hp)


end HlawkaSchatten.MiddlePrimal

end

theorem solution : (∀ (p x y z : ℝ) (hp : (((399/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((799/250 : ℚ) : ℝ)))
    (hx : (((240967/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((255767/300000 : ℚ) : ℝ))) (hy : (((197/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((203/200 : ℚ) : ℝ))) (hz : (((197/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((203/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (392058863/2500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((399/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((799/250 : ℚ) : ℝ)))
    (hx : (((197/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((203/200 : ℚ) : ℝ))) (hy : (((197/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((203/200 : ℚ) : ℝ))) (hz : (((240967/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((255767/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (121326401/625000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((399/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((799/250 : ℚ) : ℝ)))
    (hx : (((39733/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((63533/300000 : ℚ) : ℝ))) (hy : (((39733/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((63533/300000 : ℚ) : ℝ))) (hz : (((197/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((203/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(197/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(6401909/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((399/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((799/250 : ℚ) : ℝ)))
    (hx : (((39733/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((63533/300000 : ℚ) : ℝ))) (hy : (((197/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((203/100 : ℚ) : ℝ))) (hz : (((39733/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((63533/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(39733/300000 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(91479497/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((399/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((799/250 : ℚ) : ℝ)))
    (hx : (((335233/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((368033/300000 : ℚ) : ℝ))) (hy : (((335233/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((368033/300000 : ℚ) : ℝ))) (hz : (((335233/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((368033/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (847301247/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((399/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((799/250 : ℚ) : ℝ)))
    (hx : (((235967/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((260767/300000 : ℚ) : ℝ))) (hy : (((97/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((103/100 : ℚ) : ℝ))) (hz : (((97/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((103/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (297899877/2000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((399/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((799/250 : ℚ) : ℝ)))
    (hx : (((97/100 : ℚ) : ℝ) ≤ x ∧ x ≤ ((103/100 : ℚ) : ℝ))) (hy : (((97/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((103/100 : ℚ) : ℝ))) (hz : (((235967/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((260767/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (57718251/312500000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((399/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((799/250 : ℚ) : ℝ)))
    (hx : (((30233/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((73033/300000 : ℚ) : ℝ))) (hy : (((30233/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((73033/300000 : ℚ) : ℝ))) (hz : (((97/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((103/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(97/50 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(604781/625000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((399/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((799/250 : ℚ) : ℝ)))
    (hx : (((30233/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((73033/300000 : ℚ) : ℝ))) (hy : (((97/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((103/50 : ℚ) : ℝ))) (hz : (((30233/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((73033/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(30233/300000 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(11510607/1000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((399/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((799/250 : ℚ) : ℝ)))
    (hx : (((321233/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((382033/300000 : ℚ) : ℝ))) (hy : (((321233/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((382033/300000 : ℚ) : ℝ))) (hz : (((321233/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((382033/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (757296207/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((399/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((799/250 : ℚ) : ℝ)))
    (hx : (((76989/100000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((88589/100000 : ℚ) : ℝ))) (hy : (((191/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((209/200 : ℚ) : ℝ))) (hz : (((191/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((209/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (176381483/1250000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((399/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((799/250 : ℚ) : ℝ)))
    (hx : (((191/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((209/200 : ℚ) : ℝ))) (hy : (((191/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((209/200 : ℚ) : ℝ))) (hz : (((76989/100000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((88589/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (54958193/312500000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((399/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((799/250 : ℚ) : ℝ)))
    (hx : (((6911/100000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((27511/100000 : ℚ) : ℝ))) (hy : (((6911/100000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((27511/100000 : ℚ) : ℝ))) (hz : (((191/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((209/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(191/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(112407/80000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((399/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((799/250 : ℚ) : ℝ)))
    (hx : (((6911/100000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((27511/100000 : ℚ) : ℝ))) (hy : (((191/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((209/100 : ℚ) : ℝ))) (hz : (((6911/100000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((27511/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(6911/100000 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(70998959/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((399/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((799/250 : ℚ) : ℝ)))
    (hx : (((102411/100000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((132011/100000 : ℚ) : ℝ))) (hy : (((102411/100000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((132011/100000 : ℚ) : ℝ))) (hz : (((102411/100000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((132011/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (679593549/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((399/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((799/250 : ℚ) : ℝ)))
    (hx : (((225967/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((270767/300000 : ℚ) : ℝ))) (hy : (((47/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((53/50 : ℚ) : ℝ))) (hz : (((47/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((53/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (26669329/200000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((399/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((799/250 : ℚ) : ℝ)))
    (hx : (((47/50 : ℚ) : ℝ) ≤ x ∧ x ≤ ((53/50 : ℚ) : ℝ))) (hy : (((47/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((53/50 : ℚ) : ℝ))) (hz : (((225967/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((270767/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1675805713/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((399/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((799/250 : ℚ) : ℝ)))
    (hx : (((11233/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((92033/300000 : ℚ) : ℝ))) (hy : (((11233/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((92033/300000 : ℚ) : ℝ))) (hz : (((47/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((53/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(47/25 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(2471547/1250000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((399/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((799/250 : ℚ) : ℝ)))
    (hx : (((11233/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((92033/300000 : ℚ) : ℝ))) (hy : (((47/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((53/25 : ℚ) : ℝ))) (hz : (((11233/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((92033/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(11233/300000 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(86249499/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((399/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((799/250 : ℚ) : ℝ)))
    (hx : (((293233/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((410033/300000 : ℚ) : ℝ))) (hy : (((293233/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((410033/300000 : ℚ) : ℝ))) (hz : (((293233/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((410033/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (19130057/312500000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((399/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((799/250 : ℚ) : ℝ)))
    (hx : (((220967/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((275767/300000 : ℚ) : ℝ))) (hy : (((37/40 : ℚ) : ℝ) ≤ y ∧ y ≤ ((43/40 : ℚ) : ℝ))) (hz : (((37/40 : ℚ) : ℝ) ≤ z ∧ z ≤ ((43/40 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (78577431/625000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((399/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((799/250 : ℚ) : ℝ)))
    (hx : (((37/40 : ℚ) : ℝ) ≤ x ∧ x ≤ ((43/40 : ℚ) : ℝ))) (hy : (((37/40 : ℚ) : ℝ) ≤ y ∧ y ≤ ((43/40 : ℚ) : ℝ))) (hz : (((220967/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((275767/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (399500917/2500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((399/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((799/250 : ℚ) : ℝ)))
    (hx : (((1733/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((101533/300000 : ℚ) : ℝ))) (hy : (((1733/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((101533/300000 : ℚ) : ℝ))) (hz : (((37/20 : ℚ) : ℝ) ≤ z ∧ z ≤ ((43/20 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(37/20 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(27128407/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((399/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((799/250 : ℚ) : ℝ)))
    (hx : (((1733/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((101533/300000 : ℚ) : ℝ))) (hy : (((37/20 : ℚ) : ℝ) ≤ y ∧ y ≤ ((43/20 : ℚ) : ℝ))) (hz : (((1733/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((101533/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(1733/300000 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(206989117/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((399/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((799/250 : ℚ) : ℝ)))
    (hx : (((279233/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((424033/300000 : ℚ) : ℝ))) (hy : (((279233/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((424033/300000 : ℚ) : ℝ))) (hz : (((279233/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((424033/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (270528121/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((399/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((799/250 : ℚ) : ℝ)))
    (hx : (((71989/100000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((93589/100000 : ℚ) : ℝ))) (hy : (((91/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((109/100 : ℚ) : ℝ))) (hz : (((91/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((109/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1182788279/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((399/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((799/250 : ℚ) : ℝ)))
    (hx : (((91/100 : ℚ) : ℝ) ≤ x ∧ x ≤ ((109/100 : ℚ) : ℝ))) (hy : (((91/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((109/100 : ℚ) : ℝ))) (hz : (((71989/100000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((93589/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (762440583/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((399/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((799/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((37011/100000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((37011/100000 : ℚ) : ℝ))) (hz : (((91/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((109/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(91/50 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(7289927/2000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((399/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((799/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((37011/100000 : ℚ) : ℝ))) (hy : (((91/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((109/50 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((37011/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(122940717/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((399/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((799/250 : ℚ) : ℝ)))
    (hx : (((88411/100000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((146011/100000 : ℚ) : ℝ))) (hy : (((88411/100000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((146011/100000 : ℚ) : ℝ))) (hz : (((88411/100000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((146011/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (465237367/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((399/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((799/250 : ℚ) : ℝ)))
    (hx : (((210967/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((285767/300000 : ℚ) : ℝ))) (hy : (((179/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((221/200 : ℚ) : ℝ))) (hz : (((179/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((221/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (222092013/2000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((399/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((799/250 : ℚ) : ℝ)))
    (hx : (((179/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((221/200 : ℚ) : ℝ))) (hy : (((179/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((221/200 : ℚ) : ℝ))) (hz : (((210967/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((285767/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1456095823/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((399/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((799/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((120533/300000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((120533/300000 : ℚ) : ℝ))) (hz : (((179/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((221/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(179/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(12027963/2500000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((399/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((799/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((120533/300000 : ℚ) : ℝ))) (hy : (((179/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((221/100 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((120533/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(57922957/2000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((399/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((799/250 : ℚ) : ℝ)))
    (hx : (((251233/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((452033/300000 : ℚ) : ℝ))) (hy : (((251233/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((452033/300000 : ℚ) : ℝ))) (hz : (((251233/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((452033/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (396675577/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((399/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((799/250 : ℚ) : ℝ)))
    (hx : (((205967/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((290767/300000 : ℚ) : ℝ))) (hy : (((22/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((28/25 : ℚ) : ℝ))) (hz : (((22/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((28/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (260132657/2500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((399/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((799/250 : ℚ) : ℝ)))
    (hx : (((22/25 : ℚ) : ℝ) ≤ x ∧ x ≤ ((28/25 : ℚ) : ℝ))) (hy : (((22/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((28/25 : ℚ) : ℝ))) (hz : (((205967/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((290767/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (347833637/2500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((399/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((799/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((130033/300000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((130033/300000 : ℚ) : ℝ))) (hz : (((44/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((56/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(44/25 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(62535671/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((399/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((799/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((130033/300000 : ℚ) : ℝ))) (hy : (((44/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((56/25 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((130033/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(338648041/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((399/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((799/250 : ℚ) : ℝ)))
    (hx : (((237233/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((466033/300000 : ℚ) : ℝ))) (hy : (((237233/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((466033/300000 : ℚ) : ℝ))) (hz : (((237233/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((466033/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (167858969/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((399/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((799/250 : ℚ) : ℝ)))
    (hx : (((66989/100000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((98589/100000 : ℚ) : ℝ))) (hy : (((173/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((227/200 : ℚ) : ℝ))) (hz : (((173/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((227/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (973212767/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((399/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((799/250 : ℚ) : ℝ)))
    (hx : (((173/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((227/200 : ℚ) : ℝ))) (hy : (((173/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((227/200 : ℚ) : ℝ))) (hz : (((66989/100000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((98589/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (41572209/312500000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((399/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((799/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((46511/100000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((46511/100000 : ℚ) : ℝ))) (hz : (((173/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((227/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(173/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(80183003/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((399/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((799/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((46511/100000 : ℚ) : ℝ))) (hy : (((173/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((227/100 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((46511/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(196725851/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((399/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((799/250 : ℚ) : ℝ)))
    (hx : (((74411/100000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((160011/100000 : ℚ) : ℝ))) (hy : (((74411/100000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((160011/100000 : ℚ) : ℝ))) (hz : (((74411/100000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((160011/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (17639793/625000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((399/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((799/250 : ℚ) : ℝ)))
    (hx : (((195967/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((300767/300000 : ℚ) : ℝ))) (hy : (((17/20 : ℚ) : ℝ) ≤ y ∧ y ≤ ((23/20 : ℚ) : ℝ))) (hz : (((17/20 : ℚ) : ℝ) ≤ z ∧ z ≤ ((23/20 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (908661849/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((399/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((799/250 : ℚ) : ℝ)))
    (hx : (((17/20 : ℚ) : ℝ) ≤ x ∧ x ≤ ((23/20 : ℚ) : ℝ))) (hy : (((17/20 : ℚ) : ℝ) ≤ y ∧ y ≤ ((23/20 : ℚ) : ℝ))) (hz : (((195967/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((300767/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1272756139/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((399/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((799/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((149033/300000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((149033/300000 : ℚ) : ℝ))) (hz : (((17/10 : ℚ) : ℝ) ≤ z ∧ z ≤ ((23/10 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(17/10 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(25387249/2500000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((399/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((799/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((149033/300000 : ℚ) : ℝ))) (hy : (((17/10 : ℚ) : ℝ) ≤ y ∧ y ≤ ((23/10 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((149033/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(28405891/625000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((399/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((799/250 : ℚ) : ℝ)))
    (hx : (((209233/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((494033/300000 : ℚ) : ℝ))) (hy : (((209233/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((494033/300000 : ℚ) : ℝ))) (hz : (((209233/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((494033/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (116930151/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((399/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((799/250 : ℚ) : ℝ)))
    (hx : (((190967/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((305767/300000 : ℚ) : ℝ))) (hy : (((167/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((233/200 : ℚ) : ℝ))) (hz : (((167/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((233/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (846982239/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((399/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((799/250 : ℚ) : ℝ)))
    (hx : (((167/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((233/200 : ℚ) : ℝ))) (hy : (((167/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((233/200 : ℚ) : ℝ))) (hz : (((190967/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((305767/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (243681463/2000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((399/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((799/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((158533/300000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((158533/300000 : ℚ) : ℝ))) (hz : (((167/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((233/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(167/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(127147949/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((399/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((799/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((158533/300000 : ℚ) : ℝ))) (hy : (((167/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((233/100 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((158533/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(522223263/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((399/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((799/250 : ℚ) : ℝ)))
    (hx : (((195233/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((508033/300000 : ℚ) : ℝ))) (hy : (((195233/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((508033/300000 : ℚ) : ℝ))) (hz : (((195233/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((508033/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (179553311/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((399/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((799/250 : ℚ) : ℝ)))
    (hx : (((61989/100000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((103589/100000 : ℚ) : ℝ))) (hy : (((41/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((59/50 : ℚ) : ℝ))) (hz : (((41/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((59/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (788233751/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((399/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((799/250 : ℚ) : ℝ)))
    (hx : (((41/50 : ℚ) : ℝ) ≤ x ∧ x ≤ ((59/50 : ℚ) : ℝ))) (hy : (((41/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((59/50 : ℚ) : ℝ))) (hz : (((61989/100000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((103589/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1167073291/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((399/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((799/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((56011/100000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((56011/100000 : ℚ) : ℝ))) (hz : (((41/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((59/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(41/25 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(157491649/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((399/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((799/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((56011/100000 : ℚ) : ℝ))) (hy : (((41/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((59/25 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((56011/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(59704001/1000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((399/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((799/250 : ℚ) : ℝ)))
    (hx : (((60411/100000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((174011/100000 : ℚ) : ℝ))) (hy : (((60411/100000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((174011/100000 : ℚ) : ℝ))) (hz : (((60411/100000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((174011/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (135186671/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) := by
  exact ⟨HlawkaSchatten.MiddlePrimal.minor310Cell23Weight0,
    HlawkaSchatten.MiddlePrimal.minor310Cell23Weight1,
    HlawkaSchatten.MiddlePrimal.minor310Cell23Weight2,
    HlawkaSchatten.MiddlePrimal.minor310Cell23Weight3,
    HlawkaSchatten.MiddlePrimal.minor310Cell23Weight4,
    HlawkaSchatten.MiddlePrimal.minor310Cell23Weight5,
    HlawkaSchatten.MiddlePrimal.minor310Cell23Weight6,
    HlawkaSchatten.MiddlePrimal.minor310Cell23Weight7,
    HlawkaSchatten.MiddlePrimal.minor310Cell23Weight8,
    HlawkaSchatten.MiddlePrimal.minor310Cell23Weight9,
    HlawkaSchatten.MiddlePrimal.minor310Cell23Weight10,
    HlawkaSchatten.MiddlePrimal.minor310Cell23Weight11,
    HlawkaSchatten.MiddlePrimal.minor310Cell23Weight12,
    HlawkaSchatten.MiddlePrimal.minor310Cell23Weight13,
    HlawkaSchatten.MiddlePrimal.minor310Cell23Weight14,
    HlawkaSchatten.MiddlePrimal.minor310Cell23Weight15,
    HlawkaSchatten.MiddlePrimal.minor310Cell23Weight16,
    HlawkaSchatten.MiddlePrimal.minor310Cell23Weight17,
    HlawkaSchatten.MiddlePrimal.minor310Cell23Weight18,
    HlawkaSchatten.MiddlePrimal.minor310Cell23Weight19,
    HlawkaSchatten.MiddlePrimal.minor310Cell23Weight20,
    HlawkaSchatten.MiddlePrimal.minor310Cell23Weight21,
    HlawkaSchatten.MiddlePrimal.minor310Cell23Weight22,
    HlawkaSchatten.MiddlePrimal.minor310Cell23Weight23,
    HlawkaSchatten.MiddlePrimal.minor310Cell23Weight24,
    HlawkaSchatten.MiddlePrimal.minor310Cell23Weight25,
    HlawkaSchatten.MiddlePrimal.minor310Cell23Weight26,
    HlawkaSchatten.MiddlePrimal.minor310Cell23Weight27,
    HlawkaSchatten.MiddlePrimal.minor310Cell23Weight28,
    HlawkaSchatten.MiddlePrimal.minor310Cell23Weight29,
    HlawkaSchatten.MiddlePrimal.minor310Cell23Weight30,
    HlawkaSchatten.MiddlePrimal.minor310Cell23Weight31,
    HlawkaSchatten.MiddlePrimal.minor310Cell23Weight32,
    HlawkaSchatten.MiddlePrimal.minor310Cell23Weight33,
    HlawkaSchatten.MiddlePrimal.minor310Cell23Weight34,
    HlawkaSchatten.MiddlePrimal.minor310Cell23Weight35,
    HlawkaSchatten.MiddlePrimal.minor310Cell23Weight36,
    HlawkaSchatten.MiddlePrimal.minor310Cell23Weight37,
    HlawkaSchatten.MiddlePrimal.minor310Cell23Weight38,
    HlawkaSchatten.MiddlePrimal.minor310Cell23Weight39,
    HlawkaSchatten.MiddlePrimal.minor310Cell23Weight40,
    HlawkaSchatten.MiddlePrimal.minor310Cell23Weight41,
    HlawkaSchatten.MiddlePrimal.minor310Cell23Weight42,
    HlawkaSchatten.MiddlePrimal.minor310Cell23Weight43,
    HlawkaSchatten.MiddlePrimal.minor310Cell23Weight44,
    HlawkaSchatten.MiddlePrimal.minor310Cell23Weight45,
    HlawkaSchatten.MiddlePrimal.minor310Cell23Weight46,
    HlawkaSchatten.MiddlePrimal.minor310Cell23Weight47,
    HlawkaSchatten.MiddlePrimal.minor310Cell23Weight48,
    HlawkaSchatten.MiddlePrimal.minor310Cell23Weight49,
    HlawkaSchatten.MiddlePrimal.minor310Cell23Weight50,
    HlawkaSchatten.MiddlePrimal.minor310Cell23Weight51,
    HlawkaSchatten.MiddlePrimal.minor310Cell23Weight52,
    HlawkaSchatten.MiddlePrimal.minor310Cell23Weight53,
    HlawkaSchatten.MiddlePrimal.minor310Cell23Weight54,
    HlawkaSchatten.MiddlePrimal.minor310Cell23Weight55,
    HlawkaSchatten.MiddlePrimal.minor310Cell23Weight56,
    HlawkaSchatten.MiddlePrimal.minor310Cell23Weight57,
    HlawkaSchatten.MiddlePrimal.minor310Cell23Weight58,
    HlawkaSchatten.MiddlePrimal.minor310Cell23Weight59⟩

#print axioms solution
