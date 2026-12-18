-- Prove2me | solution 1 for HlawkaSchatten.SchattenSharpness.hlawka_12391_from_two_binary_estimates
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-18T01:11:29.966699+00:00
-- url     : https://prove2.me/submissions/1af7219c-9c20-40d6-83c1-886a0b8b3cc1

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

set_option autoImplicit false
set_option maxHeartbeats 1500000

private theorem bias_amgm {A B c : ℝ} (hA : 0 < A) (hc : c^2 ≤ A*B)
    (x y : ℝ) : 2*c*x*y ≤ A*x^2+B*y^2 := by
  apply le_of_mul_le_mul_left _ hA
  linarith only [sq_nonneg (A*x-c*y), mul_le_mul_of_nonneg_right hc (sq_nonneg y)]

private theorem bias_cost {x y z m : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hm : m = x ∨ m = y ∨ m = z) :
    735.652 ≤ 123.91 * (y/x+z/x+x/y+z/y+x/z+y/z) - 10*z/x - (x+z)/y +
      (2*0.0049095703125*123.91+0.91)*m*(1/x+1/y+1/z) -
      (3*0.0049095703125+2*0.91) := by
  field_simp
  rcases hm with h | h | h <;> rw [h]
  · linarith only [
      mul_le_mul_of_nonneg_left (bias_amgm (A := 126.03668971484375) (B := 113.91)
        (c := 119.820) (by norm_num) (by norm_num) x z) hy.le,
      mul_le_mul_of_nonneg_left (bias_amgm (A := 123.91) (B := 122.91)
        (c := 123.408) (by norm_num) (by norm_num) y z) hx.le,
      mul_le_mul_of_nonneg_left (bias_amgm (A := 123.91) (B := 125.03668971484375)
        (c := 124.472) (by norm_num) (by norm_num) y x) hz.le,
      mul_pos (mul_pos hx hy) hz]
  · linarith only [
      mul_le_mul_of_nonneg_left (bias_amgm (A := 123.91) (B := 113.91)
        (c := 118.804) (by norm_num) (by norm_num) x z) hy.le,
      mul_le_mul_of_nonneg_left (bias_amgm (A := 126.03668971484375) (B := 122.91)
        (c := 124.463) (by norm_num) (by norm_num) y z) hx.le,
      mul_le_mul_of_nonneg_left (bias_amgm (A := 126.03668971484375) (B := 122.91)
        (c := 124.463) (by norm_num) (by norm_num) y x) hz.le,
      mul_pos (mul_pos hx hy) hz]
  · linarith only [
      mul_le_mul_of_nonneg_left (bias_amgm (A := 123.91) (B := 116.03668971484375)
        (c := 119.908) (by norm_num) (by norm_num) x z) hy.le,
      mul_le_mul_of_nonneg_left (bias_amgm (A := 123.91) (B := 125.03668971484375)
        (c := 124.472) (by norm_num) (by norm_num) y z) hx.le,
      mul_le_mul_of_nonneg_left (bias_amgm (A := 123.91) (B := 122.91)
        (c := 123.408) (by norm_num) (by norm_num) y x) hz.le,
      mul_pos (mul_pos hx hy) hz]

set_option autoImplicit false

private theorem bias_reciprocals {x y z : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) : 9 ≤ (x+y+z)*(1/x+1/y+1/z) := by
  have pair {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 2 ≤ a*(1/b)+b*(1/a) := by
    field_simp
    linarith only [sq_nonneg (a-b)]
  have diag {a : ℝ} (ha : 0 < a) : a*(1/a) = 1 := by
    field_simp
  simp only [div_eq_mul_inv, one_mul] at pair diag ⊢
  linarith only [pair hx hy,pair hx hz,pair hy hz,diag hx,diag hy,diag hz]

private theorem bias_gain {x y z m D H u v w : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hm : 0 < m)
    (mx : m ≤ x) (my : m ≤ y) (mz : m ≤ z)
    (hD : 0 ≤ D) (hH : 0.33*(x+y+z) ≤ H)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (uv : H*(113.9*D*(1/x+1/y)) ≤ 735.652*(u+v))
    (uw : H*(113.9*D*(1/x+1/z)) ≤ 735.652*(u+w))
    (vw : H*(113.9*D*(1/y+1/z)) ≤ 735.652*(v+w)) :
    0.91*(m*(1/x+1/y+1/z)-2)*D ≤
      (y/x+z/x)*u + (x/y+z/y)*v + (x/z+y/z)*w := by
  have sum : 0.455*D ≤ u+v+w := by
    have h₁ := mul_le_mul_of_nonneg_right (bias_reciprocals hx hy hz) hD
    have h₂ := mul_le_mul_of_nonneg_right hH
      (show 0 ≤ (1/x+1/y+1/z)*D by positivity)
    simp only [div_eq_mul_inv, one_mul] at h₁ h₂ uv uw vw
    linarith only [uv,uw,vw,h₁,h₂,hD]
  have ax : m/x ≤ 1 := (div_le_one hx).mpr mx
  have ay : m/y ≤ 1 := (div_le_one hy).mpr my
  have az : m/z ≤ 1 := (div_le_one hz).mpr mz
  have coeff {a b c : ℝ} (ma : m ≤ a) (mb : m ≤ b) (mc : m ≤ c)
      (ub : m/b ≤ 1) (uc : m/c ≤ 1) :
      2*(m*(1/a+1/b+1/c)-2) ≤ b/a+c/a := by
    have ha := lt_of_lt_of_le hm ma
    have eb := div_le_div_of_nonneg_right mb ha.le
    have ec := div_le_div_of_nonneg_right mc ha.le
    simp only [div_eq_mul_inv, one_mul] at ub uc eb ec ⊢
    linarith only [ub,uc,eb,ec]
  rcases le_total 0 (m*(1/x+1/y+1/z)-2) with h|h
  · linarith only [mul_le_mul_of_nonneg_left sum h,
      mul_le_mul_of_nonneg_right (coeff mx my mz ay az) hu,
      mul_le_mul_of_nonneg_right (coeff my mx mz ax az) hv,
      mul_le_mul_of_nonneg_right (coeff mz mx my ax ay) hw]
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) h) hD) (by positivity)

set_option autoImplicit false
set_option maxHeartbeats 1800000

private theorem bias_cost_aux {n m u v z e t r c : ℝ}
    (hn : 0 < n) (hc : 0 ≤ c)
    (eqn : n*t = n*u + m*(v-u))
    (cost : z ≤ (1-m/n)*1 + (m/n)*e)
    (yr : t-9-c*(z-1) ≤ r) :
    n*(u-9)+m*(v-u) ≤ n*r+c*m*(e-1) := by
  have div : n*(m/n) = m := mul_div_cancel₀ _ hn.ne'
  have zz : n*(z-1) ≤ m*(e-1) := by
    linarith only [mul_le_mul_of_nonneg_left cost hn.le, div, congrArg (fun x => x*e) div]
  linarith only [mul_le_mul_of_nonneg_left yr hn.le,eqn,mul_le_mul_of_nonneg_left zz hc]

private theorem bias_cost_generic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : E → ℝ)
    (cv : ∀ (x y : E) (t : ℝ), 0 ≤ t → t ≤ 1 →
        Φ ((1-t) • x + t • y) ≤ (1-t)*Φ x + t*Φ y)
    (F G : E →L[ℝ] ℝ) {r c : ℝ} (hc : 0 ≤ c)
    (yr : ∀ y, 10*G y-F y-9-c*(Φ y-1) ≤ r)
    (X A B : E) (hx : Φ X = 1)
    {n m h : ℝ} (hn : 0 < n) (hm : 0 ≤ m) (hle : m ≤ n)
    (hh : 0 ≤ h) (hh' : h ≤ 1) :
    n*(10*G X-F X-9)+
      m*(h*(10*G A-F A)+(1-h)*(10*G B-F B)-(10*G X-F X))
      ≤ n*r+c*m*(h*Φ A+(1-h)*Φ B-1) := by
  let V := (1-h) • B + h • A
  let Y := (1-m/n) • X + (m/n) • V
  apply bias_cost_aux (z := Φ Y) (t := 10*G Y-F Y) hn hc
  · have dv : n*(m/n) = m := mul_div_cancel₀ _ hn.ne'
    simp only [Y,V,map_add,map_smul,smul_eq_mul]
    conv_rhs => rw [← dv]
    ring
  · have hm' : 0 ≤ m/n := div_nonneg hm hn.le
    have upper := cv X V (m/n) hm' ((div_le_one hn).mpr hle)
    rw [hx] at upper
    apply upper.trans
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_left _ hm'
    simpa only [V,add_comm] using cv B A h hh hh'
  · exact yr Y

private theorem bias_probe {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : E → ℝ)
    (cv : ∀ (a b : E) (s : ℝ), 0 ≤ s → s ≤ 1 →
      φ ((1-s) • a + s • b) ≤ (1-s)*φ a+s*φ b)
    (mix : ∀ X Y : E, φ X = 1 → φ Y = 1 →
       (0.41537 : ℝ) * (φ (((1:ℝ)+0.76/512) • X - (0.76/512:ℝ) • Y) +
                        φ (((1:ℝ)+0.76/512) • Y - (0.76/512:ℝ) • X)) +
       (1-(0.41537 : ℝ)) * (φ (((1:ℝ)-1.64/512) • X + (1.64/512:ℝ) • Y) +
                            φ (((1:ℝ)-1.64/512) • Y + (1.64/512:ℝ) • X)) ≤ 2)
    (A B C : E) (pa : φ A = 1) (pb : φ B = 1) (pc : φ C = 1)
    (F G J : E →L[ℝ] ℝ) {x y z m c : ℝ} (hm : 0 < m)
    (mx : m ≤ x) (my : m ≤ y) (mz : m ≤ z) (hc : 0 ≤ c)
    {r s t u v w : ℝ}
    (fg : ∀ X, 10*G X-F X-9-c*(φ X-1) ≤ r)
    (fj : ∀ X, 10*J X-F X-9-c*(φ X-1) ≤ s)
    (gf : ∀ X, 10*F X-G X-9-c*(φ X-1) ≤ t)
    (gj : ∀ X, 10*J X-G X-9-c*(φ X-1) ≤ u)
    (jf : ∀ X, 10*F X-J X-9-c*(φ X-1) ≤ v)
    (jg : ∀ X, 10*G X-J X-9-c*(φ X-1) ≤ w) :
    z*(10*G A-F A-9)+y*(10*J A-F A-9)+z*(10*F B-G B-9)+
    x*(10*J B-G B-9)+y*(10*F C-J C-9)+x*(10*G C-J C-9)+
    0.0049095703125*m*(G A+J A+F B+J B+F C+G C-2*(F A+G B+J C)) ≤
    z*(r+t)+y*(s+v)+x*(u+w) := by
  have step (f g : E →L[ℝ] ℝ) (X Y Z : E) {n k : ℝ} (p : φ X = 1) (mn : m ≤ n)
      (ineq : ∀ D, 10*g D-f D-9-c*(φ D-1) ≤ k) :=
    bias_cost_generic φ cv f g hc ineq X
      (((1:ℝ)+0.76/512) • X - (0.76/512:ℝ) • Y)
      (((1:ℝ)-1.64/512) • X + (1.64/512:ℝ) • Z)
      p (lt_of_lt_of_le hm mn) hm.le mn
      (show 0 ≤ (0.41537 : ℝ) by norm_num) (by norm_num)
  have ab := step F G A B C pa mz fg
  have ac := step F J A C B pa my fj
  have ba := step G F B A C pb mz gf
  have bc := step G J B C A pb mx gj
  have ca := step J F C A B pc my jf
  have cb := step J G C B A pc mx jg
  simp only [map_add,map_sub,map_smul,smul_eq_mul] at ab ac ba bc ca cb
  have cm := mul_nonneg hc hm.le
  linarith only [ab,ac,ba,bc,ca,cb,
    mul_le_mul_of_nonneg_left (mix A B pa pb) cm,
    mul_le_mul_of_nonneg_left (mix A C pa pc) cm,
    mul_le_mul_of_nonneg_left (mix B C pb pc) cm]

set_option autoImplicit false

private theorem bias_rows {x y z m D a b c u v w r s t : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hm : 0 < m)
    (mx : m ≤ x) (my : m ≤ y) (mz : m ≤ z)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hD : D = u+v+w+r+s+t)
    (ha : 123.91*D < a+w+s)
    (hb : 123.91*D < b+u+t)
    (hc : 123.91*D < c+v+r) :
    0.0049095703125*(2*123.91*m*(1/x+1/y+1/z)-3)*D <
    0.0049095703125*m*(2*(a/x+b/y+c/z) - (u/x+v/x+w/y+r/y+s/z+t/z)) := by
  have row {n : ℝ} (hn : 0 < n) (mn : m ≤ n) (A I E : ℝ)
      (hI : 0 ≤ I) (hE : 0 ≤ E) (hA : 123.91*D < A + E) :
      2*123.91*D*(m/n) - (2*E+I) < (m/n)*(2*A-I) := by
    have hup : m/n ≤ 1 := (div_le_one hn).mpr mn
    linarith only [mul_lt_mul_of_pos_left hA (div_pos hm hn),
      mul_le_mul_of_nonneg_right hup (show 0 ≤ 2*E+I by positivity)]
  rw [add_assoc] at ha hb hc
  have ra := row hx mx a (u+v) (w+s) (add_nonneg hu hv) (add_nonneg hw hs) ha
  have rb := row hy my b (w+r) (u+t) (add_nonneg hw hr) (add_nonneg hu ht) hb
  have rc := row hz mz c (s+t) (v+r) (add_nonneg hs ht) (add_nonneg hv hr) hc
  simp only [div_eq_mul_inv, one_mul] at ra rb rc ⊢
  linarith only [ra,rb,rc,hD]

set_option maxHeartbeats 3500000

private theorem bias_arithmetic {x y z m D a b c u v w r s t : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hm : 0 < m)
    (mx : m ≤ x) (my : m ≤ y) (mz : m ≤ z)
    (me : m = x ∨ m = y ∨ m = z)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hD : D = u+v+w+r+s+t)
    (ha : 123.91*D < a+w+s) (hb : 123.91*D < b+u+t) (hc : 123.91*D < c+v+r)
    (gain : 0.91*(m*(1/x+1/y+1/z)-2)*D ≤
      (y/x+z/x)*(a+w+s-123.91*D) + (x/y+z/y)*(b+u+t-123.91*D) +
      (x/z+y/z)*(c+v+r-123.91*D))
    (agg : z*(a/x-10*(u/x))+y*(a/x-10*(v/x))+z*(b/y-10*(w/y))+
            x*(b/y-10*(r/y))+y*(c/z-10*(s/z))+x*(c/z-10*(t/z))+
      0.0049095703125*m*(2*(a/x+b/y+c/z)-(u/x+v/x+w/y+r/y+s/z+t/z))
      ≤ 735.652*D) : False := by
  have pert := bias_rows hx hy hz hm mx my mz hu hv hw hr hs ht hD ha hb hc
  have hu' := mul_le_mul_of_nonneg_right (bias_cost hx hy hz me) hu
  have hv' := mul_le_mul_of_nonneg_right (bias_cost hx hz hy (by tauto : m = x ∨ m = z ∨ m = y)) hv
  have hw' := mul_le_mul_of_nonneg_right (bias_cost hy hx hz (by tauto : m = y ∨ m = x ∨ m = z)) hw
  have hr' := mul_le_mul_of_nonneg_right (bias_cost hy hz hx (by tauto : m = y ∨ m = z ∨ m = x)) hr
  have hs' := mul_le_mul_of_nonneg_right (bias_cost hz hx hy (by tauto : m = z ∨ m = x ∨ m = y)) hs
  have ht' := mul_le_mul_of_nonneg_right (bias_cost hz hy hx (by tauto : m = z ∨ m = y ∨ m = x)) ht
  subst D
  simp only [div_eq_mul_inv,one_mul] at gain agg pert hu' hv' hw' hr' hs' ht'
  linarith only [gain,agg,pert,hu',hv',hw',hr',hs',ht']

private theorem bias_floor {x D a e u : ℝ} (hx : 0 < x) (hd : 0 ≤ D)
    (hd' : e+u ≤ D) (he : 0 ≤ e) (ha : 123.91*D < a+e) :
    113.9*D*(1/x) ≤ a/x-10*(u/x) := by
  have hl : 113.9*D ≤ a-10*u := by linarith only [hd,hd',he,ha]
  simp only [div_eq_mul_inv,one_mul]
  linarith only [mul_le_mul_of_nonneg_right hl (inv_pos.mpr hx).le]

private theorem bias_from_pair {D x y t H a b u v : ℝ}
    (hH : 0 ≤ H)
    (left : 113.9*D*(1/x) ≤ a) (right : 113.9*D*(1/y) ≤ b)
    (hpair : a+b ≤ 735.652*t) (hT : H*t ≤ u+v) :
    H*(113.9*D*(1/x+1/y)) ≤ 735.652*(u+v) := by
  have h : 113.9*D*(1/x+1/y) ≤ 735.652*t := by linarith only [left,right,hpair]
  linarith only [mul_le_mul_of_nonneg_left h hH,hT]

private theorem bias_linear {x y z D a b c p q l m u v w r s t : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hD : D = u+v+w+r+s+t)
    (ha : 123.91*D < a+w+s) (hb : 123.91*D < b+u+t) (hc : 123.91*D < c+v+r)
    (amax : a ≤ 2*x) (bmax : b ≤ 2*y) (cmax : c ≤ 2*z)
    (mx : m ≤ x) (my : m ≤ y) (mz : m ≤ z) (hm : 0 < m) (me : m=x ∨ m=y ∨ m=z)
    (pq : (a/x-10*(u/x))+(b/y-10*(w/y)) ≤ 735.652*p)
    (pl : (a/x-10*(v/x))+(c/z-10*(s/z)) ≤ 735.652*q)
    (ql : (b/y-10*(r/y))+(c/z-10*(t/z)) ≤ 735.652*l)
    (tp : (x+y+z-123.91*D)*p ≤ (a+w+s-123.91*D)+(b+u+t-123.91*D))
    (tq : (x+y+z-123.91*D)*q ≤ (a+w+s-123.91*D)+(c+v+r-123.91*D))
    (tl : (x+y+z-123.91*D)*l ≤ (b+u+t-123.91*D)+(c+v+r-123.91*D))
    (agg : z*(a/x-10*(u/x))+y*(a/x-10*(v/x))+z*(b/y-10*(w/y))+
            x*(b/y-10*(r/y))+y*(c/z-10*(s/z))+x*(c/z-10*(t/z))+
      0.0049095703125*m*(2*(a/x+b/y+c/z)-(u/x+v/x+w/y+r/y+s/z+t/z))
      ≤ 735.652*D) : False := by
  have hd : 0 ≤ D := by linarith only [hD,hu,hv,hw,hr,hs,ht]
  have hh : 0.33*(x+y+z) ≤ x+y+z-123.91*D := by
    linarith only [ha,hb,hc,amax,bmax,cmax,hD,hd]
  have h0 : 0 ≤ x+y+z-123.91*D := by linarith only [hh,hx,hy,hz]
  have ea : 0 ≤ w+s := add_nonneg hw hs
  have eb : 0 ≤ u+t := add_nonneg hu ht
  have ec : 0 ≤ v+r := add_nonneg hv hr
  refine bias_arithmetic hx hy hz hm mx my mz me hu hv hw hr hs ht hD ha hb hc ?_ agg
  refine bias_gain hx hy hz hm mx my mz hd hh (sub_nonneg.mpr ha.le)
    (sub_nonneg.mpr hb.le) (sub_nonneg.mpr hc.le) ?_ ?_ ?_
  · exact bias_from_pair h0
      (bias_floor hx hd (by linarith only [hD,hv,hr,ht]) ea (by simpa only [add_assoc] using ha))
      (bias_floor hy hd (by linarith only [hD,hv,hr,hs]) eb (by simpa only [add_assoc] using hb)) pq tp
  · exact bias_from_pair h0
      (bias_floor hx hd (by linarith only [hD,hu,hr,ht]) ea (by simpa only [add_assoc] using ha))
      (bias_floor hz hd (by linarith only [hD,hu,hw,ht]) ec (by simpa only [add_assoc] using hc)) pl tq
  · exact bias_from_pair h0
      (bias_floor hy hd (by linarith only [hD,hv,hw,hs]) eb (by simpa only [add_assoc] using hb))
      (bias_floor hz hd (by linarith only [hD,hu,hw,hs]) ec (by simpa only [add_assoc] using hc)) ql tl

private theorem bias_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : E) (s : ℝ) (hs : 0 ≤ s) (hu : s ≤ 1) :
    ‖(1-s) • a + s • b‖ ^ (256:ℝ) ≤ (1-s)*‖a‖^(256:ℝ)+s*‖b‖^(256:ℝ) := by
  have hl := sub_nonneg.mpr hu
  have e := norm_add_le ((1-s) • a) (s • b)
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hl,
    abs_of_nonneg hs] at e
  apply (Real.rpow_le_rpow (norm_nonneg _) e (by norm_num : (0:ℝ) ≤ 256)).trans
  exact (convexOn_rpow (by norm_num : (1:ℝ) ≤ 256)).2
    (show ‖a‖ ∈ Set.Ici (0:ℝ) from norm_nonneg _) (show ‖b‖ ∈ Set.Ici (0:ℝ) from norm_nonneg _)
    hl hs (by linarith)

private theorem bias_young {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F G : E →L[ℝ] ℝ) (X : E) :
    10*G X-F X-9-(9/256)*(‖X‖^(256:ℝ)-1) ≤
      (9/(256/255:ℝ))*((‖(10:ℝ) • G-F‖/9)^(256/255:ℝ)-1) := by
  have e : 10*G X-F X ≤ ‖(10:ℝ) • G-F‖*‖X‖ :=
    (le_abs_self _).trans (((10:ℝ) • G-F).le_opNorm _)
  have h : Real.HolderConjugate 256 (256/255) :=
    Real.holderConjugate_iff.mpr (by norm_num)
  have y := Real.young_inequality_of_nonneg (norm_nonneg X)
    (div_nonneg (norm_nonneg ((10:ℝ) • G-F)) (by norm_num : (0:ℝ) ≤ 9)) h
  linarith only [e,y]

theorem solution (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (mix : ∀ X Y : E, ‖X‖ = 1 → ‖Y‖ = 1 →
       (0.41537 : ℝ) * (‖((1:ℝ)+0.76/512) • X - (0.76/512:ℝ) • Y‖^(256:ℝ) +
                        ‖((1:ℝ)+0.76/512) • Y - (0.76/512:ℝ) • X‖^(256:ℝ)) +
       (1-(0.41537 : ℝ)) * (‖((1:ℝ)-1.64/512) • X + (1.64/512:ℝ) • Y‖^(256:ℝ) +
                            ‖((1:ℝ)-1.64/512) • Y + (1.64/512:ℝ) • X‖^(256:ℝ)) ≤ 2)
    (binary : ∀ F G : E →L[ℝ] ℝ, ‖F‖ = 1 → ‖G‖ = 1 →
      (9/(256/255:ℝ))*((‖(10:ℝ) • G-F‖/9)^(256/255:ℝ)-1) +
      (9/(256/255:ℝ))*((‖(10:ℝ) • F-G‖/9)^(256/255:ℝ)-1) ≤
       735.652*(2-‖F+G‖)) (A B C : E) :
    ‖A‖+‖B‖+‖C‖-‖A+B+C‖ ≤
      123.91*((‖A‖+‖B‖-‖A+B‖)+(‖A‖+‖C‖-‖A+C‖)+(‖B‖+‖C‖-‖B+C‖)) := by
  by_cases hA : A = 0
  · simp only [hA,norm_zero,zero_add,sub_self]
    linarith only [norm_add_le B C]
  by_cases hB : B = 0
  · simp only [hB,norm_zero,zero_add,add_zero,sub_self]
    linarith only [norm_add_le A C]
  by_cases hC : C = 0
  · simp only [hC,norm_zero,add_zero,sub_self]
    linarith only [norm_add_le A B]
  have : Nontrivial E := ⟨A,0,hA⟩
  have hx := norm_pos_iff.mpr hA
  have hy := norm_pos_iff.mpr hB
  have hz := norm_pos_iff.mpr hC
  obtain ⟨F,hf,ef⟩ := exists_dual_vector' ℝ (B+C)
  obtain ⟨G,hg,eg⟩ := exists_dual_vector' ℝ (A+C)
  obtain ⟨J,hj,ej⟩ := exists_dual_vector' ℝ (A+B)
  change F (B+C) = ‖B+C‖ at ef
  change G (A+C) = ‖A+C‖ at eg
  change J (A+B) = ‖A+B‖ at ej
  rw [map_add] at ef eg ej
  let d (X : E) (f : E →L[ℝ] ℝ) := ‖X‖-f X
  let D := d A G+d A J+d B F+d B J+d C F+d C G
  let H := ‖A‖+‖B‖+‖C‖-123.91*D
  by_contra! bad
  have fail : ‖A+B+C‖ < H := by
    unfold H D d
    linarith only [bad,ef,eg,ej]
  have ev (f : E →L[ℝ] ℝ) (X : E) : f X ≤ ‖f‖*‖X‖ :=
    (le_abs_self _).trans (f.le_opNorm _)
  have nn (X : E) {f : E →L[ℝ] ℝ} (h : ‖f‖ = 1) : 0 ≤ d X f :=
    sub_nonneg.mpr (by simpa only [h,one_mul] using ev f X)
  have up (X : E) {f : E →L[ℝ] ℝ} (h : ‖f‖ = 1) : d X f ≤ 2*‖X‖ := by
    have l := (abs_le.mp (show |f X| ≤ ‖X‖ by
      simpa only [Real.norm_eq_abs,h,one_mul] using f.le_opNorm X)).1
    unfold d
    linarith only [l]
  have high {f : E →L[ℝ] ℝ} (h : ‖f‖ = 1) :
      123.91*D < d A f+d B f+d C f := by
    have e := ev f (A+B+C)
    rw [h,one_mul,map_add,map_add] at e
    unfold H at fail
    unfold d
    linarith only [fail,e]
  have tot (f g : E →L[ℝ] ℝ) :
      H*(2-‖f+g‖) ≤ (d A f+d B f+d C f-123.91*D)+(d A g+d B g+d C g-123.91*D) := by
    have e : f (A+B+C)+g (A+B+C) ≤ ‖f+g‖*H :=
      (ev (f+g) _).trans (mul_le_mul_of_nonneg_left fail.le (norm_nonneg _))
    rw [map_add,map_add,map_add,map_add] at e
    unfold H at e ⊢
    unfold d
    linarith only [e]
  let m := min ‖A‖ (min ‖B‖ ‖C‖)
  have hm : 0 < m := lt_min hx (lt_min hy hz)
  have mx : m ≤ ‖A‖ := min_le_left _ _
  have my : m ≤ ‖B‖ := (min_le_right _ _).trans (min_le_left _ _)
  have mz : m ≤ ‖C‖ := (min_le_right _ _).trans (min_le_right _ _)
  have me : m=‖A‖ ∨ m=‖B‖ ∨ m=‖C‖ := by
    rcases min_choice ‖A‖ (min ‖B‖ ‖C‖) with l|l
    · exact .inl l
    · exact .inr ((min_choice ‖B‖ ‖C‖).imp (l.trans ·) (l.trans ·))
  let unit (X : E) := ‖X‖⁻¹ • X
  let φ (X : E) := ‖X‖^(256:ℝ)
  have pn {X : E} (p : 0 < ‖X‖) : φ (unit X) = 1 := by
    unfold φ unit
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr p),
      inv_mul_cancel₀ p.ne',Real.one_rpow]
  have pm : ∀ X Y : E, φ X = 1 → φ Y = 1 →
      (0.41537 : ℝ) * (φ (((1:ℝ)+0.76/512) • X - (0.76/512:ℝ) • Y) +
                       φ (((1:ℝ)+0.76/512) • Y - (0.76/512:ℝ) • X)) +
      (1-(0.41537 : ℝ)) * (φ (((1:ℝ)-1.64/512) • X + (1.64/512:ℝ) • Y) +
                           φ (((1:ℝ)-1.64/512) • Y + (1.64/512:ℝ) • X)) ≤ 2 := by
    have normed (X : E) (h : φ X=1) : ‖X‖=1 := by
      apply (Real.rpow_left_inj (norm_nonneg X) zero_le_one (by norm_num : (256:ℝ) ≠ 0)).mp
      rw [Real.one_rpow]
      exact h
    intro X Y p q
    exact mix X Y (normed X p) (normed Y q)
  let R (f g : E →L[ℝ] ℝ) :=
    (9/(256/255:ℝ))*((‖(10:ℝ) • g-f‖/9)^(256/255:ℝ)-1)
  have de (f : E →L[ℝ] ℝ) {X : E} (p : 0 < ‖X‖) :
      f (unit X) = 1 - d X f/‖X‖ := by
    unfold d unit
    rw [map_smul,smul_eq_mul]
    field_simp
    ring
  have low (f g : E →L[ℝ] ℝ) {X : E} (p : 0 < ‖X‖) :
      d X f/‖X‖-10*(d X g/‖X‖) ≤ R f g := by
    have l : 10*g (unit X)-f (unit X)-9-9/256*(φ (unit X)-1) ≤ R f g :=
      bias_young f g (unit X)
    rw [pn p,de f p,de g p] at l
    linarith only [l]
  have edge (f g : E →L[ℝ] ℝ) (p : ‖f‖=1) (q : ‖g‖=1) (X : E) :
      ‖X‖*(R f g+R g f) ≤ 735.652*(d X f+d X g) := by
    have a : f X+g X ≤ ‖f+g‖*‖X‖ := ev (f+g) X
    have b : R f g + R g f ≤ 735.652*(2-‖f+g‖) := binary f g p q
    unfold d
    linarith only [a,mul_le_mul_of_nonneg_left b (norm_nonneg X)]
  refine bias_linear hx hy hz (nn A hg) (nn A hj) (nn B hf) (nn B hj) (nn C hf)
    (nn C hg) (D := D) rfl (high hf) (by linarith only [high hg])
    (by linarith only [high hj]) (up A hf) (up B hg) (up C hj) mx my mz hm me
    (p := 2-‖F+G‖) (q := 2-‖F+J‖) (l := 2-‖G+J‖) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact (add_le_add (low F G hx) (low G F hy)).trans (binary F G hf hg)
  · exact (add_le_add (low F J hx) (low J F hz)).trans (binary F J hf hj)
  · exact (add_le_add (low G J hy) (low J G hz)).trans (binary G J hg hj)
  · change H*_ ≤ _
    linarith only [tot F G]
  · change H*_ ≤ _
    linarith only [tot F J]
  · change H*_ ≤ _
    linarith only [tot G J]
  · have agg := bias_probe φ bias_convex pm (unit A) (unit B) (unit C)
      (pn hx) (pn hy) (pn hz) F G J hm mx my mz (by norm_num : (0:ℝ) ≤ 9/256)
      (r := R F G) (s := R F J) (t := R G F) (u := R G J) (v := R J F) (w := R J G)
      (bias_young F G) (bias_young F J) (bias_young G F)
      (bias_young G J) (bias_young J F) (bias_young J G)
    rw [de G hx,de J hx,de F hy,de J hy,de F hz,de G hz,de F hx,de G hy,de J hz] at agg
    unfold D
    linarith only [agg,edge F G hf hg C,edge F J hf hj B,edge G J hg hj A]
