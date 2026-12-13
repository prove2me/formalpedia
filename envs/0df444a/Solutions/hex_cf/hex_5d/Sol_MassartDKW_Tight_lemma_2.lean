-- Prove2me | solution 1 for MassartDKW.Tight.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T18:14:37.464104+00:00
-- url     : https://prove2.me/submissions/bd5fe4c3-a075-4964-ab98-737c04cfdde6

import Mathlib
import Definitions.hex_78.hex_ee.Def_MassartDKW_Tight_Analytic
set_option autoImplicit false
namespace MassartDKW.P1

noncomputable def f (s : ℝ) : ℝ := Real.log s - s/4 - 1/2 + (4278/10000)/s

lemma hasDeriv_f (s : ℝ) (hs : 0 < s) :
    HasDerivAt f (1/s - 1/4 - (4278/10000)/s^2) s := by
  have h1 := Real.hasDerivAt_log hs.ne'
  have h2 := (hasDerivAt_const s (4278/10000 : ℝ)).div (hasDerivAt_id s) hs.ne'
  have h3 := ((h1.sub ((hasDerivAt_id s).div_const 4)).sub_const (1/2)).add h2
  exact h3.congr_deriv (by simp only [id]; field_simp; ring)

lemma deriv_f_eq (s : ℝ) (hs : 0 < s) :
    1/s - 1/4 - (4278/10000)/s^2 = (-s^2 + 4*s - 4*(4278/10000)) / (4*s^2) := by
  field_simp; ring

lemma f_anti (a : ℝ) (ha : 3.514 ≤ a) : AntitoneOn f (Set.Ici a) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici a)
  · intro x hx; have : 0 < x := by have := hx; simp at this; linarith
    exact (hasDeriv_f x this).continuousAt.continuousWithinAt
  · intro x hx; have : 0 < x := by simp at hx; linarith
    exact (hasDeriv_f x this).differentiableAt.differentiableWithinAt
  · intro x hx
    simp at hx
    have hx0 : 0 < x := by linarith
    rw [(hasDeriv_f x hx0).deriv, deriv_f_eq x hx0]
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    nlinarith

lemma f_mono (b : ℝ) (hb : b ≤ 3.512) : MonotoneOn f (Set.Icc 1 b) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 1 b)
  · intro x hx; have : 0 < x := by have := hx.1; linarith
    exact (hasDeriv_f x this).continuousAt.continuousWithinAt
  · intro x hx; rw [interior_Icc] at hx; have : 0 < x := by have := hx.1; linarith
    exact (hasDeriv_f x this).differentiableAt.differentiableWithinAt
  · intro x hx
    simp at hx
    have hx0 : 0 < x := by linarith
    rw [(hasDeriv_f x hx0).deriv, deriv_f_eq x hx0]
    apply div_nonneg _ (by positivity)
    nlinarith

lemma f_mid (s : ℝ) (h1 : 3.512 ≤ s) (h2 : s ≤ 3.514) : f s - f 3.512 ≤ (1/10000) * (s - 3.512) := by
  have hg : AntitoneOn (fun x => f x - (1/10000) * x) (Set.Icc 3.512 3.514) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · intro x hx; have : 0 < x := by have := hx.1; linarith
      exact ((hasDeriv_f x this).sub (hasDerivAt_id x |>.const_mul (1/10000:ℝ))).continuousAt.continuousWithinAt
    · intro x hx; rw [interior_Icc] at hx; have : 0 < x := by have := hx.1; linarith
      exact ((hasDeriv_f x this).sub (hasDerivAt_id x |>.const_mul (1/10000:ℝ))).differentiableAt.differentiableWithinAt
    · intro x hx
      simp at hx
      have hx0 : 0 < x := by linarith
      have hd : HasDerivAt (fun x => f x - (1/10000) * x) (1/x - 1/4 - (4278/10000)/x^2 - 1/10000) x :=
        ((hasDeriv_f x hx0).sub ((hasDerivAt_id x).const_mul (1/10000:ℝ))).congr_deriv (by simp)
      rw [hd.deriv, sub_nonpos, deriv_f_eq x hx0]
      rw [div_le_iff₀ (by positivity)]
      nlinarith [hx.1, hx.2]
  have := hg (a := 3.512) (b := s) ⟨le_refl _, by norm_num⟩ ⟨h1, h2⟩ h1
  simp only at this
  linarith

lemma log35 : Real.log 3.512 ≤ 12561857/10^7 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have := Real.sum_le_exp_of_nonneg (x := 12561857/10^7) (by norm_num) 14
  refine le_trans ?_ this
  simp [Finset.sum_range_succ, Nat.factorial]
  norm_num

lemma log352 : Real.log 3.514 ≤ 12567550/10^7 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have := Real.sum_le_exp_of_nonneg (x := 12567550/10^7) (by norm_num) 14
  refine le_trans ?_ this
  simp [Finset.sum_range_succ, Nat.factorial]
  norm_num


lemma f_neg (s : ℝ) (hs : 1 ≤ s) : f s ≤ -2/10^6 := by
  have a1 : f 3.512 ≤ -3/10^6 := by
    have := log35
    unfold f; norm_num at this ⊢; linarith
  have a2 : f 3.514 ≤ -3/10^6 := by
    have := log352
    unfold f; norm_num at this ⊢; linarith
  rcases le_total s 3.512 with h | h
  · have := f_mono 3.512 le_rfl ⟨hs, h⟩ ⟨by norm_num, le_rfl⟩ h
    norm_num at a1 ⊢; linarith
  rcases le_total s 3.514 with h' | h'
  · have := f_mid s h h'
    norm_num at a1 ⊢; nlinarith
  · have := f_anti 3.514 le_rfl (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 h') h'
    norm_num at a2 ⊢; linarith

end MassartDKW.P1
namespace MassartDKW.P2

noncomputable def h (t : ℝ) : ℝ :=
  2*t - t^2/(1+2*t/3) - Real.log (1+t) - 3/2 * Real.log (1+2*t/3)

lemma hasDeriv_h (t : ℝ) (ht : 0 < t) :
    HasDerivAt h ((2*t/3)*(3*(1+2*t/3)^2-8*(1+2*t/3)+3)/(4*(1+2*t/3)^2*(1+t))) t := by
  have hs : 0 < 1 + 2*t/3 := by positivity
  have h1 : HasDerivAt (fun t : ℝ => 1+t) 1 t := (hasDerivAt_id t).const_add 1
  have h2 : HasDerivAt (fun t : ℝ => 1+2*t/3) (2/3) t := by
    have := ((hasDerivAt_id t).const_mul (2:ℝ)).div_const 3 |>.const_add 1
    simpa using this
  have hl1 := h1.log (by positivity)
  have hl2 := h2.log hs.ne'
  have ht2 : HasDerivAt (fun t : ℝ => t^2) (2*t) t := by simpa using hasDerivAt_pow 2 t
  have hq := ht2.div h2 hs.ne'
  have hlin : HasDerivAt (fun t : ℝ => 2*t) 2 t := by simpa using (hasDerivAt_id t).const_mul (2:ℝ)
  have := ((hlin.sub hq).sub hl1).sub (hl2.const_mul (3/2:ℝ))
  refine this.congr_deriv ?_
  have h3 : (1+2*t/3) ≠ 0 := hs.ne'
  have h4 : (1+t) ≠ 0 := by positivity
  field_simp
  ring

lemma h_nonneg_aux (t : ℝ) (ht : 17/5 ≤ t) :
    0 ≤ (2*t/3)*(3*(1+2*t/3)^2-8*(1+2*t/3)+3)/(4*(1+2*t/3)^2*(1+t)) := by
  apply div_nonneg
  · apply mul_nonneg <;> nlinarith
  · positivity

lemma h_mono : MonotoneOn h (Set.Ici (17/5)) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici _)
  · intro x hx; have : 0 < x := by simp at hx; linarith
    exact (hasDeriv_h x this).continuousAt.continuousWithinAt
  · intro x hx; rw [interior_Ici] at hx; have : 0 < x := by simp at hx; linarith
    exact (hasDeriv_h x this).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx' : 17/5 ≤ x := by simp at hx; linarith
    rw [(hasDeriv_h x (by linarith)).deriv]
    exact h_nonneg_aux x hx'

lemma h_at : 0 < h (17/5) := by
  have e1 : Real.log (22/5) ≤ 14817/10^4 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.sum_le_exp_of_nonneg (x := 14817/10^4) (by norm_num) 16
    refine le_trans ?_ this
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have e2 : Real.log (49/15) ≤ 118378/10^5 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.sum_le_exp_of_nonneg (x := 118378/10^5) (by norm_num) 16
    refine le_trans ?_ this
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  unfold h
  have a : (1 + (17/5:ℝ)) = 22/5 := by norm_num
  have b : (1 + 2*(17/5:ℝ)/3) = 49/15 := by norm_num
  rw [a, b]
  norm_num at e1 e2 ⊢
  linarith

lemma h_nonneg (t : ℝ) (ht : 17/5 ≤ t) : 0 ≤ h t :=
  le_trans h_at.le (h_mono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht) ht)

end MassartDKW.P2

namespace MassartDKW.Tight

lemma psi_nonneg (t : ℝ) (ht : 0 < t) : 0 ≤ psi t := by
  unfold psi
  have h1 : (1+t)^2 ≤ (1 + 2*t/3)^3 := by nlinarith [sq_nonneg t, pow_pos ht 3]
  have := Real.log_le_log (by positivity) h1
  rw [Real.log_pow, Real.log_pow] at this
  push_cast at this
  linarith

lemma caseA (ν t : ℝ) (ht : 17/5 ≤ t) (hν : t ≤ ν) : 0 < T ν t := by
  have t0 : 0 < t := by linarith
  have hs : 0 < 1 + 2*t/3 := by positivity
  have hk : 0 ≤ 2 * phi t - psi t := by
    have := MassartDKW.P2.h_nonneg t ht
    unfold MassartDKW.P2.h at this
    unfold phi psi
    have e : t^2/(2*(1+2*t/3)) = t^2/(1+2*t/3)/2 := by field_simp
    rw [e]
    linarith
  have hpsi := psi_nonneg t t0
  have hphi : 0 ≤ phi t := by linarith
  have hg : 0 < phi t - psi t + 0.4833 / (1 + 2*t/3) := by
    have := MassartDKW.P1.f_neg (1 + 2*t/3) (by linarith)
    unfold MassartDKW.P1.f at this
    unfold phi psi
    have e : t - t^2/(2*(1+2*t/3)) - Real.log (1+t) - (-Real.log (1+t) + 3/2 * Real.log (1+2*t/3)) + 0.4833/(1+2*t/3)
        = -(3/2) * (Real.log (1+2*t/3) - (1+2*t/3)/4 - 1/2 + (4278/10000)/(1+2*t/3)) := by
      field_simp; ring
    rw [e]; norm_num at this ⊢; linarith
  have eq : T ν t = phi t * (ν - t)^2 + (2 * phi t - psi t) * t * (ν - t)
      + t^2 * (phi t - psi t + 0.4833 / (1 + 2*t/3)) := by
    unfold T; field_simp; ring
  rw [eq]
  have d0 : 0 ≤ ν - t := by linarith
  have : 0 < t^2 * (phi t - psi t + 0.4833 / (1 + 2*t/3)) := by positivity
  have h2 : 0 ≤ phi t * (ν - t)^2 := by positivity
  have h3 : 0 ≤ (2 * phi t - psi t) * t * (ν - t) := by positivity
  linarith

end MassartDKW.Tight

namespace MassartDKW.Tight



lemma hasDeriv_phi (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt phi (t^3/((1+t)*(3+2*t)^2)) t := by
  have hs : 0 < 1 + 2*t/3 := by positivity
  have h1 : HasDerivAt (fun t : ℝ => 1+t) 1 t := (hasDerivAt_id t).const_add 1
  have h2 : HasDerivAt (fun t : ℝ => 1+2*t/3) (2/3) t := by
    have := ((hasDerivAt_id t).const_mul (2:ℝ)).div_const 3 |>.const_add 1
    simpa using this
  have hl1 := h1.log (by positivity)
  have ht2 : HasDerivAt (fun t : ℝ => t^2) (2*t) t := by simpa using hasDerivAt_pow 2 t
  have h3 : HasDerivAt (fun t : ℝ => 2*(1+2*t/3)) (2*(2/3)) t := h2.const_mul 2
  have hq := ht2.div h3 (by positivity)
  have := ((hasDerivAt_id t).sub hq).sub hl1
  unfold phi
  refine this.congr_deriv ?_
  have h4 : (1+t) ≠ 0 := by positivity
  have h5 : (3+2*t) ≠ 0 := by positivity
  field_simp
  ring

lemma hasDeriv_psi (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt psi (t/((1+t)*(3+2*t))) t := by
  have hs : 0 < 1 + 2*t/3 := by positivity
  have h1 : HasDerivAt (fun t : ℝ => 1+t) 1 t := (hasDerivAt_id t).const_add 1
  have h2 : HasDerivAt (fun t : ℝ => 1+2*t/3) (2/3) t := by
    have := ((hasDerivAt_id t).const_mul (2:ℝ)).div_const 3 |>.const_add 1
    simpa using this
  have hl1 := h1.log (by positivity)
  have hl2 := h2.log hs.ne'
  have := hl1.neg.add (hl2.const_mul (3/2:ℝ))
  unfold psi
  refine this.congr_deriv ?_
  have h4 : (1+t) ≠ 0 := by positivity
  have h5 : (3+2*t) ≠ 0 := by positivity
  field_simp
  ring

lemma phi_mono : MonotoneOn phi (Set.Ici 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici _)
  · intro x hx; exact (hasDeriv_phi x hx).continuousAt.continuousWithinAt
  · intro x hx; rw [interior_Ici] at hx
    exact (hasDeriv_phi x (le_of_lt hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx' : 0 < x := hx
    rw [(hasDeriv_phi x hx'.le).deriv]
    positivity

lemma psi_mono : MonotoneOn psi (Set.Ici 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici _)
  · intro x hx; exact (hasDeriv_psi x hx).continuousAt.continuousWithinAt
  · intro x hx; rw [interior_Ici] at hx
    exact (hasDeriv_psi x (le_of_lt hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx' : 0 < x := hx
    rw [(hasDeriv_psi x hx'.le).deriv]
    positivity

lemma step (a b t pa qb : ℝ) (ha : 0 < a) (hat : a ≤ t) (htb : t ≤ b)
    (hpa : pa ≤ phi a) (hqb : psi b ≤ qb)
    (hc : (1+2*b/3)*qb^2 < 4*0.4833*pa) :
    0 < 4*0.4833*phi t - (1+2*t/3)*psi t^2 := by
  have t0 : 0 < t := lt_of_lt_of_le ha hat
  have p1 : phi a ≤ phi t := phi_mono (Set.mem_Ici.2 ha.le) (Set.mem_Ici.2 t0.le) hat
  have p2 : psi t ≤ psi b := psi_mono (Set.mem_Ici.2 t0.le) (Set.mem_Ici.2 (t0.le.trans htb)) htb
  have p0 : 0 ≤ psi t := psi_nonneg t t0
  have q : psi t ≤ qb := p2.trans hqb
  have sq : psi t ^ 2 ≤ qb ^ 2 := pow_le_pow_left₀ p0 q 2
  have s : 1 + 2*t/3 ≤ 1 + 2*b/3 := by linarith
  have c1 : (1+2*t/3) * psi t ^ 2 ≤ (1+2*b/3) * qb^2 :=
    mul_le_mul s sq (sq_nonneg _) (by have := t0.le.trans htb; positivity)
  linarith

lemma small_region (t : ℝ) (h0 : 0 < t) (h1 : t ≤ 1/5) :
    0 < 4*0.4833*phi t - (1+2*t/3)*psi t^2 := by
  have g1 : phi t ≥ t^4/56 := by
    have hm : MonotoneOn (fun x => phi x - x^4/56) (Set.Icc 0 (1/5)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · intro x hx
        exact ((hasDeriv_phi x hx.1).sub (hasDerivAt_pow 4 x |>.div_const 56)).continuousAt.continuousWithinAt
      · intro x hx; rw [interior_Icc] at hx
        exact ((hasDeriv_phi x hx.1.le).sub (hasDerivAt_pow 4 x |>.div_const 56)).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hd := (hasDeriv_phi x hx.1.le).sub (hasDerivAt_pow 4 x |>.div_const 56)
        rw [show deriv (fun x => phi x - x^4/56) x = _ from hd.deriv]
        have hx0 := hx.1; have hx1 := hx.2
        have : x^3/14 ≤ x^3/((1+x)*(3+2*x)^2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
        norm_num
        linarith
    have := hm (Set.mem_Icc.2 ⟨le_rfl, by norm_num⟩) (Set.mem_Icc.2 ⟨h0.le, h1⟩) h0.le
    simp [phi] at this
    simp only [phi]; linarith
  have g2 : psi t ≤ t^2/6 := by
    have hm : MonotoneOn (fun x => x^2/6 - psi x) (Set.Icc 0 (1/5)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · intro x hx
        exact (((hasDerivAt_pow 2 x).div_const 6).sub (hasDeriv_psi x hx.1)).continuousAt.continuousWithinAt
      · intro x hx; rw [interior_Icc] at hx
        exact (((hasDerivAt_pow 2 x).div_const 6).sub (hasDeriv_psi x hx.1.le)).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hd := ((hasDerivAt_pow 2 x).div_const 6).sub (hasDeriv_psi x hx.1.le)
        rw [show deriv (fun x => x^2/6 - psi x) x = _ from hd.deriv]
        have hx0 := hx.1
        have : x/((1+x)*(3+2*x)) ≤ x/3 :=
          div_le_div_of_nonneg_left hx0.le (by norm_num) (by nlinarith)
        norm_num
        linarith
    have := hm (Set.mem_Icc.2 ⟨le_rfl, by norm_num⟩) (Set.mem_Icc.2 ⟨h0.le, h1⟩) h0.le
    simp [psi] at this
    simp only [psi]; linarith
  have p0 := psi_nonneg t h0
  have sq : psi t ^ 2 ≤ (t^2/6)^2 := pow_le_pow_left₀ p0 g2 2
  have t4 : 0 < t^4 := by positivity
  have : (1+2*t/3)*psi t^2 ≤ (1+2*(1/5)/3) * (t^2/6)^2 := by
    apply mul_le_mul (by linarith) sq (sq_nonneg _) (by norm_num)
  nlinarith



lemma log_lb (q y : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 2) (hq : 0 < q)
    (h : ((∑ m ∈ Finset.range 14, (y/2)^m/(m.factorial:ℝ)) + (y/2)^14 * (((Nat.succ 14 : ℕ) : ℝ) / (((Nat.factorial 14 : ℕ) : ℝ) * ((14 : ℕ) : ℝ))))^2 ≤ q) :
    y ≤ Real.log q := by
  rw [Real.le_log_iff_exp_le hq]
  have hz : |y/2| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
  have hb := Real.exp_bound hz (n := 14) (by norm_num)
  have h1 := (abs_le.1 hb).2
  rw [abs_of_nonneg (by linarith)] at h1
  have e : Real.exp y = Real.exp (y/2) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [e]
  refine le_trans ?_ h
  apply pow_le_pow_left₀ (Real.exp_pos _).le
  linarith

lemma pt_100 : (7846089/250000000000:ℝ) ≤ phi (1/5:ℝ) ∧ psi (1/5:ℝ) ≤ (54231577/10000000000:ℝ) := by
  have a : Real.log (1 + (1/5:ℝ)) ≤ 9116077841/50000000000 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.sum_le_exp_of_nonneg (x := 9116077841/50000000000) (by norm_num) 8
    refine le_trans ?_ this
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have b : 18232155677/100000000000 ≤ Real.log (1 + (1/5:ℝ)) := by
    apply log_lb _ _ (by norm_num) (by norm_num) (by norm_num)
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have c : Real.log (1 + 2*(1/5:ℝ)/3) ≤ 6258157149/50000000000 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.sum_le_exp_of_nonneg (x := 6258157149/50000000000) (by norm_num) 8
    refine le_trans ?_ this
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  constructor
  · unfold phi; norm_num at a ⊢; linarith
  · unfold psi; norm_num at b c ⊢; linarith

lemma pt_117 : (27841743/500000000000:ℝ) ≤ phi (117/500:ℝ) ∧ psi (117/500:ℝ) ≤ (179693249/25000000000:ℝ) := by
  have a : Real.log (1 + (117/500:ℝ)) ≤ 21026092551/100000000000 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.sum_le_exp_of_nonneg (x := 21026092551/100000000000) (by norm_num) 9
    refine le_trans ?_ this
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have b : 10513046273/50000000000 ≤ Real.log (1 + (117/500:ℝ)) := by
    apply log_lb _ _ (by norm_num) (by norm_num) (by norm_num)
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have c : Real.log (1 + 2*(117/500:ℝ)/3) ≤ 3624144257/25000000000 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.sum_le_exp_of_nonneg (x := 3624144257/25000000000) (by norm_num) 8
    refine le_trans ?_ this
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  constructor
  · unfold phi; norm_num at a ⊢; linarith
  · unfold psi; norm_num at b c ⊢; linarith

lemma pt_137 : (49153771/500000000000:ℝ) ≤ phi (137/500:ℝ) ∧ psi (137/500:ℝ) ≤ (474805329/50000000000:ℝ) := by
  have a : Real.log (1 + (137/500:ℝ)) ≤ 24216155717/100000000000 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.sum_le_exp_of_nonneg (x := 24216155717/100000000000) (by norm_num) 9
    refine le_trans ?_ this
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have b : 378377433/1562500000 ≤ Real.log (1 + (137/500:ℝ)) := by
    apply log_lb _ _ (by norm_num) (by norm_num) (by norm_num)
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have c : Real.log (1 + 2*(137/500:ℝ)/3) ≤ 838858879/5000000000 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.sum_le_exp_of_nonneg (x := 838858879/5000000000) (by norm_num) 8
    refine le_trans ?_ this
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  constructor
  · unfold phi; norm_num at a ⊢; linarith
  · unfold psi; norm_num at b c ⊢; linarith

lemma pt_160 : (85230591/500000000000:ℝ) ≤ phi (8/25:ℝ) ∧ psi (8/25:ℝ) ≤ (2485070589/200000000000:ℝ) := by
  have a : Real.log (1 + (8/25:ℝ)) ≤ 13881586831/50000000000 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.sum_le_exp_of_nonneg (x := 13881586831/50000000000) (by norm_num) 9
    refine le_trans ?_ this
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have b : 27763173657/100000000000 ≤ Real.log (1 + (8/25:ℝ)) := by
    apply log_lb _ _ (by norm_num) (by norm_num) (by norm_num)
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have c : Real.log (1 + 2*(8/25:ℝ)/3) ≤ 19337139301/100000000000 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.sum_le_exp_of_nonneg (x := 19337139301/100000000000) (by norm_num) 9
    refine le_trans ?_ this
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  constructor
  · unfold phi; norm_num at a ⊢; linarith
  · unfold psi; norm_num at b c ⊢; linarith

lemma pt_187 : (293550033/1000000000000:ℝ) ≤ phi (187/500:ℝ) ∧ psi (187/500:ℝ) ≤ (3237783963/200000000000:ℝ) := by
  have a : Real.log (1 + (187/500:ℝ)) ≤ 31772619383/100000000000 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.sum_le_exp_of_nonneg (x := 31772619383/100000000000) (by norm_num) 10
    refine le_trans ?_ this
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have b : 15886309689/50000000000 ≤ Real.log (1 + (187/500:ℝ)) := by
    apply log_lb _ _ (by norm_num) (by norm_num) (by norm_num)
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have c : Real.log (1 + 2*(187/500:ℝ)/3) ≤ 22261007573/100000000000 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.sum_le_exp_of_nonneg (x := 22261007573/100000000000) (by norm_num) 9
    refine le_trans ?_ this
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  constructor
  · unfold phi; norm_num at a ⊢; linarith
  · unfold psi; norm_num at b c ⊢; linarith

lemma pt_218 : (247983683/500000000000:ℝ) ≤ phi (109/250:ℝ) ∧ psi (109/250:ℝ) ≤ (4175370111/200000000000:ℝ) := by
  have a : Real.log (1 + (109/250:ℝ)) ≤ 7237229413/20000000000 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.sum_le_exp_of_nonneg (x := 7237229413/20000000000) (by norm_num) 10
    refine le_trans ?_ this
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have b : 1809307353/5000000000 ≤ Real.log (1 + (109/250:ℝ)) := by
    apply log_lb _ _ (by norm_num) (by norm_num) (by norm_num)
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have c : Real.log (1 + 2*(109/250:ℝ)/3) ≤ 25515888077/100000000000 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.sum_le_exp_of_nonneg (x := 25515888077/100000000000) (by norm_num) 9
    refine le_trans ?_ this
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  constructor
  · unfold phi; norm_num at a ⊢; linarith
  · unfold psi; norm_num at b c ⊢; linarith

lemma pt_254 : (413642087/500000000000:ℝ) ≤ phi (127/250:ℝ) ∧ psi (127/250:ℝ) ≤ (5345374213/200000000000:ℝ) := by
  have a : Real.log (1 + (127/250:ℝ)) ≤ 41078426961/100000000000 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.sum_le_exp_of_nonneg (x := 41078426961/100000000000) (by norm_num) 11
    refine le_trans ?_ this
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have b : 10269606739/25000000000 ≤ Real.log (1 + (127/250:ℝ)) := by
    apply log_lb _ _ (by norm_num) (by norm_num) (by norm_num)
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have c : Real.log (1 + 2*(127/250:ℝ)/3) ≤ 9333571/32000000 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.sum_le_exp_of_nonneg (x := 9333571/32000000) (by norm_num) 10
    refine le_trans ?_ this
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  constructor
  · unfold phi; norm_num at a ⊢; linarith
  · unfold psi; norm_num at b c ⊢; linarith

lemma pt_295 : (1349715797/1000000000000:ℝ) ≤ phi (59/100:ℝ) ∧ psi (59/100:ℝ) ≤ (54103073/1600000000:ℝ) := by
  have a : Real.log (1 + (59/100:ℝ)) ≤ 23186700813/50000000000 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.sum_le_exp_of_nonneg (x := 23186700813/50000000000) (by norm_num) 11
    refine le_trans ?_ this
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have b : 46373401621/100000000000 ≤ Real.log (1 + (59/100:ℝ)) := by
    apply log_lb _ _ (by norm_num) (by norm_num) (by norm_num)
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have c : Real.log (1 + 2*(59/100:ℝ)/3) ≤ 33169895789/100000000000 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.sum_le_exp_of_nonneg (x := 33169895789/100000000000) (by norm_num) 10
    refine le_trans ?_ this
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  constructor
  · unfold phi; norm_num at a ⊢; linarith
  · unfold psi; norm_num at b c ⊢; linarith

lemma pt_341 : (1071693087/500000000000:ℝ) ≤ phi (341/500:ℝ) ∧ psi (341/500:ℝ) ≤ (8436321493/200000000000:ℝ) := by
  have a : Real.log (1 + (341/500:ℝ)) ≤ 25999178079/50000000000 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.sum_le_exp_of_nonneg (x := 25999178079/50000000000) (by norm_num) 11
    refine le_trans ?_ this
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have b : 51998356153/100000000000 ≤ Real.log (1 + (341/500:ℝ)) := by
    apply log_lb _ _ (by norm_num) (by norm_num) (by norm_num)
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have c : Real.log (1 + 2*(341/500:ℝ)/3) ≤ 37477677933/100000000000 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.sum_le_exp_of_nonneg (x := 37477677933/100000000000) (by norm_num) 10
    refine le_trans ?_ this
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  constructor
  · unfold phi; norm_num at a ⊢; linarith
  · unfold psi; norm_num at b c ⊢; linarith

lemma pt_393 : (1666270571/500000000000:ℝ) ≤ phi (393/500:ℝ) ∧ psi (393/500:ℝ) ≤ (10405840701/200000000000:ℝ) := by
  have a : Real.log (1 + (393/500:ℝ)) ≤ 7249731031/12500000000 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.sum_le_exp_of_nonneg (x := 7249731031/12500000000) (by norm_num) 12
    refine le_trans ?_ this
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have b : 57997848243/100000000000 ≤ Real.log (1 + (393/500:ℝ)) := by
    apply log_lb _ _ (by norm_num) (by norm_num) (by norm_num)
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have c : Real.log (1 + 2*(393/500:ℝ)/3) ≤ 42133845729/100000000000 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.sum_le_exp_of_nonneg (x := 42133845729/100000000000) (by norm_num) 11
    refine le_trans ?_ this
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  constructor
  · unfold phi; norm_num at a ⊢; linarith
  · unfold psi; norm_num at b c ⊢; linarith

lemma pt_451 : (202179419/40000000000:ℝ) ≤ phi (451/500:ℝ) ∧ psi (451/500:ℝ) ≤ (12669791851/200000000000:ℝ) := by
  have a : Real.log (1 + (451/500:ℝ)) ≤ 12858119283/20000000000 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.sum_le_exp_of_nonneg (x := 12858119283/20000000000) (by norm_num) 12
    refine le_trans ?_ this
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have b : 6429059641/10000000000 ≤ Real.log (1 + (451/500:ℝ)) := by
    apply log_lb _ _ (by norm_num) (by norm_num) (by norm_num)
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have c : Real.log (1 + 2*(451/500:ℝ)/3) ≤ 47083661557/100000000000 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.sum_le_exp_of_nonneg (x := 47083661557/100000000000) (by norm_num) 11
    refine le_trans ?_ this
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  constructor
  · unfold phi; norm_num at a ⊢; linarith
  · unfold psi; norm_num at b c ⊢; linarith

lemma pt_514 : (928272509/125000000000:ℝ) ≤ phi (257/250:ℝ) ∧ psi (257/250:ℝ) ≤ (379474833/5000000000:ℝ) := by
  have a : Real.log (1 + (257/250:ℝ)) ≤ 2828200343/4000000000 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.sum_le_exp_of_nonneg (x := 2828200343/4000000000) (by norm_num) 12
    refine le_trans ?_ this
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have b : 7070500857/10000000000 ≤ Real.log (1 + (257/250:ℝ)) := by
    apply log_lb _ _ (by norm_num) (by norm_num) (by norm_num)
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have c : Real.log (1 + 2*(257/250:ℝ)/3) ≤ 2609816841/5000000000 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.sum_le_exp_of_nonneg (x := 2609816841/5000000000) (by norm_num) 11
    refine le_trans ?_ this
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  constructor
  · unfold phi; norm_num at a ⊢; linarith
  · unfold psi; norm_num at b c ⊢; linarith

lemma pt_583 : (5323554357/500000000000:ℝ) ≤ phi (583/500:ℝ) ∧ psi (583/500:ℝ) ≤ (17957804391/200000000000:ℝ) := by
  have a : Real.log (1 + (583/500:ℝ)) ≤ 3864410743/5000000000 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.sum_le_exp_of_nonneg (x := 3864410743/5000000000) (by norm_num) 13
    refine le_trans ?_ this
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have b : 15457642971/20000000000 ≤ Real.log (1 + (583/500:ℝ)) := by
    apply log_lb _ _ (by norm_num) (by norm_num) (by norm_num)
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have c : Real.log (1 + 2*(583/500:ℝ)/3) ≤ 57511411367/100000000000 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.sum_le_exp_of_nonneg (x := 57511411367/100000000000) (by norm_num) 12
    refine le_trans ?_ this
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  constructor
  · unfold phi; norm_num at a ⊢; linarith
  · unfold psi; norm_num at b c ⊢; linarith

lemma pt_656 : (7390181763/500000000000:ℝ) ≤ phi (164/125:ℝ) ∧ psi (164/125:ℝ) ≤ (20906669603/200000000000:ℝ) := by
  have a : Real.log (1 + (164/125:ℝ)) ≤ 20952823771/25000000000 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.sum_le_exp_of_nonneg (x := 20952823771/25000000000) (by norm_num) 13
    refine le_trans ?_ this
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have b : 83811295079/100000000000 ≤ Real.log (1 + (164/125:ℝ)) := by
    apply log_lb _ _ (by norm_num) (by norm_num) (by norm_num)
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have c : Real.log (1 + 2*(164/125:ℝ)/3) ≤ 62843086587/100000000000 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.sum_le_exp_of_nonneg (x := 62843086587/100000000000) (by norm_num) 12
    refine le_trans ?_ this
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  constructor
  · unfold phi; norm_num at a ⊢; linarith
  · unfold psi; norm_num at b c ⊢; linarith

lemma pt_733 : (1995451701/100000000000:ℝ) ≤ phi (733/500:ℝ) ∧ psi (733/500:ℝ) ≤ (4801051949/40000000000:ℝ) := by
  have a : Real.log (1 + (733/500:ℝ)) ≤ 90259740477/100000000000 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.sum_le_exp_of_nonneg (x := 90259740477/100000000000) (by norm_num) 13
    refine le_trans ?_ this
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have b : 11282467559/12500000000 ≤ Real.log (1 + (733/500:ℝ)) := by
    apply log_lb _ _ (by norm_num) (by norm_num) (by norm_num)
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have c : Real.log (1 + 2*(733/500:ℝ)/3) ≤ 68174913563/100000000000 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.sum_le_exp_of_nonneg (x := 68174913563/100000000000) (by norm_num) 12
    refine le_trans ?_ this
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  constructor
  · unfold phi; norm_num at a ⊢; linarith
  · unfold psi; norm_num at b c ⊢; linarith

lemma pt_812 : (3265909197/125000000000:ℝ) ≤ phi (203/125:ℝ) ∧ psi (203/125:ℝ) ≤ (5430952591/40000000000:ℝ) := by
  have a : Real.log (1 + (203/125:ℝ)) ≤ 96469987111/100000000000 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.sum_le_exp_of_nonneg (x := 96469987111/100000000000) (by norm_num) 14
    refine le_trans ?_ this
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have b : 48234993553/50000000000 ≤ Real.log (1 + (203/125:ℝ)) := by
    apply log_lb _ _ (by norm_num) (by norm_num) (by norm_num)
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have c : Real.log (1 + 2*(203/125:ℝ)/3) ≤ 73364912389/100000000000 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.sum_le_exp_of_nonneg (x := 73364912389/100000000000) (by norm_num) 13
    refine le_trans ?_ this
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  constructor
  · unfold phi; norm_num at a ⊢; linarith
  · unfold psi; norm_num at b c ⊢; linarith

lemma pt_893 : (667016479/20000000000:ℝ) ≤ phi (893/500:ℝ) ∧ psi (893/500:ℝ) ≤ (30340398393/200000000000:ℝ) := by
  have a : Real.log (1 + (893/500:ℝ)) ≤ 51230343769/50000000000 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.sum_le_exp_of_nonneg (x := 51230343769/50000000000) (by norm_num) 14
    refine le_trans ?_ this
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have b : 102460687533/100000000000 ≤ Real.log (1 + (893/500:ℝ)) := by
    apply log_lb _ _ (by norm_num) (by norm_num) (by norm_num)
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have c : Real.log (1 + 2*(893/500:ℝ)/3) ≤ 78420591153/100000000000 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.sum_le_exp_of_nonneg (x := 78420591153/100000000000) (by norm_num) 13
    refine le_trans ?_ this
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  constructor
  · unfold phi; norm_num at a ⊢; linarith
  · unfold psi; norm_num at b c ⊢; linarith

lemma pt_973 : (41353481117/1000000000000:ℝ) ≤ phi (973/500:ℝ) ∧ psi (973/500:ℝ) ≤ (16717522701/100000000000:ℝ) := by
  have a : Real.log (1 + (973/500:ℝ)) ≤ 108044831807/100000000000 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.sum_le_exp_of_nonneg (x := 108044831807/100000000000) (by norm_num) 14
    refine le_trans ?_ this
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have b : 54022415901/50000000000 ≤ Real.log (1 + (973/500:ℝ)) := by
    apply log_lb _ _ (by norm_num) (by norm_num) (by norm_num)
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have c : Real.log (1 + 2*(973/500:ℝ)/3) ≤ 41587451501/50000000000 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.sum_le_exp_of_nonneg (x := 41587451501/50000000000) (by norm_num) 13
    refine le_trans ?_ this
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  constructor
  · unfold phi; norm_num at a ⊢; linarith
  · unfold psi; norm_num at b c ⊢; linarith

lemma pt_1052 : (50078652921/1000000000000:ℝ) ≤ phi (263/125:ℝ) ∧ psi (263/125:ℝ) ≤ (18217724519/100000000000:ℝ) := by
  have a : Real.log (1 + (263/125:ℝ)) ≤ 22653832047/20000000000 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.sum_le_exp_of_nonneg (x := 22653832047/20000000000) (by norm_num) 14
    refine le_trans ?_ this
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have b : 11326916023/10000000000 ≤ Real.log (1 + (263/125:ℝ)) := by
    apply log_lb _ _ (by norm_num) (by norm_num) (by norm_num)
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have c : Real.log (1 + 2*(263/125:ℝ)/3) ≤ 43828961583/50000000000 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.sum_le_exp_of_nonneg (x := 43828961583/50000000000) (by norm_num) 13
    refine le_trans ?_ this
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  constructor
  · unfold phi; norm_num at a ⊢; linarith
  · unfold psi; norm_num at b c ⊢; linarith

lemma pt_1128 : (5921940167/100000000000:ℝ) ≤ phi (282/125:ℝ) ∧ psi (282/125:ℝ) ≤ (19633473177/100000000000:ℝ) := by
  have a : Real.log (1 + (282/125:ℝ)) ≤ 118049944817/100000000000 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.sum_le_exp_of_nonneg (x := 118049944817/100000000000) (by norm_num) 15
    refine le_trans ?_ this
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have b : 29512486203/25000000000 ≤ Real.log (1 + (282/125:ℝ)) := by
    apply log_lb _ _ (by norm_num) (by norm_num) (by norm_num)
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have c : Real.log (1 + 2*(282/125:ℝ)/3) ≤ 45894472663/50000000000 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.sum_le_exp_of_nonneg (x := 45894472663/50000000000) (by norm_num) 14
    refine le_trans ?_ this
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  constructor
  · unfold phi; norm_num at a ⊢; linarith
  · unfold psi; norm_num at b c ⊢; linarith

lemma pt_1200 : (68532260657/1000000000000:ℝ) ≤ phi (12/5:ℝ) ∧ psi (12/5:ℝ) ≤ (8379669439/40000000000:ℝ) := by
  have a : Real.log (1 + (12/5:ℝ)) ≤ 24475508633/20000000000 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.sum_le_exp_of_nonneg (x := 24475508633/20000000000) (by norm_num) 15
    refine le_trans ?_ this
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have b : 3059438579/2500000000 ≤ Real.log (1 + (12/5:ℝ)) := by
    apply log_lb _ _ (by norm_num) (by norm_num) (by norm_num)
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have c : Real.log (1 + 2*(12/5:ℝ)/3) ≤ 19110228901/20000000000 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.sum_le_exp_of_nonneg (x := 19110228901/20000000000) (by norm_num) 14
    refine le_trans ?_ this
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  constructor
  · unfold phi; norm_num at a ⊢; linarith
  · unfold psi; norm_num at b c ⊢; linarith

lemma pt_1268 : (9736482891/125000000000:ℝ) ≤ phi (317/125:ℝ) ∧ psi (317/125:ℝ) ≤ (44337469373/200000000000:ℝ) := by
  have a : Real.log (1 + (317/125:ℝ)) ≤ 1578745181/1250000000 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.sum_le_exp_of_nonneg (x := 1578745181/1250000000) (by norm_num) 15
    refine le_trans ?_ this
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have b : 5051984579/4000000000 ≤ Real.log (1 + (317/125:ℝ)) := by
    apply log_lb _ _ (by norm_num) (by norm_num) (by norm_num)
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have c : Real.log (1 + 2*(317/125:ℝ)/3) ≤ 98978899441/100000000000 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.sum_le_exp_of_nonneg (x := 98978899441/100000000000) (by norm_num) 14
    refine le_trans ?_ this
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  constructor
  · unfold phi; norm_num at a ⊢; linarith
  · unfold psi; norm_num at b c ⊢; linarith

lemma pt_1330 : (43443907049/500000000000:ℝ) ≤ phi (133/50:ℝ) ∧ psi (133/50:ℝ) ≤ (46522360379/200000000000:ℝ) := by
  have a : Real.log (1 + (133/50:ℝ)) ≤ 16218289343/12500000000 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.sum_le_exp_of_nonneg (x := 16218289343/12500000000) (by norm_num) 15
    refine le_trans ?_ this
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have b : 129746314739/100000000000 ≤ Real.log (1 + (133/50:ℝ)) := by
    apply log_lb _ _ (by norm_num) (by norm_num) (by norm_num)
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have c : Real.log (1 + 2*(133/50:ℝ)/3) ≤ 102004996619/100000000000 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.sum_le_exp_of_nonneg (x := 102004996619/100000000000) (by norm_num) 14
    refine le_trans ?_ this
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  constructor
  · unfold phi; norm_num at a ⊢; linarith
  · unfold psi; norm_num at b c ⊢; linarith

lemma pt_1387 : (95535353217/1000000000000:ℝ) ≤ phi (1387/500:ℝ) ∧ psi (1387/500:ℝ) ≤ (48498425259/200000000000:ℝ) := by
  have a : Real.log (1 + (1387/500:ℝ)) ≤ 132813544697/100000000000 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.sum_le_exp_of_nonneg (x := 132813544697/100000000000) (by norm_num) 15
    refine le_trans ?_ this
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have b : 33203386173/25000000000 ≤ Real.log (1 + (1387/500:ℝ)) := by
    apply log_lb _ _ (by norm_num) (by norm_num) (by norm_num)
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have c : Real.log (1 + 2*(1387/500:ℝ)/3) ≤ 104708504881/100000000000 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.sum_le_exp_of_nonneg (x := 104708504881/100000000000) (by norm_num) 14
    refine le_trans ?_ this
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  constructor
  · unfold phi; norm_num at a ⊢; linarith
  · unfold psi; norm_num at b c ⊢; linarith

lemma pt_1438 : (51785081677/500000000000:ℝ) ≤ phi (719/250:ℝ) ∧ psi (719/250:ℝ) ≤ (6280031039/25000000000:ℝ) := by
  have a : Real.log (1 + (719/250:ℝ)) ≤ 27096073881/20000000000 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.sum_le_exp_of_nonneg (x := 27096073881/20000000000) (by norm_num) 15
    refine le_trans ?_ this
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have b : 677401847/500000000 ≤ Real.log (1 + (719/250:ℝ)) := by
    apply log_lb _ _ (by norm_num) (by norm_num) (by norm_num)
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have c : Real.log (1 + 2*(719/250:ℝ)/3) ≤ 13383374463/12500000000 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.sum_le_exp_of_nonneg (x := 13383374463/12500000000) (by norm_num) 14
    refine le_trans ?_ this
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  constructor
  · unfold phi; norm_num at a ⊢; linarith
  · unfold psi; norm_num at b c ⊢; linarith

lemma pt_1484 : (55526022553/500000000000:ℝ) ≤ phi (371/125:ℝ) ∧ psi (371/125:ℝ) ≤ (6473786757/25000000000:ℝ) := by
  have a : Real.log (1 + (371/125:ℝ)) ≤ 27565243789/20000000000 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.sum_le_exp_of_nonneg (x := 27565243789/20000000000) (by norm_num) 15
    refine le_trans ?_ this
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have b : 6891310947/5000000000 ≤ Real.log (1 + (371/125:ℝ)) := by
    apply log_lb _ _ (by norm_num) (by norm_num) (by norm_num)
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have c : Real.log (1 + 2*(371/125:ℝ)/3) ≤ 3410861791/3125000000 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.sum_le_exp_of_nonneg (x := 3410861791/3125000000) (by norm_num) 14
    refine le_trans ?_ this
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  constructor
  · unfold phi; norm_num at a ⊢; linarith
  · unfold psi; norm_num at b c ⊢; linarith

lemma pt_1525 : (5895199899/50000000000:ℝ) ≤ phi (61/20:ℝ) ∧ psi (61/20:ℝ) ≤ (26577630623/100000000000:ℝ) := by
  have a : Real.log (1 + (61/20:ℝ)) ≤ 69935844057/50000000000 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.sum_le_exp_of_nonneg (x := 69935844057/50000000000) (by norm_num) 16
    refine le_trans ?_ this
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have b : 139871688109/100000000000 ≤ Real.log (1 + (61/20:ℝ)) := by
    apply log_lb _ _ (by norm_num) (by norm_num) (by norm_num)
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have c : Real.log (1 + 2*(61/20:ℝ)/3) ≤ 13870776561/12500000000 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.sum_le_exp_of_nonneg (x := 13870776561/12500000000) (by norm_num) 14
    refine le_trans ?_ this
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  constructor
  · unfold phi; norm_num at a ⊢; linarith
  · unfold psi; norm_num at b c ⊢; linarith

lemma pt_1561 : (15507478741/125000000000:ℝ) ≤ phi (1561/500:ℝ) ∧ psi (1561/500:ℝ) ≤ (54341024643/200000000000:ℝ) := by
  have a : Real.log (1 + (1561/500:ℝ)) ≤ 141633848249/100000000000 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.sum_le_exp_of_nonneg (x := 141633848249/100000000000) (by norm_num) 16
    refine le_trans ?_ this
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have b : 35408462061/25000000000 ≤ Real.log (1 + (1561/500:ℝ)) := by
    apply log_lb _ _ (by norm_num) (by norm_num) (by norm_num)
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have c : Real.log (1 + 2*(1561/500:ℝ)/3) ≤ 112536240377/100000000000 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.sum_le_exp_of_nonneg (x := 112536240377/100000000000) (by norm_num) 14
    refine le_trans ?_ this
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  constructor
  · unfold phi; norm_num at a ⊢; linarith
  · unfold psi; norm_num at b c ⊢; linarith

lemma pt_1592 : (32365818089/250000000000:ℝ) ≤ phi (398/125:ℝ) ∧ psi (398/125:ℝ) ≤ (55352655947/200000000000:ℝ) := by
  have a : Real.log (1 + (398/125:ℝ)) ≤ 143126772679/100000000000 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.sum_le_exp_of_nonneg (x := 143126772679/100000000000) (by norm_num) 16
    refine le_trans ?_ this
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have b : 71563386337/50000000000 ≤ Real.log (1 + (398/125:ℝ)) := by
    apply log_lb _ _ (by norm_num) (by norm_num) (by norm_num)
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have c : Real.log (1 + 2*(398/125:ℝ)/3) ≤ 22773746753/20000000000 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.sum_le_exp_of_nonneg (x := 22773746753/20000000000) (by norm_num) 15
    refine le_trans ?_ this
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  constructor
  · unfold phi; norm_num at a ⊢; linarith
  · unfold psi; norm_num at b c ⊢; linarith

lemma pt_1619 : (134245602181/1000000000000:ℝ) ≤ phi (1619/500:ℝ) ∧ psi (1619/500:ℝ) ≤ (56226707331/200000000000:ℝ) := by
  have a : Real.log (1 + (1619/500:ℝ)) ≤ 144409145987/100000000000 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.sum_le_exp_of_nonneg (x := 144409145987/100000000000) (by norm_num) 16
    refine le_trans ?_ this
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have b : 72204572991/50000000000 ≤ Real.log (1 + (1619/500:ℝ)) := by
    apply log_lb _ _ (by norm_num) (by norm_num) (by norm_num)
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have c : Real.log (1 + 2*(1619/500:ℝ)/3) ≤ 23002999953/20000000000 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.sum_le_exp_of_nonneg (x := 23002999953/20000000000) (by norm_num) 15
    refine le_trans ?_ this
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  constructor
  · unfold phi; norm_num at a ⊢; linarith
  · unfold psi; norm_num at b c ⊢; linarith

lemma pt_1642 : (5534982123/40000000000:ℝ) ≤ phi (821/250:ℝ) ∧ psi (821/250:ℝ) ≤ (56966142059/200000000000:ℝ) := by
  have a : Real.log (1 + (821/250:ℝ)) ≤ 145488715261/100000000000 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.sum_le_exp_of_nonneg (x := 145488715261/100000000000) (by norm_num) 16
    refine le_trans ?_ this
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have b : 18186089407/12500000000 ≤ Real.log (1 + (821/250:ℝ)) := by
    apply log_lb _ _ (by norm_num) (by norm_num) (by norm_num)
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have c : Real.log (1 + 2*(821/250:ℝ)/3) ≤ 115981190857/100000000000 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.sum_le_exp_of_nonneg (x := 115981190857/100000000000) (by norm_num) 15
    refine le_trans ?_ this
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  constructor
  · unfold phi; norm_num at a ⊢; linarith
  · unfold psi; norm_num at b c ⊢; linarith

lemma pt_1662 : (35501416841/250000000000:ℝ) ≤ phi (831/250:ℝ) ∧ psi (831/250:ℝ) ≤ (14401331363/50000000000:ℝ) := by
  have a : Real.log (1 + (831/250:ℝ)) ≤ 7320904499/5000000000 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.sum_le_exp_of_nonneg (x := 7320904499/5000000000) (by norm_num) 16
    refine le_trans ?_ this
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have b : 5856723599/4000000000 ≤ Real.log (1 + (831/250:ℝ)) := by
    apply log_lb _ _ (by norm_num) (by norm_num) (by norm_num)
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have c : Real.log (1 + 2*(831/250:ℝ)/3) ≤ 58406917567/50000000000 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.sum_le_exp_of_nonneg (x := 58406917567/50000000000) (by norm_num) 15
    refine le_trans ?_ this
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  constructor
  · unfold phi; norm_num at a ⊢; linarith
  · unfold psi; norm_num at b c ⊢; linarith

lemma pt_1679 : (145121592597/1000000000000:ℝ) ≤ phi (1679/500:ℝ) ∧ psi (1679/500:ℝ) ≤ (1162917389/4000000000:ℝ) := by
  have a : Real.log (1 + (1679/500:ℝ)) ≤ 29440264731/20000000000 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.sum_le_exp_of_nonneg (x := 29440264731/20000000000) (by norm_num) 16
    refine le_trans ?_ this
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have b : 2944026473/2000000000 ≤ Real.log (1 + (1679/500:ℝ)) := by
    apply log_lb _ _ (by norm_num) (by norm_num) (by norm_num)
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have c : Real.log (1 + 2*(1679/500:ℝ)/3) ≤ 470064689/400000000 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.sum_le_exp_of_nonneg (x := 470064689/400000000) (by norm_num) 15
    refine le_trans ?_ this
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  constructor
  · unfold phi; norm_num at a ⊢; linarith
  · unfold psi; norm_num at b c ⊢; linarith

lemma pt_1694 : (147893233337/1000000000000:ℝ) ≤ phi (847/250:ℝ) ∧ psi (847/250:ℝ) ≤ (58620725659/200000000000:ℝ) := by
  have a : Real.log (1 + (847/250:ℝ)) ≤ 36971838561/25000000000 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.sum_le_exp_of_nonneg (x := 36971838561/25000000000) (by norm_num) 16
    refine le_trans ?_ this
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have b : 147887354239/100000000000 ≤ Real.log (1 + (847/250:ℝ)) := by
    apply log_lb _ _ (by norm_num) (by norm_num) (by norm_num)
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have c : Real.log (1 + 2*(847/250:ℝ)/3) ≤ 118131811379/100000000000 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.sum_le_exp_of_nonneg (x := 118131811379/100000000000) (by norm_num) 15
    refine le_trans ?_ this
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  constructor
  · unfold phi; norm_num at a ⊢; linarith
  · unfold psi; norm_num at b c ⊢; linarith

lemma pt_1700 : (149007703947/1000000000000:ℝ) ≤ phi (17/5:ℝ) ∧ psi (17/5:ℝ) ≤ (58810120929/200000000000:ℝ) := by
  have a : Real.log (1 + (17/5:ℝ)) ≤ 29632090819/20000000000 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.sum_le_exp_of_nonneg (x := 29632090819/20000000000) (by norm_num) 16
    refine le_trans ?_ this
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have b : 14816045409/10000000000 ≤ Real.log (1 + (17/5:ℝ)) := by
    apply log_lb _ _ (by norm_num) (by norm_num) (by norm_num)
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have c : Real.log (1 + 2*(17/5:ℝ)/3) ≤ 118377009703/100000000000 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.sum_le_exp_of_nonneg (x := 118377009703/100000000000) (by norm_num) 15
    refine le_trans ?_ this
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  constructor
  · unfold phi; norm_num at a ⊢; linarith
  · unfold psi; norm_num at b c ⊢; linarith

lemma D_pos (t : ℝ) (h1 : 1/5 ≤ t) (h2 : t ≤ 17/5) :
    0 < 4*0.4833*phi t - (1+2*t/3)*psi t^2 := by
  rcases le_total t (117/500:ℝ) with h | h
  · exact step (1/5:ℝ) (117/500:ℝ) t _ _ (by norm_num) (by linarith) h (pt_100).1 (pt_117).2 (by norm_num)
  have h1 := h
  rcases le_total t (137/500:ℝ) with h | h
  · exact step (117/500:ℝ) (137/500:ℝ) t _ _ (by norm_num) (by linarith) h (pt_117).1 (pt_137).2 (by norm_num)
  have h1 := h
  rcases le_total t (8/25:ℝ) with h | h
  · exact step (137/500:ℝ) (8/25:ℝ) t _ _ (by norm_num) (by linarith) h (pt_137).1 (pt_160).2 (by norm_num)
  have h1 := h
  rcases le_total t (187/500:ℝ) with h | h
  · exact step (8/25:ℝ) (187/500:ℝ) t _ _ (by norm_num) (by linarith) h (pt_160).1 (pt_187).2 (by norm_num)
  have h1 := h
  rcases le_total t (109/250:ℝ) with h | h
  · exact step (187/500:ℝ) (109/250:ℝ) t _ _ (by norm_num) (by linarith) h (pt_187).1 (pt_218).2 (by norm_num)
  have h1 := h
  rcases le_total t (127/250:ℝ) with h | h
  · exact step (109/250:ℝ) (127/250:ℝ) t _ _ (by norm_num) (by linarith) h (pt_218).1 (pt_254).2 (by norm_num)
  have h1 := h
  rcases le_total t (59/100:ℝ) with h | h
  · exact step (127/250:ℝ) (59/100:ℝ) t _ _ (by norm_num) (by linarith) h (pt_254).1 (pt_295).2 (by norm_num)
  have h1 := h
  rcases le_total t (341/500:ℝ) with h | h
  · exact step (59/100:ℝ) (341/500:ℝ) t _ _ (by norm_num) (by linarith) h (pt_295).1 (pt_341).2 (by norm_num)
  have h1 := h
  rcases le_total t (393/500:ℝ) with h | h
  · exact step (341/500:ℝ) (393/500:ℝ) t _ _ (by norm_num) (by linarith) h (pt_341).1 (pt_393).2 (by norm_num)
  have h1 := h
  rcases le_total t (451/500:ℝ) with h | h
  · exact step (393/500:ℝ) (451/500:ℝ) t _ _ (by norm_num) (by linarith) h (pt_393).1 (pt_451).2 (by norm_num)
  have h1 := h
  rcases le_total t (257/250:ℝ) with h | h
  · exact step (451/500:ℝ) (257/250:ℝ) t _ _ (by norm_num) (by linarith) h (pt_451).1 (pt_514).2 (by norm_num)
  have h1 := h
  rcases le_total t (583/500:ℝ) with h | h
  · exact step (257/250:ℝ) (583/500:ℝ) t _ _ (by norm_num) (by linarith) h (pt_514).1 (pt_583).2 (by norm_num)
  have h1 := h
  rcases le_total t (164/125:ℝ) with h | h
  · exact step (583/500:ℝ) (164/125:ℝ) t _ _ (by norm_num) (by linarith) h (pt_583).1 (pt_656).2 (by norm_num)
  have h1 := h
  rcases le_total t (733/500:ℝ) with h | h
  · exact step (164/125:ℝ) (733/500:ℝ) t _ _ (by norm_num) (by linarith) h (pt_656).1 (pt_733).2 (by norm_num)
  have h1 := h
  rcases le_total t (203/125:ℝ) with h | h
  · exact step (733/500:ℝ) (203/125:ℝ) t _ _ (by norm_num) (by linarith) h (pt_733).1 (pt_812).2 (by norm_num)
  have h1 := h
  rcases le_total t (893/500:ℝ) with h | h
  · exact step (203/125:ℝ) (893/500:ℝ) t _ _ (by norm_num) (by linarith) h (pt_812).1 (pt_893).2 (by norm_num)
  have h1 := h
  rcases le_total t (973/500:ℝ) with h | h
  · exact step (893/500:ℝ) (973/500:ℝ) t _ _ (by norm_num) (by linarith) h (pt_893).1 (pt_973).2 (by norm_num)
  have h1 := h
  rcases le_total t (263/125:ℝ) with h | h
  · exact step (973/500:ℝ) (263/125:ℝ) t _ _ (by norm_num) (by linarith) h (pt_973).1 (pt_1052).2 (by norm_num)
  have h1 := h
  rcases le_total t (282/125:ℝ) with h | h
  · exact step (263/125:ℝ) (282/125:ℝ) t _ _ (by norm_num) (by linarith) h (pt_1052).1 (pt_1128).2 (by norm_num)
  have h1 := h
  rcases le_total t (12/5:ℝ) with h | h
  · exact step (282/125:ℝ) (12/5:ℝ) t _ _ (by norm_num) (by linarith) h (pt_1128).1 (pt_1200).2 (by norm_num)
  have h1 := h
  rcases le_total t (317/125:ℝ) with h | h
  · exact step (12/5:ℝ) (317/125:ℝ) t _ _ (by norm_num) (by linarith) h (pt_1200).1 (pt_1268).2 (by norm_num)
  have h1 := h
  rcases le_total t (133/50:ℝ) with h | h
  · exact step (317/125:ℝ) (133/50:ℝ) t _ _ (by norm_num) (by linarith) h (pt_1268).1 (pt_1330).2 (by norm_num)
  have h1 := h
  rcases le_total t (1387/500:ℝ) with h | h
  · exact step (133/50:ℝ) (1387/500:ℝ) t _ _ (by norm_num) (by linarith) h (pt_1330).1 (pt_1387).2 (by norm_num)
  have h1 := h
  rcases le_total t (719/250:ℝ) with h | h
  · exact step (1387/500:ℝ) (719/250:ℝ) t _ _ (by norm_num) (by linarith) h (pt_1387).1 (pt_1438).2 (by norm_num)
  have h1 := h
  rcases le_total t (371/125:ℝ) with h | h
  · exact step (719/250:ℝ) (371/125:ℝ) t _ _ (by norm_num) (by linarith) h (pt_1438).1 (pt_1484).2 (by norm_num)
  have h1 := h
  rcases le_total t (61/20:ℝ) with h | h
  · exact step (371/125:ℝ) (61/20:ℝ) t _ _ (by norm_num) (by linarith) h (pt_1484).1 (pt_1525).2 (by norm_num)
  have h1 := h
  rcases le_total t (1561/500:ℝ) with h | h
  · exact step (61/20:ℝ) (1561/500:ℝ) t _ _ (by norm_num) (by linarith) h (pt_1525).1 (pt_1561).2 (by norm_num)
  have h1 := h
  rcases le_total t (398/125:ℝ) with h | h
  · exact step (1561/500:ℝ) (398/125:ℝ) t _ _ (by norm_num) (by linarith) h (pt_1561).1 (pt_1592).2 (by norm_num)
  have h1 := h
  rcases le_total t (1619/500:ℝ) with h | h
  · exact step (398/125:ℝ) (1619/500:ℝ) t _ _ (by norm_num) (by linarith) h (pt_1592).1 (pt_1619).2 (by norm_num)
  have h1 := h
  rcases le_total t (821/250:ℝ) with h | h
  · exact step (1619/500:ℝ) (821/250:ℝ) t _ _ (by norm_num) (by linarith) h (pt_1619).1 (pt_1642).2 (by norm_num)
  have h1 := h
  rcases le_total t (831/250:ℝ) with h | h
  · exact step (821/250:ℝ) (831/250:ℝ) t _ _ (by norm_num) (by linarith) h (pt_1642).1 (pt_1662).2 (by norm_num)
  have h1 := h
  rcases le_total t (1679/500:ℝ) with h | h
  · exact step (831/250:ℝ) (1679/500:ℝ) t _ _ (by norm_num) (by linarith) h (pt_1662).1 (pt_1679).2 (by norm_num)
  have h1 := h
  rcases le_total t (847/250:ℝ) with h | h
  · exact step (1679/500:ℝ) (847/250:ℝ) t _ _ (by norm_num) (by linarith) h (pt_1679).1 (pt_1694).2 (by norm_num)
  have h1 := h
  exact step (847/250:ℝ) (17/5:ℝ) t _ _ (by norm_num) (by linarith) (by linarith) (pt_1694).1 (pt_1700).2 (by norm_num)

lemma D_pos_all (t : ℝ) (h0 : 0 < t) (h2 : t ≤ 17/5) :
    0 < 4*0.4833*phi t - (1+2*t/3)*psi t^2 := by
  rcases le_total t (1/5) with h | h
  · exact small_region t h0 h
  · exact D_pos t h h2

lemma caseB (ν t : ℝ) (ht : 0 < t) (ht2 : t ≤ 17/5) : 0 < T ν t := by
  have hD := D_pos_all t ht ht2
  have hs : 0 < 1 + 2*t/3 := by positivity
  have p0 := psi_nonneg t ht
  have hphi : 0 < phi t := by
    by_contra hn
    push_neg at hn
    have : 0 ≤ (1+2*t/3)*psi t^2 := by positivity
    nlinarith
  have key : 4 * phi t * (1+2*t/3) * T ν t = (1+2*t/3) * (2*phi t*ν - t*psi t)^2 + t^2 * (4*0.4833*phi t - (1+2*t/3)*psi t^2) := by
    unfold T; field_simp; ring
  have : 0 < 4 * phi t * (1+2*t/3) * T ν t := by
    rw [key]; have : 0 < t^2 * (4*0.4833*phi t - (1+2*t/3)*psi t^2) := by positivity
    have : 0 ≤ (1+2*t/3) * (2*phi t*ν - t*psi t)^2 := by positivity
    linarith
  have h4 : 0 < 4 * phi t * (1+2*t/3) := by positivity
  by_contra hn
  push_neg at hn
  have := mul_nonpos_of_nonneg_of_nonpos h4.le hn
  linarith
end MassartDKW.Tight

theorem solution : ∀ ν t : ℝ, 0 < t → t ≤ ν → 0 < MassartDKW.Tight.T ν t := by
  intro ν t ht hν
  rcases le_total t (17/5) with h | h
  · exact MassartDKW.Tight.caseB ν t ht h
  · exact MassartDKW.Tight.caseA ν t h hν
