-- Prove2me | solution 1 for Loeffen2008.Bridges.smoothJoinAtCommonJets
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T23:29:48.933324+00:00
-- url     : https://prove2.me/submissions/5dd0a96e-3427-4a4d-8a55-dfd8f3e68519

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution (f g : ℝ → ℝ) (a : ℝ)
    (hf : ContDiffOn ℝ 1 f (Ioi 0)) (hg : ContDiffOn ℝ 1 g (Ioi 0))
    (hval : f a = g a) (hder : deriv f a = deriv g a) :
    let k := (Iic a).piecewise f g
    ContDiffOn ℝ 1 k (Ioi 0) ∧
    (∀ x > 0, deriv k x = (Iic a).piecewise (deriv f) (deriv g) x) ∧
    ((ContDiffOn ℝ 2 f (Ioi 0) ∧ ContDiffOn ℝ 2 g (Ioi 0) ∧
        deriv (deriv f) a = deriv (deriv g) a) →
      ContDiffOn ℝ 2 k (Ioi 0) ∧
      ∀ x > 0, iteratedDeriv 2 k x =
        (Iic a).piecewise (iteratedDeriv 2 f) (iteratedDeriv 2 g) x) := by
  have derivativeJoin : ∀ (f g : ℝ → ℝ) (a : ℝ)
    (hf : DifferentiableOn ℝ f (Ioi 0)) (hg : DifferentiableOn ℝ g (Ioi 0))
    (hval : f a = g a) (hder : deriv f a = deriv g a),
  ∀ x > 0, HasDerivAt ((Iic a).piecewise f g)
    ((Iic a).piecewise (deriv f) (deriv g) x) x := by
    intro f g a hf hg hval hder
    intro x hx
    have hf' := ((hf x hx).differentiableAt (Ioi_mem_nhds hx)).hasDerivAt
    have hg' := ((hg x hx).differentiableAt (Ioi_mem_nhds hx)).hasDerivAt
    rcases lt_trichotomy x a with h | he | h
    · simp only [Set.piecewise, mem_Iic, if_pos h.le]
      apply hf'.congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds h] with z hz
      simp [Set.piecewise, (mem_Iio.mp hz).le]
    · subst x
      simp only [Set.piecewise, mem_Iic, if_pos le_rfl]
      have hl : HasDerivWithinAt ((Iic a).piecewise f g) (deriv f a) (Iic a) a :=
        hf'.hasDerivWithinAt.congr_of_mem (fun z hz => by simp [Set.piecewise, mem_Iic.mp hz])
          (mem_Iic.mpr le_rfl)
      have hright : HasDerivWithinAt ((Iic a).piecewise f g) (deriv g a) (Ici a) a := by
        refine hg'.hasDerivWithinAt.congr_of_mem (fun z hz => ?_) (mem_Ici.mpr le_rfl)
        rcases eq_or_lt_of_le (mem_Ici.mp hz) with rfl | hz'
        · simp [Set.piecewise,hval]
        · simp [Set.piecewise,not_le_of_gt hz']
      rw [← hder] at hright
      apply (hl.union hright).hasDerivAt
      rw [Iic_union_Ici]
      exact univ_mem
    · simp only [Set.piecewise, mem_Iic, if_neg (not_le_of_gt h)]
      apply hg'.congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds h] with z hz
      simp [Set.piecewise, not_le_of_gt (mem_Ioi.mp hz)]
  have smoothJoinOne : ∀ (f g : ℝ → ℝ) (a : ℝ)
    (hf : ContDiffOn ℝ 1 f (Ioi 0)) (hg : ContDiffOn ℝ 1 g (Ioi 0))
    (hval : f a = g a) (hder : deriv f a = deriv g a),
  ContDiffOn ℝ 1 ((Iic a).piecewise f g) (Ioi 0) := by
    intro f g a hf hg hval hder
    let k := (Iic a).piecewise f g
    have hket := derivativeJoin f g a (hf.differentiableOn (by norm_num))
      (hg.differentiableOn (by norm_num)) hval hder
    have hc : ContinuousOn ((Iic a).piecewise (deriv f) (deriv g)) (Ioi 0) := by
      refine ContinuousOn.piecewise (t := Iic a) ?_ ?_ ?_
      · intro z hz
        have hz' : z = a := by simpa [frontier_Iic] using hz.2
        simpa [hz'] using hder
      · exact (hf.deriv_of_isOpen (m := 0) isOpen_Ioi (by simp)).continuousOn.mono
          (fun _ hz => hz.1)
      · exact (hg.deriv_of_isOpen (m := 0) isOpen_Ioi (by simp)).continuousOn.mono
          (fun _ hz => hz.1)
    rw [show (1 : WithTop ℕ∞) = 0+1 by rfl,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun z hz => (hket z hz).differentiableAt.differentiableWithinAt,by simp,?_⟩
    apply contDiffOn_zero.mpr
    exact hc.congr (fun z hz => (hket z hz).deriv)
  have smoothJoinTwo : ∀ (f g : ℝ → ℝ) (a : ℝ)
    (hf : ContDiffOn ℝ 2 f (Ioi 0)) (hg : ContDiffOn ℝ 2 g (Ioi 0))
    (hval : f a = g a) (hder : deriv f a = deriv g a)
    (hsecond : deriv (deriv f) a = deriv (deriv g) a),
  ContDiffOn ℝ 2 ((Iic a).piecewise f g) (Ioi 0) := by
    intro f g a hf hg hval hder hsecond
    have hk := derivativeJoin f g a (hf.differentiableOn (by norm_num))
      (hg.differentiableOn (by norm_num)) hval hder
    have hh := smoothJoinOne (deriv f) (deriv g) a
      (hf.deriv_of_isOpen (m := 1) isOpen_Ioi (by norm_num))
      (hg.deriv_of_isOpen (m := 1) isOpen_Ioi (by norm_num)) hder hsecond
    rw [show (2 : WithTop ℕ∞) = 1+1 by rfl,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    exact ⟨fun x hx => (hk x hx).differentiableAt.differentiableWithinAt,by simp,
      hh.congr (fun x hx => (hk x hx).deriv)⟩
  dsimp only
  have hD (x : ℝ) (hx : 0 < x) :=
    (derivativeJoin f g a (hf.differentiableOn (by norm_num))
      (hg.differentiableOn (by norm_num)) hval hder x hx).deriv
  refine ⟨smoothJoinOne f g a hf hg hval hder, hD, ?_⟩
  rintro ⟨hf2,hg2,hsecond⟩
  refine ⟨smoothJoinTwo f g a hf2 hg2 hval hder hsecond, ?_⟩
  intro x hx
  have hDF := (hf2.deriv_of_isOpen (m := 1) isOpen_Ioi (by norm_num)).differentiableOn
    (by norm_num)
  have hDG := (hg2.deriv_of_isOpen (m := 1) isOpen_Ioi (by norm_num)).differentiableOn
    (by norm_num)
  have hd := (derivativeJoin (deriv f) (deriv g) a hDF hDG hder hsecond x hx).deriv
  have hE : deriv ((Iic a).piecewise f g) =ᶠ[𝓝 x]
      (Iic a).piecewise (deriv f) (deriv g) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact hD y hy
  rw [show (2:ℕ) = 1+1 from rfl, iteratedDeriv_succ', iteratedDeriv_one, hE.deriv_eq, hd]
  by_cases hx' : x ≤ a <;>
    simp [Set.piecewise,hx',iteratedDeriv_succ',iteratedDeriv_zero]
