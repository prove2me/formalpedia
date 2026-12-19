-- Prove2me | solution 1 for Gram.Optimal.unique
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-19T08:44:49.25284+00:00
-- url     : https://prove2.me/submissions/bccda0ff-0072-4aaa-8312-78f91f162716

import Mathlib
import Definitions.hex_52.hex_4d.Def_GramFrameFiniteModel
set_option autoImplicit false
open Gram
open Finset

namespace Gram.UQ
variable {I S T : Type} [Fintype I] [Fintype S] [Fintype T]

lemma form_eq {n : ℕ} (p : S → ℝ) (X : S → I → ℝ) (x : I → ℝ) :
    form n p X x = ∑ f : Fin n → I, moment n p X f * feature x f := by
  unfold form moment
  have h1 : ∀ s, dot (X s) x ^ n = ∑ f : Fin n → I, feature (X s) f * feature x f := by
    intro s
    unfold dot feature
    have : dot (X s) x ^ n = ∏ _j : Fin n, ∑ i, X s i * x i := by
      simp [dot]
    rw [show (∑ i, X s i * x i) ^ n = _ from this]
    rw [Finset.prod_univ_sum]
    simp [Finset.prod_mul_distrib, Fintype.piFinset_univ]
  simp_rw [h1, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun s _ => by ring

theorem main {k : ℕ} {l b d : I → ℝ} {p : S → ℝ} {X : S → I → ℝ}
    {q : T → ℝ} {Y : T → I → ℝ} {L M : ℝ} (hk : 2 ≤ k)
    (h : Optimal k l b L p X) (g : Optimal k l d M q Y) :
    L = M ∧ b = d ∧ moment (2*k) p X = moment (2*k) q Y := by
  obtain ⟨_, _, cb, fb, eb, ub⟩ := h
  obtain ⟨_, _, cd, fd, ed, ud⟩ := g
  have h1 := (ub T q Y fd)
  have h2 := (ud S p X fb)
  have hLM : L = M := by
    have a := h1.1; have c := h2.1
    rw [ed] at a; rw [eb] at c; linarith
  have hm : moment (2*k) p X = moment (2*k) q Y := by
    apply (h2.2.1).1
    rw [eb, hLM]
  refine ⟨hLM, ?_, hm⟩
  have hform : ∀ x, form (2*k) p X x = form (2*k) q Y x := by
    intro x; rw [form_eq, form_eq, hm]
  have hpos : 0 < L := cb.positive
  have hrad : ∀ x, rad b x ^ k = rad d x ^ k := by
    intro x
    have e1 := cb.polynomial x
    have e2 := cd.polynomial x
    rw [hform] at e1
    rw [e1, hLM] at e2 
    rw [hLM] at hpos
    have := mul_left_cancel₀ hpos.ne' e2
    exact this
  have hk0 : k ≠ 0 := by omega
  have hr : ∀ x, rad b x = rad d x := fun x =>
    ((pow_left_inj₀ (cb.radius x) (cd.radius x) hk0).1 (hrad x))
  classical
  funext i
  have := hr (Pi.single i 1)
  simpa [rad, Pi.single_apply] using this
end Gram.UQ

theorem solution {I S T : Type} [Fintype I] [Fintype S] [Fintype T]
    {k : ℕ} {l b d : I → ℝ} {p : S → ℝ} {X : S → I → ℝ}
    {q : T → ℝ} {Y : T → I → ℝ} {L M : ℝ} (hk : 2 ≤ k)
    (h : Gram.Optimal k l b L p X) (g : Gram.Optimal k l d M q Y) :
    L = M ∧ b = d ∧ Gram.moment (2*k) p X = Gram.moment (2*k) q Y :=
  Gram.UQ.main hk h g
