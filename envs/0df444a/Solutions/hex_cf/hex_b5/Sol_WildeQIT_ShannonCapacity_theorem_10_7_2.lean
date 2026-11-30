-- Prove2me | solution 1 for WildeQIT.ShannonCapacity.theorem_10_7_2
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T08:43:21.090045+00:00
-- url     : https://prove2.me/submissions/e4906e08-a65d-4b2a-86be-b7a2e7f228d0

import Definitions.hex_1f.hex_8c.Def_WildeQIT_IsMarkovChain
import Definitions.hex_21.hex_5d.Def_WildeQIT_mutualInfo
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
namespace WCB
open WildeQIT

theorem logb_term {a b : ℝ} : a * Real.logb 2 b = (a * Real.log b) / Real.log 2 := by
  unfold Real.logb; ring

/-- Gibbs inequality. -/
theorem gibbs {ι : Type*} [Fintype ι] (a b : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (sa : ∑ i, a i = 1) (sb : ∑ i, b i ≤ 1) (supp : ∀ i, 0 < a i → 0 < b i) :
    ∑ i, a i * Real.log (b i) ≤ ∑ i, a i * Real.log (a i) := by
  have : ∀ i, a i * Real.log (b i) - a i * Real.log (a i) ≤ b i - a i := by
    intro i
    rcases (ha i).eq_or_lt with h | h
    · rw [← h]; simpa using hb i
    have hbi := supp i h
    have l := Real.log_le_sub_one_of_pos (div_pos hbi h)
    rw [Real.log_div hbi.ne' h.ne'] at l
    have := mul_le_mul_of_nonneg_left l h.le
    rw [mul_sub, mul_sub, mul_one, mul_div_cancel₀ _ h.ne'] at this
    exact this
  have s := Finset.sum_le_sum (s := Finset.univ) (fun i _ => this i)
  simp only [Finset.sum_sub_distrib] at s
  linarith

theorem gibbsb {ι : Type} [Fintype ι] (a : FinDist ι) (b : ι → ℝ) (hb : ∀ i, 0 ≤ b i)
    (sb : ∑ i, b i ≤ 1) (supp : ∀ i, 0 < a.prob i → 0 < b i) :
    entropy a ≤ -∑ i, a.prob i * Real.logb 2 (b i) := by
  unfold entropy
  refine neg_le_neg ?_
  simp only [logb_term, ← Finset.sum_div]
  exact div_le_div_of_nonneg_right (gibbs a.prob b a.nonneg hb a.sum_eq_one sb supp) (Real.log_nonneg one_le_two)

variable {α β : Type} [Fintype α] [Fintype β]

theorem le_fst (p : FinDist (α × β)) (x : α) (y : β) : p.prob (x, y) ≤ ∑ y, p.prob (x, y) :=
  Finset.single_le_sum (f := fun y => p.prob (x, y)) (fun _ _ => p.nonneg _) (Finset.mem_univ y)

theorem le_snd (p : FinDist (α × β)) (x : α) (y : β) : p.prob (x, y) ≤ ∑ x, p.prob (x, y) :=
  Finset.single_le_sum (f := fun x => p.prob (x, y)) (fun _ _ => p.nonneg _) (Finset.mem_univ x)

theorem sum_fst (p : FinDist (α × β)) (f : α → ℝ) : ∑ z : α × β, p.prob z * f z.1 = ∑ x, p.fst.prob x * f x := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl (fun x _ => by rw [FinDist.fst_prob, Finset.sum_mul])

theorem sum_snd (p : FinDist (α × β)) (f : β → ℝ) : ∑ z : α × β, p.prob z * f z.2 = ∑ y, p.snd.prob y * f y := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  exact Finset.sum_congr rfl (fun y _ => by rw [FinDist.snd_prob, Finset.sum_mul])

theorem chain (p : FinDist (α × β)) : condEntropy p = entropy p - entropy p.snd := by
  unfold condEntropy entropy
  have term : ∀ x y, p.prob (x, y) * Real.logb 2 (p.prob (x, y) / p.snd.prob y)
      = p.prob (x, y) * Real.logb 2 (p.prob (x, y)) - p.prob (x, y) * Real.logb 2 (p.snd.prob y) := by
    intro x y
    rcases (p.nonneg (x, y)).eq_or_lt with h | h
    · rw [← h]; simp
    have : 0 < p.snd.prob y := lt_of_lt_of_le h (le_snd p x y)
    rw [Real.logb_div h.ne' this.ne', mul_sub]
  simp only [term, Finset.sum_sub_distrib]
  rw [Fintype.sum_prod_type, ← Fintype.sum_prod_type' (fun x y => p.prob (x, y) * Real.logb 2 (p.snd.prob y)),
    sum_snd p (fun y => Real.logb 2 (p.snd.prob y))]
  ring

theorem subadd (p : FinDist (α × β)) : entropy p ≤ entropy p.fst + entropy p.snd := by
  have pos : ∀ z : α × β, 0 < p.prob z → 0 < p.fst.prob z.1 ∧ 0 < p.snd.prob z.2 :=
    fun z h => ⟨lt_of_lt_of_le h (le_fst p z.1 z.2), lt_of_lt_of_le h (le_snd p z.1 z.2)⟩
  refine (gibbsb p (fun z => p.fst.prob z.1 * p.snd.prob z.2) (fun z => mul_nonneg (p.fst.nonneg _) (p.snd.nonneg _))
    (le_of_eq ((p.fst.prod p.snd).sum_eq_one)) (fun z h => mul_pos (pos z h).1 (pos z h).2)).trans (le_of_eq ?_)
  have t : ∀ z, p.prob z * Real.logb 2 (p.fst.prob z.1 * p.snd.prob z.2)
      = p.prob z * Real.logb 2 (p.fst.prob z.1) + p.prob z * Real.logb 2 (p.snd.prob z.2) := by
    intro z
    rcases (p.nonneg z).eq_or_lt with h | h
    · rw [← h]; simp
    rw [Real.logb_mul (pos z h).1.ne' (pos z h).2.ne', mul_add]
  simp only [t, Finset.sum_add_distrib]
  rw [sum_fst p (fun x => Real.logb 2 (p.fst.prob x)), sum_snd p (fun y => Real.logb 2 (p.snd.prob y))]
  unfold entropy
  ring

end WCB
end

/-!
Wilde, *From Classical to Quantum Shannon Theory*, arXiv:1106.1445v8, Theorem 10.7.2, p. 302.
-/

namespace WildeQIT.ShannonCapacity

/-- **Theorem 10.7.2 (Data-Processing Inequality)** (Wilde, arXiv:1106.1445v8, p. 302,
eq. (10.56)). If `X → Y → Z` is a Markov chain, then `I(X;Y) ≥ I(X;Z)`.

**Formalization Note.** Alphabets are finite types; a triple `(X, Y, Z)` is represented by its
joint law `p` on `α × β × γ` = `α × (β × γ)`. The Markov chain is the published
`IsMarkovChain` (`p(x,y,z) p_Y(y) = p_{XY}(x,y) p_{YZ}(y,z)`, the division-free form of
(10.55)); `I(X;Y)` and `I(X;Z)` are the published `mutualInfo` of the marginals `p_{XY}` and
`p_{XZ}`, in bits. The same statement is drafted as `WildeQIT.PinskerRefined.theorem_10_7_2`
in mission VI; it is restated here because drafts cannot import drafts. -/
theorem _root_.solution {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (p : FinDist (α × β × γ)) (hp : p.IsMarkovChain) :
    mutualInfo p.margXZ ≤ mutualInfo p.margXY  := by
  classical
  have mi : ∀ {a b : Type} [Fintype a] [Fintype b] (q : WildeQIT.FinDist (a × b)),
      WildeQIT.mutualInfo q = WildeQIT.entropy q.fst + WildeQIT.entropy q.snd - WildeQIT.entropy q := by
    intro a b _ _ q
    unfold WildeQIT.mutualInfo
    rw [WCB.chain]; ring
  -- marginals
  set q := p.margXY with hq
  set s := p.margXZ with hs
  set t := p.margYZ with ht
  have qv : ∀ x y, q.prob (x, y) = ∑ z, p.prob (x, y, z) := by
    intro x y; rfl
  have sv : ∀ x z, s.prob (x, z) = ∑ y, p.prob (x, y, z) := by
    intro x z; rfl
  have tv : ∀ y z, t.prob (y, z) = ∑ x, p.prob (x, y, z) := by
    intro y z; rfl
  have fx : s.fst.prob = q.fst.prob := by
    funext x
    simp only [WildeQIT.FinDist.fst_prob, sv, qv]
    exact Finset.sum_comm
  have yy : t.fst.prob = q.snd.prob := by
    funext y
    simp only [WildeQIT.FinDist.fst_prob, WildeQIT.FinDist.snd_prob, tv, qv]
    exact Finset.sum_comm
  have zz : t.snd.prob = s.snd.prob := by
    funext z
    simp only [WildeQIT.FinDist.snd_prob, tv, sv]
    exact Finset.sum_comm
  have e1 : WildeQIT.entropy s.fst = WildeQIT.entropy q.fst := by unfold WildeQIT.entropy; rw [fx]
  have e2 : WildeQIT.entropy t.fst = WildeQIT.entropy q.snd := by unfold WildeQIT.entropy; rw [yy]
  -- positivity
  have pos : ∀ x y z, 0 < p.prob (x, y, z) → 0 < q.prob (x, y) ∧ 0 < s.prob (x, z) ∧ 0 < t.prob (y, z) ∧ 0 < q.snd.prob y ∧ 0 < s.snd.prob z := by
    intro x y z h
    have a : 0 < q.prob (x, y) := by
      rw [qv]; exact lt_of_lt_of_le h (Finset.single_le_sum (f := fun z => p.prob (x, y, z)) (fun _ _ => p.nonneg _) (Finset.mem_univ z))
    have b : 0 < s.prob (x, z) := by
      rw [sv]; exact lt_of_lt_of_le h (Finset.single_le_sum (f := fun y => p.prob (x, y, z)) (fun _ _ => p.nonneg _) (Finset.mem_univ y))
    have c : 0 < t.prob (y, z) := by
      rw [tv]; exact lt_of_lt_of_le h (Finset.single_le_sum (f := fun x => p.prob (x, y, z)) (fun _ _ => p.nonneg _) (Finset.mem_univ x))
    exact ⟨a, b, c, lt_of_lt_of_le a (WCB.le_snd q x y), lt_of_lt_of_le b (WCB.le_snd s x z)⟩
  have markov : ∀ x y z, p.prob (x, y, z) * q.snd.prob y = q.prob (x, y) * t.prob (y, z) := hp
  -- push sums over the triple to marginals
  have mq : ∀ f : α × β → ℝ, ∑ w : α × β × γ, p.prob w * f (w.1, w.2.1) = ∑ u, q.prob u * f u := by
    intro f
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [qv, Finset.sum_mul]
  have ms : ∀ f : α × γ → ℝ, ∑ w : α × β × γ, p.prob w * f (w.1, w.2.2) = ∑ u, s.prob u * f u := by
    intro f
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    rw [sv, Finset.sum_mul]
  have mt : ∀ f : β × γ → ℝ, ∑ w : α × β × γ, p.prob w * f w.2 = ∑ u, t.prob u * f u := by
    intro f
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    obtain ⟨y, z⟩ := u
    rw [tv, Finset.sum_mul]
  have my : ∀ f : β → ℝ, ∑ w : α × β × γ, p.prob w * f w.2.1 = ∑ y, q.snd.prob y * f y := by
    intro f
    rw [← WCB.sum_snd q f]
    exact mq (fun u => f u.2)
  have mz : ∀ f : γ → ℝ, ∑ w : α × β × γ, p.prob w * f w.2.2 = ∑ z, s.snd.prob z * f z := by
    intro f
    rw [← WCB.sum_snd s f]
    exact ms (fun u => f u.2)
  -- entropy of the triple through the Markov property
  have Hp : WildeQIT.entropy p = WildeQIT.entropy q + WildeQIT.entropy t - WildeQIT.entropy q.snd := by
    have term : ∀ w : α × β × γ, p.prob w * Real.logb 2 (p.prob w)
        = p.prob w * Real.logb 2 (q.prob (w.1, w.2.1)) + p.prob w * Real.logb 2 (t.prob w.2) - p.prob w * Real.logb 2 (q.snd.prob w.2.1) := by
      rintro ⟨x, y, z⟩
      rcases (p.nonneg (x, y, z)).eq_or_lt with h | h
      · rw [← h]; simp
      obtain ⟨a, b, c, d, e⟩ := pos x y z h
      have : p.prob (x, y, z) = q.prob (x, y) * t.prob (y, z) / q.snd.prob y := by
        rw [eq_div_iff d.ne']; exact markov x y z
      have l : Real.logb 2 (p.prob (x, y, z)) = Real.logb 2 (q.prob (x, y)) + Real.logb 2 (t.prob (y, z)) - Real.logb 2 (q.snd.prob y) := by
        conv_lhs => rw [this]
        rw [Real.logb_div (mul_pos a c).ne' d.ne', Real.logb_mul a.ne' c.ne']
      show _ = _ * Real.logb 2 (q.prob (x, y)) + _ * Real.logb 2 (t.prob (y, z)) - _ * Real.logb 2 (q.snd.prob y)
      rw [l]; ring
    unfold WildeQIT.entropy
    rw [Finset.sum_congr rfl (fun w _ => term w), Finset.sum_sub_distrib, Finset.sum_add_distrib,
      mq (fun u => Real.logb 2 (q.prob u)), mt (fun u => Real.logb 2 (t.prob u)), my (fun y => Real.logb 2 (q.snd.prob y))]
    ring
  -- strong subadditivity
  have ssa : WildeQIT.entropy p ≤ WildeQIT.entropy s + WildeQIT.entropy t - WildeQIT.entropy s.snd := by
    set b : α × β × γ → ℝ := fun w => s.prob (w.1, w.2.2) * t.prob w.2 / s.snd.prob w.2.2 with hb
    have bnn : ∀ w, 0 ≤ b w := fun w => div_nonneg (mul_nonneg (s.nonneg _) (t.nonneg _)) (s.snd.nonneg _)
    have bsum : ∑ w, b w ≤ 1 := by
      have e : ∑ w, b w = ∑ z, ∑ x, ∑ y, s.prob (x, z) * t.prob (y, z) / s.snd.prob z := by
        rw [Fintype.sum_prod_type]
        have : ∀ x, ∑ u : β × γ, b (x, u) = ∑ z, ∑ y, s.prob (x, z) * t.prob (y, z) / s.snd.prob z := by
          intro x; rw [Fintype.sum_prod_type, Finset.sum_comm]
        rw [Finset.sum_congr rfl (fun x _ => this x), Finset.sum_comm]
      rw [e, ← s.snd.sum_eq_one]
      refine Finset.sum_le_sum (fun z _ => ?_)
      have inner : ∑ x, ∑ y, s.prob (x, z) * t.prob (y, z) / s.snd.prob z
          = (∑ x, s.prob (x, z)) * (∑ y, t.prob (y, z)) / s.snd.prob z := by
        rw [Finset.sum_mul_sum, Finset.sum_div]
        exact Finset.sum_congr rfl (fun x _ => (Finset.sum_div _ _ _).symm)
      have a : ∑ x, s.prob (x, z) = s.snd.prob z := rfl
      have c : ∑ y, t.prob (y, z) = s.snd.prob z := by
        rw [← zz]; rfl
      rw [inner, a, c]
      rcases eq_or_ne (s.snd.prob z) 0 with h | h
      · rw [h]; simp
      · rw [mul_div_cancel_right₀ _ h]
    refine (WCB.gibbsb p b bnn bsum (fun w h => ?_)).trans (le_of_eq ?_)
    · obtain ⟨x, y, z⟩ := w
      obtain ⟨_, b1, c, _, e⟩ := pos x y z h
      exact div_pos (mul_pos b1 c) e
    have term : ∀ w : α × β × γ, p.prob w * Real.logb 2 (b w)
        = p.prob w * Real.logb 2 (s.prob (w.1, w.2.2)) + p.prob w * Real.logb 2 (t.prob w.2) - p.prob w * Real.logb 2 (s.snd.prob w.2.2) := by
      rintro ⟨x, y, z⟩
      rcases (p.nonneg (x, y, z)).eq_or_lt with h | h
      · rw [← h]; simp
      obtain ⟨_, b1, c, _, e⟩ := pos x y z h
      have l : Real.logb 2 (b (x, y, z)) = Real.logb 2 (s.prob (x, z)) + Real.logb 2 (t.prob (y, z)) - Real.logb 2 (s.snd.prob z) := by
        simp only [hb]
        rw [Real.logb_div (mul_pos b1 c).ne' e.ne', Real.logb_mul b1.ne' c.ne']
      show _ = _ * Real.logb 2 (s.prob (x, z)) + _ * Real.logb 2 (t.prob (y, z)) - _ * Real.logb 2 (s.snd.prob z)
      rw [l]; ring
    rw [Finset.sum_congr rfl (fun w _ => term w), Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ms (fun u => Real.logb 2 (s.prob u)), mt (fun u => Real.logb 2 (t.prob u)), mz (fun z => Real.logb 2 (s.snd.prob z))]
    unfold WildeQIT.entropy
    ring
  rw [mi q, mi s, e1]
  rw [Hp] at ssa
  linarith


end WildeQIT.ShannonCapacity

