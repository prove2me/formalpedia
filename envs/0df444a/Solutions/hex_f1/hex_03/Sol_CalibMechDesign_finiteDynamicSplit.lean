-- Prove2me | solution 1 for CalibMechDesign.finiteDynamicSplit
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:44:46.749751+00:00
-- url     : https://prove2.me/submissions/cc751c67-ded1-4f3c-8e7a-1b1aec264ffb

import Definitions.hex_13.hex_a5.Def_CalibMechDesign_Dynamic
import Theorems.hex_dd.hex_1d.Thm_CalibMechDesign_finiteTwoStageMoments
import Theorems.hex_3c.hex_28.Thm_CalibMechDesign_poolFiniteBeliefs

open CalibMechDesign Finset

theorem solution {Ω Θ A : Type*} [Fintype Ω] [Fintype Θ] [Fintype A]
    (p : Ω → ℝ) (hp : p ∈ stdSimplex ℝ Ω) (f : Θ → ℝ)
    (u : A → Θ → Ω → ℝ) (a0 : A) (v : A → Θ → Ω → ℝ) :
    TwoStageImplementableWith p (fun _ => f)
      (fun μ r => LacksPUD f (payoffAt u μ.val) r ∧ ExAnteIR f (payoffAt u μ.val) a0 r) v ↔
      ∃ (n : ℕ) (w : Fin n → ℝ) (μ : Fin n → Belief Ω) (r : Fin n → Θ → Belief A),
        w ∈ stdSimplex ℝ (Fin n) ∧
        (∀ j, LacksPUD f (payoffAt u (μ j).val) (fun t => (r j t).val) ∧
          ExAnteIR f (payoffAt u (μ j).val) a0 (fun t => (r j t).val)) ∧
        (∀ ω, ∑ j, w j * (μ j).val ω = p ω) ∧
        ∀ a t ω, v a t ω = f t * ∑ j, w j * ((μ j).val ω * (r j t).val a) := by
  classical
  let C (μ : Belief Ω) (r : Θ → A → ℝ) := LacksPUD f (payoffAt u μ.val) r ∧ ExAnteIR f (payoffAt u μ.val) a0 r
  have hclosed : IsClosed {x : Belief Ω × (Θ → Belief A) | C x.1 (fun t => (x.2 t).val)} := by
    have h1 (ω : Ω) : Continuous (fun z : Belief Ω × (Θ → Belief A) => z.1.val ω) :=
      (continuous_apply ω).comp (continuous_subtype_val.comp continuous_fst)
    have h2 (t : Θ) (a : A) : Continuous (fun z : Belief Ω × (Θ → Belief A) => (z.2 t).val a) :=
      (continuous_apply a).comp (continuous_subtype_val.comp ((continuous_apply t).comp continuous_snd))
    unfold C LacksPUD ExAnteIR payoffAt
    simp only [Set.setOf_and,Set.setOf_forall]
    apply IsClosed.inter
    · apply isClosed_iInter; intro σ; apply isClosed_iInter; intro _
      exact isClosed_le (by fun_prop) (by fun_prop)
    · exact isClosed_le (by fun_prop) (by fun_prop)
  constructor
  · exact finiteTwoStageMoments p hp _ C hclosed v
  rintro ⟨n,w,μ,r,hw,hr,hp',hv⟩
  have hconv (q : Belief Ω) : Convex ℝ {r | C q r} := by
    intro x hx y hy c d hc hd hcd
    let V := payoffAt u q.val
    let EU (r : Θ → A → ℝ) := ∑ t, f t * ∑ a, r t a * V a t
    let DU (σ : Θ → Θ → ℝ) (r : Θ → A → ℝ) := ∑ t, f t * ∑ j, σ t j * ∑ a, r j a * V a t
    have eEU : EU (c • x + d • y) = c * EU x + d * EU y := by
      simp only [EU,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_add,sum_add_distrib,mul_sum]
      congr 1 <;> apply sum_congr rfl <;> intro t _ <;> apply sum_congr rfl <;> intro a _ <;> ring
    have eDU (σ) : DU σ (c • x + d • y) = c * DU σ x + d * DU σ y := by
      simp only [DU,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_add,sum_add_distrib,mul_sum]
      congr 1 <;> apply sum_congr rfl <;> intro t _ <;> apply sum_congr rfl <;> intro j _ <;> apply sum_congr rfl <;> intro a _ <;> ring
    constructor
    · intro σ hσ
      change DU σ _ ≤ EU _; rw [eDU,eEU]
      exact add_le_add (mul_le_mul_of_nonneg_left (hx.1 σ hσ) hc) (mul_le_mul_of_nonneg_left (hy.1 σ hσ) hd)
    · let z := ∑ t, f t * V a0 t
      change z ≤ EU _; rw [eEU]
      calc
        z = c * z + d * z := by rw [← add_mul,hcd,one_mul]
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hx.2 hc) (mul_le_mul_of_nonneg_left hy.2 hd)
  have h := poolFiniteBeliefs p hp (fun _ => f) a0 C hconv w hw μ (fun j t => (r j t).val)
      (fun j t => (r j t).property) (fun j _ => hr j) hp'
  simpa only [funext fun a => funext fun t => funext (hv a t)] using h
