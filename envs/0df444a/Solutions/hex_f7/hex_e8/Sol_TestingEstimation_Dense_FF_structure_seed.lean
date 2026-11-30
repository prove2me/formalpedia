-- Prove2me | solution 1 for TestingEstimation.Dense.FF.structure_seed
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:14:04.102931+00:00
-- url     : https://prove2.me/submissions/ffa47b12-0027-41ed-9692-1beff7f2ab2f

import Theorems.hex_8b.hex_17.Thm_TestingEstimation_Dense_FF_kernel_concentration

noncomputable section
open TestingEstimation.Dense

namespace G2SS

theorem mean_equiv {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) (f : β → ℝ) :
    mean (fun a => f (e a)) = mean f := by
  unfold mean
  rw [Equiv.sum_comp e f, Fintype.card_congr e]

theorem mean_prod {α β : Type} [Fintype α] [Fintype β] (g : α × β → ℝ) :
    mean g = mean (fun a => mean (fun b => g (a, b))) := by
  unfold mean
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← Finset.sum_div, div_div,
    mul_comm]

theorem mean_const {α : Type} [Fintype α] [Nonempty α] (c : ℝ) :
    mean (fun _ : α => c) = c := by
  unfold mean
  have : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

theorem mean_mono {α : Type} [Fintype α] (f g : α → ℝ) (h : ∀ a, f a ≤ g a) :
    mean f ≤ mean g := by
  unfold mean
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun a _ => h a)) (Nat.cast_nonneg _)

theorem mean_le_const {α : Type} [Fintype α] [Nonempty α] (f : α → ℝ) (c : ℝ)
    (h : ∀ a, f a ≤ c) : mean f ≤ c := by
  calc mean f ≤ mean (fun _ : α => c) := mean_mono _ _ h
    _ = c := mean_const c

theorem mean_nonneg {α : Type} [Fintype α] (f : α → ℝ) (h : ∀ a, 0 ≤ f a) : 0 ≤ mean f := by
  unfold mean
  exact div_nonneg (Finset.sum_nonneg (fun a _ => h a)) (Nat.cast_nonneg _)

theorem mean_add {α : Type} [Fintype α] (f g : α → ℝ) :
    mean (fun a => f a + g a) = mean f + mean g := by
  unfold mean
  rw [Finset.sum_add_distrib, add_div]

theorem mean_sub {α : Type} [Fintype α] (f g : α → ℝ) :
    mean (fun a => f a - g a) = mean f - mean g := by
  unfold mean
  rw [Finset.sum_sub_distrib, sub_div]

theorem mean_sum {α ι : Type} [Fintype α] [Fintype ι] (f : ι → α → ℝ) :
    mean (fun a => ∑ j, f j a) = ∑ j, mean (f j) := by
  unfold mean
  rw [Finset.sum_comm, Finset.sum_div]

theorem mean_swap {α β : Type} [Fintype α] [Fintype β] (f : α → β → ℝ) :
    mean (fun a => mean (fun b => f a b)) = mean (fun b => mean (fun a => f a b)) := by
  rw [← mean_prod (fun p : α × β => f p.1 p.2), ← mean_prod (fun p : β × α => f p.2 p.1)]
  exact (mean_equiv (Equiv.prodComm β α) (fun p : α × β => f p.1 p.2)).symm

theorem mean_smul {α : Type} [Fintype α] (c : ℝ) (f : α → ℝ) :
    mean (fun a => c * f a) = c * mean f := by
  unfold mean; rw [← Finset.mul_sum, mul_div_assoc]

theorem sum_eq_card_mul_mean {α : Type} [Fintype α] [Nonempty α] (f : α → ℝ) :
    ∑ a, f a = (Fintype.card α : ℝ) * mean f := by
  unfold mean
  have : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

theorem piSplitAt_update {ι : Type} [DecidableEq ι] {β : ι → Type} (t : ι)
    (w z : β t) (r : ∀ j : {j // j ≠ t}, β j) :
    Function.update ((Equiv.piSplitAt t β).symm (w, r)) t z = (Equiv.piSplitAt t β).symm (z, r) := by
  funext j
  by_cases h : j = t
  · subst h; simp [Equiv.piSplitAt_symm_apply]
  · simp [Equiv.piSplitAt_symm_apply, h]

theorem mean_resample {ι : Type} [Fintype ι] [DecidableEq ι] {β : ι → Type}
    [∀ i, Fintype (β i)] [∀ i, Nonempty (β i)] (t : ι) (g : (∀ i, β i) → ℝ) :
    mean (fun Y : (∀ i, β i) => mean (fun z : β t => g (Function.update Y t z))) = mean g := by
  let e := Equiv.piSplitAt t β
  have h1 : mean (fun Y : (∀ i, β i) => mean (fun z : β t => g (Function.update Y t z))) =
      mean (fun p : β t × (∀ j : {j // j ≠ t}, β j) =>
        mean (fun z : β t => g (Function.update (e.symm p) t z))) :=
    (mean_equiv e.symm (fun Y => mean (fun z : β t => g (Function.update Y t z)))).symm
  have h2 : mean g = mean (fun p : β t × (∀ j : {j // j ≠ t}, β j) => g (e.symm p)) :=
    (mean_equiv e.symm g).symm
  rw [h1, h2, mean_prod, mean_prod]
  simp only [e, piSplitAt_update]
  simp_rw [mean_const]
  rw [mean_swap]

theorem mean_resample' {ι : Type} [Fintype ι] [DecidableEq ι] {β : ι → Type}
    [∀ i, Fintype (β i)] [∀ i, Nonempty (β i)] (t : ι) (R : (∀ i, β i) → β t → ℝ)
    (hR : ∀ Y w z, R (Function.update Y t w) z = R Y z) :
    mean (fun Y : (∀ i, β i) => R Y (Y t)) = mean (fun Y => mean (fun z => R Y z)) := by
  rw [← mean_resample t (fun Y => R Y (Y t))]
  congr 1; funext Y; congr 1; funext z
  simp [hR]

theorem sum_subtype_pi {k N : ℕ} (q : Fin N → Prop) [DecidablePred q]
    (G : (Fin k → Fin N) → ℝ) :
    ∑ x : Fin k → {p // q p}, G (fun r => (x r).val) =
      ∑ x : Fin k → Fin N, if (∀ r, q (x r)) then G x else 0 := by
  classical
  calc ∑ x : Fin k → {p // q p}, G (fun r => (x r).val)
      = ∑ x : {f : Fin k → Fin N // ∀ r, q (f r)}, G x.val :=
        Fintype.sum_equiv (Equiv.subtypePiEquivPi).symm _ _ (fun x => rfl)
    _ = ∑ x ∈ Finset.univ.filter (fun x : Fin k → Fin N => ∀ r, q (x r)), G x :=
        (Finset.sum_subtype _ (by simp) G).symm
    _ = _ := Finset.sum_filter _ _

theorem sum_update_coord {k N : ℕ} (j : Fin k) (p : Fin N) (q : Fin N → Prop) [DecidablePred q]
    (H : (Fin k → Fin N) → ℝ)
    (hH : ∀ i : Fin k → Fin N, i j = p → (∃ r, r ≠ j ∧ ¬ q (i r)) → H i = 0) :
    ∑ x : Fin k → Fin N, (if (∀ r, q (x r)) then H (Function.update x j p) else 0) =
      (Fintype.card {c // q c} : ℝ) * ∑ i : Fin k → Fin N, (if i j = p then H i else 0) := by
  classical
  let e := Equiv.funSplitAt j (Fin N)
  have hsplit : ∀ F : (Fin k → Fin N) → ℝ, ∑ x, F x = ∑ c : Fin N, ∑ r : {r // r ≠ j} → Fin N,
      F (e.symm (c, r)) := by
    intro F
    rw [← Fintype.sum_prod_type' (f := fun c r => F (e.symm (c, r)))]
    exact (Fintype.sum_equiv e.symm _ _ (fun _ => rfl)).symm
  have hupd : ∀ (c : Fin N) (r : {r // r ≠ j} → Fin N), Function.update (e.symm (c, r)) j p =
      e.symm (p, r) := fun c r => piSplitAt_update (β := fun _ : Fin k => Fin N) j c p r
  have hj : ∀ (c : Fin N) (r : {r // r ≠ j} → Fin N), e.symm (c, r) j = c := by
    intro c r; simp [e, Equiv.funSplitAt, Equiv.piSplitAt_symm_apply]
  have hr : ∀ (c : Fin N) (r : {r // r ≠ j} → Fin N) (r' : Fin k) (hr' : r' ≠ j),
      e.symm (c, r) r' = r ⟨r', hr'⟩ := by
    intro c r r' hr'; simp [e, Equiv.funSplitAt, Equiv.piSplitAt_symm_apply, hr']
  rw [hsplit, hsplit]

  have hL : ∀ c (r : {r // r ≠ j} → Fin N),
      (if (∀ r', q (e.symm (c, r) r')) then H (Function.update (e.symm (c, r)) j p) else 0) =
      (if q c then H (e.symm (p, r)) else 0) := by
    intro c r
    rw [hupd]
    by_cases hc : q c
    · by_cases hall : ∀ r' : {r // r ≠ j}, q (r r')
      · rw [if_pos, if_pos hc]
        intro r'
        by_cases h' : r' = j
        · rw [h', hj]; exact hc
        · rw [hr c r r' h']; exact hall ⟨r', h'⟩
      · push Not at hall
        obtain ⟨r0, hr0⟩ := hall
        have : H (e.symm (p, r)) = 0 := by
          apply hH _ (hj p r)
          exact ⟨r0.val, r0.property, by rw [hr p r r0.val r0.property]; exact hr0⟩
        rw [this]; simp
    · rw [if_neg hc, if_neg]
      intro hall; exact hc (by have := hall j; rwa [hj] at this)
  simp_rw [hL]
  have hR : ∀ c (r : {r // r ≠ j} → Fin N),
      (if e.symm (c, r) j = p then H (e.symm (c, r)) else 0) =
      (if c = p then H (e.symm (p, r)) else 0) := by
    intro c r
    rw [hj]
    by_cases hc : c = p
    · subst hc; simp
    · simp [hc]
  simp_rw [hR]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [Finset.sum_ite_eq' Finset.univ p]
  simp only [Finset.mem_univ, if_true]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
  rw [nsmul_eq_mul]
  congr 1
  rw [Fintype.card_subtype]

end G2SS

noncomputable section
open TestingEstimation.Dense

namespace G2SS

section defs
variable {X A : Type} {k N T σ : ℕ}

def vb (b : Fin N → Fin T) (P : (Fin k → X) → (Fin k → A) → ℝ) (u : Fin N → X)
    (φ : Fin N → A) : ℝ :=
  mean (fun i : Fin k → Fin N => if Function.Injective (b ∘ i) then P (u ∘ i) (φ ∘ i) else 0)

def loc (b : Fin N → Fin T) (P : (Fin k → X) → (Fin k → A) → ℝ) (u : Fin N → X)
    (φ : Fin N → A) (p : Fin N) (a : A) (j : Fin k) (x : Fin k → Fin N) : ℝ :=
  if Function.Injective (b ∘ Function.update x j p) then
    P (u ∘ Function.update x j p) (Function.update (φ ∘ x) j a) else 0

def hF (b : Fin N → Fin T) (P : (Fin k → X) → (Fin k → A) → ℝ) (u : Fin N → X)
    (φ : Fin N → A) (t : Fin T) (p : Fin N) (a : A) : ℝ :=
  (1 / (k:ℝ)) * ∑ j, mean (fun x : Fin k → {q // b q ≠ t} => loc b P u φ p a j (fun r => (x r).val))

def hS (b : Fin N → Fin T) (P : (Fin k → X) → (Fin k → A) → ℝ) (u : Fin N → X)
    (φ : Fin N → A) (t : Fin T) (y : Fin σ → {q // b q ≠ t}) (p : Fin N) (a : A) : ℝ :=
  (1 / (k:ℝ)) * ∑ j, mean (fun i : Fin k → Fin σ => loc b P u φ p a j (fun r => (y (i r)).val))

end defs

theorem card_mul_mean {α : Type} [Fintype α] (f : α → ℝ) :
    (Fintype.card α : ℝ) * mean f = ∑ a, f a := by
  unfold mean
  by_cases h : (Fintype.card α : ℝ) = 0
  · have : IsEmpty α := by
      rw [← Fintype.card_eq_zero_iff]; exact_mod_cast h
    simp
  · field_simp

variable {X A : Type} [Fintype X] [Fintype A] {k N T : ℕ}

theorem loc_eq (b : Fin N → Fin T) (P : (Fin k → X) → (Fin k → A) → ℝ) (u : Fin N → X)
    (φ : Fin N → A) (p : Fin N) (a : A) (j : Fin k) (x : Fin k → Fin N) :
    loc b P u φ p a j x =
      (fun i : Fin k → Fin N => if Function.Injective (b ∘ i) then
        P (u ∘ i) (Function.update (φ ∘ i) j a) else 0) (Function.update x j p) := by
  unfold loc
  simp only [Function.comp_update, Function.update_idem]

theorem block_sum (b : Fin N → Fin T) (P : (Fin k → X) → (Fin k → A) → ℝ) (u : Fin N → X)
    (φ : Fin N → A) (t : Fin T) (p : Fin N) (hp : b p = t) (a : A) (j : Fin k)
    [Nonempty {q // b q ≠ t}] :
    (Fintype.card {q // b q ≠ t} : ℝ) *
      ∑ i : Fin k → Fin N, (if i j = p then
        (if Function.Injective (b ∘ i) then P (u ∘ i) (Function.update (φ ∘ i) j a) else 0) else 0)
      = (Fintype.card {q // b q ≠ t} : ℝ) ^ k *
        mean (fun x : Fin k → {q // b q ≠ t} => loc b P u φ p a j (fun r => (x r).val)) := by
  classical
  have h1 := sum_update_coord j p (fun q => b q ≠ t)
    (fun i : Fin k → Fin N => if Function.Injective (b ∘ i) then
        P (u ∘ i) (Function.update (φ ∘ i) j a) else 0) (by
      intro i hij ⟨r, hr, hq⟩
      rw [if_neg]
      intro hinj
      apply hr
      apply hinj
      simp only [Function.comp, hij, hp]
      push Not at hq
      exact hq)
  rw [← h1]
  have h2 := sum_subtype_pi (k := k) (fun q => b q ≠ t) (fun x => loc b P u φ p a j x)
  have hc : (Fintype.card (Fin k → {q // b q ≠ t}) : ℝ) = (Fintype.card {q // b q ≠ t} : ℝ) ^ k := by
    simp
  rw [← hc, card_mul_mean, h2]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [loc_eq]

theorem block_sum' (b : Fin N → Fin T) (P : (Fin k → X) → (Fin k → A) → ℝ) (u : Fin N → X)
    (φ : Fin N → A) (t : Fin T) (p : Fin N) (hp : b p = t) (a : A) (j : Fin k) (hk : 1 ≤ k)
    [Nonempty {q // b q ≠ t}] :
    ∑ i : Fin k → Fin N, (if i j = p then
        (if Function.Injective (b ∘ i) then P (u ∘ i) (Function.update (φ ∘ i) j a) else 0) else 0)
      = (Fintype.card {q // b q ≠ t} : ℝ) ^ (k - 1) *
        mean (fun x : Fin k → {q // b q ≠ t} => loc b P u φ p a j (fun r => (x r).val)) := by
  have h := block_sum b P u φ t p hp a j
  have hC : (0:ℝ) < (Fintype.card {q // b q ≠ t} : ℝ) := by exact_mod_cast Fintype.card_pos
  have hpow : (Fintype.card {q // b q ≠ t} : ℝ) ^ k =
      (Fintype.card {q // b q ≠ t} : ℝ) * (Fintype.card {q // b q ≠ t} : ℝ) ^ (k - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [hpow, mul_assoc] at h
  exact mul_left_cancel₀ hC.ne' h

theorem dec (b : Fin N → Fin T) (P : (Fin k → X) → (Fin k → A) → ℝ) (u : Fin N → X)
    (t : Fin T) (φ φ' : Fin N → A) (hφ : ∀ p, b p ≠ t → φ p = φ' p) (hk : 1 ≤ k)
    [Nonempty {q // b q ≠ t}] :
    (N:ℝ) ^ k * (vb b P u φ - vb b P u φ') =
      (k:ℝ) * (Fintype.card {q // b q ≠ t} : ℝ) ^ (k - 1) *
        ∑ p, (if b p = t then hF b P u φ t p (φ p) - hF b P u φ t p (φ' p) else 0) := by
  classical
  set Hterm : A → (Fin k → Fin N) → Fin k → Fin N → ℝ := fun a i j p =>
    if i j = p then
      (if Function.Injective (b ∘ i) then P (u ∘ i) (Function.update (φ ∘ i) j a) else 0) else 0
    with hHterm
  have hN : (N:ℝ) ^ k = (Fintype.card (Fin k → Fin N) : ℝ) := by simp
  unfold vb
  rw [hN, mul_sub, card_mul_mean, card_mul_mean, ← Finset.sum_sub_distrib]
  have hpt : ∀ i : Fin k → Fin N,
      ((if Function.Injective (b ∘ i) then P (u ∘ i) (φ ∘ i) else 0) -
        (if Function.Injective (b ∘ i) then P (u ∘ i) (φ' ∘ i) else 0)) =
      ∑ j, ∑ p, (if b p = t then Hterm (φ p) i j p - Hterm (φ' p) i j p else 0) := by
    intro i
    have hj : ∀ j, ∑ p, (if b p = t then Hterm (φ p) i j p - Hterm (φ' p) i j p else 0) =
        if b (i j) = t then
          ((if Function.Injective (b ∘ i) then
            P (u ∘ i) (Function.update (φ ∘ i) j (φ (i j))) else 0) -
          (if Function.Injective (b ∘ i) then
            P (u ∘ i) (Function.update (φ ∘ i) j (φ' (i j))) else 0)) else 0 := by
      intro j
      have : ∀ p, (if b p = t then Hterm (φ p) i j p - Hterm (φ' p) i j p else 0) =
          if i j = p then (if b p = t then
          ((if Function.Injective (b ∘ i) then
            P (u ∘ i) (Function.update (φ ∘ i) j (φ p)) else 0) -
          (if Function.Injective (b ∘ i) then
            P (u ∘ i) (Function.update (φ ∘ i) j (φ' p)) else 0)) else 0) else 0 := by
        intro p
        by_cases h1 : i j = p
        · simp [hHterm, h1]
        · simp [hHterm, h1]
      simp_rw [this]
      rw [Finset.sum_ite_eq Finset.univ (i j)]
      simp
    simp_rw [hj]
    by_cases hinj : Function.Injective (b ∘ i)
    · simp only [hinj, if_true]
      by_cases hex : ∃ j0, b (i j0) = t
      · obtain ⟨j0, hj0⟩ := hex
        rw [Finset.sum_eq_single j0]
        · rw [if_pos hj0]
          have e1 : Function.update (φ ∘ i) j0 (φ (i j0)) = φ ∘ i := Function.update_eq_self j0 (φ ∘ i)
          have e2 : Function.update (φ ∘ i) j0 (φ' (i j0)) = φ' ∘ i := by
            funext r
            by_cases hr : r = j0
            · subst hr; simp
            · rw [Function.update_of_ne hr]
              simp only [Function.comp]
              apply hφ
              intro hbr
              apply hr
              apply hinj
              simp only [Function.comp]
              rw [hbr, hj0]
          rw [e1, e2]
        · intro j _ hjne
          rw [if_neg]
          intro hbj
          apply hjne
          apply hinj
          simp only [Function.comp]
          rw [hbj, hj0]
        · simp
      · push Not at hex
        rw [Finset.sum_eq_zero (fun j _ => by rw [if_neg (hex j)])]
        have : φ ∘ i = φ' ∘ i := by
          funext r; exact hφ _ (hex r)
        rw [this]; ring
    · simp [hinj]
  simp_rw [hpt]
  have hC : (0:ℝ) < (Fintype.card {q // b q ≠ t} : ℝ) := by exact_mod_cast Fintype.card_pos
  calc (∑ i : Fin k → Fin N, ∑ j : Fin k, ∑ p : Fin N,
        (if b p = t then Hterm (φ p) i j p - Hterm (φ' p) i j p else 0))
      = ∑ i : Fin k → Fin N, ∑ p : Fin N, ∑ j : Fin k,
        (if b p = t then Hterm (φ p) i j p - Hterm (φ' p) i j p else 0) :=
        Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
    _ = ∑ p : Fin N, ∑ i : Fin k → Fin N, ∑ j : Fin k,
        (if b p = t then Hterm (φ p) i j p - Hterm (φ' p) i j p else 0) := Finset.sum_comm
    _ = ∑ p : Fin N, ∑ j : Fin k, ∑ i : Fin k → Fin N,
        (if b p = t then Hterm (φ p) i j p - Hterm (φ' p) i j p else 0) :=
        Finset.sum_congr rfl (fun p _ => Finset.sum_comm)
    _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun p _ => ?_)
        by_cases hp : b p = t
        · simp only [if_pos hp]
          have hb : ∀ (a : A) (j : Fin k), ∑ i : Fin k → Fin N, Hterm a i j p =
              (Fintype.card {q // b q ≠ t} : ℝ) ^ (k - 1) *
                mean (fun x : Fin k → {q // b q ≠ t} => loc b P u φ p a j (fun r => (x r).val)) :=
            fun a j => block_sum' b P u φ t p hp a j hk
          simp_rw [Finset.sum_sub_distrib, hb]
          unfold hF
          rw [← Finset.mul_sum, ← Finset.mul_sum]
          have hk0 : (k:ℝ) ≠ 0 := by
            have : (0:ℝ) < k := by exact_mod_cast hk
            exact this.ne'
          field_simp
        · simp [hp]
end G2SS

noncomputable section
open TestingEstimation.Dense

namespace G2SS

section chain
variable {X A : Type} [Fintype X] [Fintype A] [Nonempty A] {k N T σ : ℕ}

def Fsc (b : Fin N → Fin T) (P : (Fin k → X) → (Fin k → A) → ℝ) (t : Fin T)
    (ypos : Fin σ → Fin N) (x : X) (w : Fin σ → X) (τ : Fin σ → A) (a : A) : ℝ :=
  (1 / (k:ℝ)) * ∑ j, mean (fun i : Fin k → Fin σ =>
    if Function.Injective (Function.update (b ∘ ypos ∘ i) j t) then
      P (Function.update (w ∘ i) j x) (Function.update (τ ∘ i) j a) else 0)

def BR (b : Fin N → Fin T) (P : (Fin k → X) → (Fin k → A) → ℝ) (t : Fin T)
    (ypos : Fin σ → Fin N) (x : X) (w : Fin σ → X) (τ : Fin σ → A) : A :=
  Classical.choose (Finite.exists_max (fun a => Fsc b P t ypos x w τ a))

theorem BR_spec (b : Fin N → Fin T) (P : (Fin k → X) → (Fin k → A) → ℝ) (t : Fin T)
    (ypos : Fin σ → Fin N) (x : X) (w : Fin σ → X) (τ : Fin σ → A) (a : A) :
    Fsc b P t ypos x w τ a ≤ Fsc b P t ypos x w τ (BR b P t ypos x w τ) :=
  Classical.choose_spec (Finite.exists_max (fun a => Fsc b P t ypos x w τ a)) a

theorem hS_eq (b : Fin N → Fin T) (P : (Fin k → X) → (Fin k → A) → ℝ) (u : Fin N → X)
    (φ : Fin N → A) (t : Fin T) (y : Fin σ → {q // b q ≠ t}) (p : Fin N) (hp : b p = t) (a : A) :
    hS b P u φ t y p a = Fsc b P t (fun r => (y r).val) (u p) (u ∘ fun r => (y r).val)
      (φ ∘ fun r => (y r).val) a := by
  unfold hS Fsc loc
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  congr 1
  funext i
  simp only [Function.comp_update, hp]
  rfl

def ypos (b : Fin N → Fin T) (Y : (t : Fin T) → Fin σ → {q // b q ≠ t}) (t : Fin T) :
    Fin σ → Fin N := fun r => (Y t r).val

def chain (b : Fin N → Fin T) (P : (Fin k → X) → (Fin k → A) → ℝ) (ψu : Fin N → A)
    (u : Fin N → X) (Y : (t : Fin T) → Fin σ → {q // b q ≠ t}) : ℕ → Fin N → A
  | 0 => ψu
  | s + 1 => fun p =>
      if (b p).val = s then
        BR b P (b p) (ypos b Y (b p)) (u p) (u ∘ ypos b Y (b p)) (chain b P ψu u Y s ∘ ypos b Y (b p))
      else chain b P ψu u Y s p

variable (b : Fin N → Fin T) (P : (Fin k → X) → (Fin k → A) → ℝ) (ψu : Fin N → A) (u : Fin N → X)

theorem chain_indep (Y : (t : Fin T) → Fin σ → {q // b q ≠ t}) (t : Fin T) (z : Fin σ → {q // b q ≠ t}) :
    ∀ s, s ≤ t.val → chain b P ψu u (Function.update Y t z) s = chain b P ψu u Y s := by
  intro s
  induction s with
  | zero => intro _; rfl
  | succ s ih =>
    intro hs
    funext p
    simp only [chain]
    have ih' := ih (by omega)
    rw [ih']
    by_cases hp : (b p).val = s
    · rw [if_pos hp, if_pos hp]
      have hne : b p ≠ t := by intro h; rw [h] at hp; omega
      unfold ypos
      rw [Function.update_of_ne hne]
    · rw [if_neg hp, if_neg hp]

theorem chain_out (Y : (t : Fin T) → Fin σ → {q // b q ≠ t}) (s : ℕ) (p : Fin N)
    (hp : (b p).val ≠ s) : chain b P ψu u Y (s + 1) p = chain b P ψu u Y s p := by
  simp only [chain, if_neg hp]

theorem chain_final (Y : (t : Fin T) → Fin σ → {q // b q ≠ t}) (p : Fin N) :
    ∀ s, (b p).val + 1 ≤ s → chain b P ψu u Y s p =
      BR b P (b p) (ypos b Y (b p)) (u p) (u ∘ ypos b Y (b p))
        (chain b P ψu u Y (b p).val ∘ ypos b Y (b p)) := by
  intro s hs
  induction s with
  | zero => omega
  | succ s ih =>
    by_cases h : (b p).val = s
    · simp only [chain, if_pos h]
      subst h; rfl
    · rw [chain_out b P ψu u Y s p h]
      exact ih (by omega)

end chain

end G2SS

noncomputable section
open TestingEstimation.Dense

namespace G2SS

section bounds
variable {X A : Type} [Fintype X] [Fintype A] [Nonempty A] {k N T σ : ℕ}
variable (b : Fin N → Fin T) (P : (Fin k → X) → (Fin k → A) → ℝ) (ψu : Fin N → A) (u : Fin N → X)

theorem vb_bounds (hP : ∀ v ζ, 0 ≤ P v ζ ∧ P v ζ ≤ 1) (φ : Fin N → A) :
    0 ≤ vb b P u φ ∧ vb b P u φ ≤ 1 := by
  unfold vb
  by_cases hN : Nonempty (Fin k → Fin N)
  · constructor
    · apply mean_nonneg; intro i; split_ifs
      · exact (hP _ _).1
      · exact le_refl _
    · apply mean_le_const; intro i; split_ifs
      · exact (hP _ _).2
      · norm_num
  · have : IsEmpty (Fin k → Fin N) := not_nonempty_iff.1 hN
    unfold mean; simp

theorem loc_bounds (hP : ∀ v ζ, 0 ≤ P v ζ ∧ P v ζ ≤ 1) (φ : Fin N → A) (p : Fin N) (a : A)
    (j : Fin k) (x : Fin k → Fin N) : 0 ≤ loc b P u φ p a j x ∧ loc b P u φ p a j x ≤ 1 := by
  unfold loc; split_ifs
  · exact hP _ _
  · exact ⟨le_refl _, by norm_num⟩

theorem step_bound (hk : 1 ≤ k) (hN : 0 < N) [∀ t, Nonempty {q // b q ≠ t}]
    (Y : (t : Fin T) → Fin σ → {q // b q ≠ t}) (s : ℕ) (t : Fin T) (ht : t.val = s)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hgood : ∀ p, b p = t → ∀ a,
      |hS b P u (chain b P ψu u Y s) (b p) (Y (b p)) p a -
        hF b P u (chain b P ψu u Y s) (b p) p a| < δ) :
    vb b P u (chain b P ψu u Y s) - vb b P u (chain b P ψu u Y (s + 1)) ≤
      2 * k * δ * ((Finset.univ.filter (fun p => b p = t)).card : ℝ) / N := by
  classical
  set φ := chain b P ψu u Y s with hφdef
  set φ' := chain b P ψu u Y (s + 1) with hφ'def
  have hφ : ∀ p, b p ≠ t → φ p = φ' p := by
    intro p hp
    rw [hφ'def, chain_out b P ψu u Y s p (by intro h; apply hp; ext; omega)]
  have hdec := dec b P u t φ φ' hφ hk
  have hterm : ∀ p, (if b p = t then hF b P u φ t p (φ p) - hF b P u φ t p (φ' p) else 0) ≤
      (if b p = t then 2 * δ else 0) := by
    intro p
    by_cases hp : b p = t
    · rw [if_pos hp, if_pos hp]
      have hg := hgood p hp
      subst hp
      have hφ'p : φ' p = BR b P (b p) (ypos b Y (b p)) (u p) (u ∘ ypos b Y (b p))
          (φ ∘ ypos b Y (b p)) := by
        rw [hφ'def]; simp only [chain, if_pos ht]; rfl
      have hSeq : ∀ a, hS b P u φ (b p) (Y (b p)) p a =
          Fsc b P (b p) (ypos b Y (b p)) (u p) (u ∘ ypos b Y (b p)) (φ ∘ ypos b Y (b p)) a :=
        fun a => hS_eq b P u φ (b p) (Y (b p)) p rfl a
      have h1 := hg (φ p)
      have h2 := hg (φ' p)
      have h3 := BR_spec b P (b p) (ypos b Y (b p)) (u p) (u ∘ ypos b Y (b p))
          (φ ∘ ypos b Y (b p)) (φ p)
      rw [← hSeq, ← hSeq, ← hφ'p] at h3
      rw [abs_lt] at h1 h2
      linarith [h1.1, h1.2, h2.1, h2.2]
    · rw [if_neg hp, if_neg hp]
  have hsum : ∑ p, (if b p = t then hF b P u φ t p (φ p) - hF b P u φ t p (φ' p) else 0) ≤
      2 * δ * ((Finset.univ.filter (fun p => b p = t)).card : ℝ) := by
    calc _ ≤ ∑ p, (if b p = t then 2 * δ else 0) := Finset.sum_le_sum (fun p _ => hterm p)
      _ = _ := by rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
                    nsmul_eq_mul, mul_comm]
  have hC : (Fintype.card {q // b q ≠ t} : ℝ) ≤ N := by
    have := Fintype.card_subtype_le (fun q : Fin N => b q ≠ t)
    simp only [Fintype.card_fin] at this
    exact_mod_cast this
  have hC0 : (0:ℝ) ≤ (Fintype.card {q // b q ≠ t} : ℝ) := Nat.cast_nonneg _
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have hpowC : (Fintype.card {q // b q ≠ t} : ℝ) ^ (k - 1) ≤ (N:ℝ) ^ (k - 1) :=
    pow_le_pow_left₀ hC0 hC _
  have hNk : (N:ℝ) ^ k = N * (N:ℝ) ^ (k - 1) := by
    rw [← pow_succ']; congr 1; omega
  set B := ((Finset.univ.filter (fun p => b p = t)).card : ℝ)
  have hB : 0 ≤ B := Nat.cast_nonneg _
  have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg _
  set S := ∑ p, (if b p = t then hF b P u φ t p (φ p) - hF b P u φ t p (φ' p) else 0)
  set c := (Fintype.card {q // b q ≠ t} : ℝ) ^ (k - 1)
  have hc0 : 0 ≤ c := pow_nonneg hC0 _
  have key : (N:ℝ) ^ k * (vb b P u φ - vb b P u φ') ≤ (N:ℝ) ^ (k-1) * (2 * k * δ * B) := by
    rw [hdec]
    have e1 : (k:ℝ) * c * S ≤ (k:ℝ) * c * (2 * δ * B) :=
      mul_le_mul_of_nonneg_left hsum (mul_nonneg hk0 hc0)
    have e2 : (k:ℝ) * c * (2 * δ * B) ≤ (k:ℝ) * (N:ℝ) ^ (k-1) * (2 * δ * B) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left hpowC hk0
    nlinarith
  rw [hNk] at key
  have hNk1 : (0:ℝ) < (N:ℝ) ^ (k - 1) := by positivity
  rw [le_div_iff₀ hNr]
  have : (N:ℝ) ^ (k - 1) * ((vb b P u φ - vb b P u φ') * N) ≤ (N:ℝ) ^ (k - 1) * (2 * k * δ * B) := by
    nlinarith
  exact le_of_mul_le_mul_left this hNk1

end bounds

end G2SS

noncomputable section
open TestingEstimation.Dense

namespace G2SS

theorem exists_le_of_mean_le {α : Type} [Fintype α] [Nonempty α] (f : α → ℝ) (c : ℝ)
    (h : mean f ≤ c) : ∃ a, f a ≤ c := by
  have hc : (0:ℝ) ≤ (Fintype.card α : ℝ) := Nat.cast_nonneg _
  have h1 : ∑ a, f a ≤ ∑ _a : α, c := by
    rw [← card_mul_mean, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left h hc
  obtain ⟨a, _, ha⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty h1
  exact ⟨a, ha⟩

section prob
variable {X A : Type} [Fintype X] [Fintype A] [Nonempty A] {k N T σ : ℕ}
variable (b : Fin N → Fin T) (P : (Fin k → X) → (Fin k → A) → ℝ) (ψu : Fin N → A) (u : Fin N → X)

def Ibad (δ : ℝ) (Y : (t : Fin T) → Fin σ → {q // b q ≠ t}) (p : Fin N) (a : A) : ℝ :=
  if δ ≤ |hS b P u (chain b P ψu u Y (b p).val) (b p) (Y (b p)) p a -
      hF b P u (chain b P ψu u Y (b p).val) (b p) p a| then 1 else 0

theorem Ibad_nonneg (δ : ℝ) (Y : (t : Fin T) → Fin σ → {q // b q ≠ t}) (p : Fin N) (a : A) :
    0 ≤ Ibad b P ψu u δ Y p a := by
  unfold Ibad; split_ifs <;> norm_num

theorem block_bound (hP : ∀ v ζ, 0 ≤ P v ζ ∧ P v ζ ≤ 1) (hk : 1 ≤ k) (hN : 0 < N)
    [∀ t, Nonempty {q // b q ≠ t}]
    (Y : (t : Fin T) → Fin σ → {q // b q ≠ t}) (t : Fin T) (δ : ℝ) (hδ : 0 ≤ δ) :
    vb b P u (chain b P ψu u Y t.val) - vb b P u (chain b P ψu u Y (t.val + 1)) ≤
      2 * k * δ * ((Finset.univ.filter (fun p => b p = t)).card : ℝ) / N +
      ∑ p, (if b p = t then ∑ a, Ibad b P ψu u δ Y p a else 0) := by
  have hrest : 0 ≤ ∑ p, (if b p = t then ∑ a, Ibad b P ψu u δ Y p a else 0) := by
    apply Finset.sum_nonneg
    intro p _
    split_ifs
    · exact Finset.sum_nonneg (fun a _ => Ibad_nonneg b P ψu u δ Y p a)
    · exact le_refl _
  have hfirst : 0 ≤ 2 * k * δ * ((Finset.univ.filter (fun p => b p = t)).card : ℝ) / N := by
    positivity
  by_cases hgood : ∀ p, b p = t → ∀ a,
      |hS b P u (chain b P ψu u Y t.val) (b p) (Y (b p)) p a -
        hF b P u (chain b P ψu u Y t.val) (b p) p a| < δ
  · have := step_bound b P ψu u hk hN Y t.val t rfl δ hδ hgood
    linarith
  · push Not at hgood
    obtain ⟨p, hp, a, ha⟩ := hgood
    subst hp
    have h1 := vb_bounds b P u hP (chain b P ψu u Y (b p).val)
    have h2 := vb_bounds b P u hP (chain b P ψu u Y ((b p).val + 1))
    have hI : Ibad b P ψu u δ Y p a = 1 := by unfold Ibad; rw [if_pos ha]
    have h3 : ∑ a, Ibad b P ψu u δ Y p a ≤
        ∑ p', (if b p' = b p then ∑ a, Ibad b P ψu u δ Y p' a else 0) := by
      have := Finset.single_le_sum
        (f := fun p' => if b p' = b p then ∑ a, Ibad b P ψu u δ Y p' a else 0)
        (fun p' _ => by
          show 0 ≤ (if b p' = b p then ∑ a, Ibad b P ψu u δ Y p' a else 0)
          split_ifs
          · exact Finset.sum_nonneg (fun a _ => Ibad_nonneg b P ψu u δ Y p' a)
          · exact le_refl _) (Finset.mem_univ p)
      refine le_trans (le_of_eq ?_) this
      simp
    have h4 : Ibad b P ψu u δ Y p a ≤ ∑ a', Ibad b P ψu u δ Y p a' :=
      Finset.single_le_sum (f := fun a' => Ibad b P ψu u δ Y p a')
        (fun a' _ => Ibad_nonneg b P ψu u δ Y p a') (Finset.mem_univ a)
    linarith

theorem diff_bound (hP : ∀ v ζ, 0 ≤ P v ζ ∧ P v ζ ≤ 1) (hk : 1 ≤ k) (hN : 0 < N)
    [∀ t, Nonempty {q // b q ≠ t}]
    (Y : (t : Fin T) → Fin σ → {q // b q ≠ t}) (δ : ℝ) (hδ : 0 ≤ δ) :
    vb b P u ψu - vb b P u (chain b P ψu u Y T) ≤
      2 * k * δ + ∑ p, ∑ a, Ibad b P ψu u δ Y p a := by
  classical
  have htel : vb b P u ψu - vb b P u (chain b P ψu u Y T) =
      ∑ t : Fin T, (vb b P u (chain b P ψu u Y t.val) - vb b P u (chain b P ψu u Y (t.val + 1))) := by
    rw [Fin.sum_univ_eq_sum_range
      (fun s => vb b P u (chain b P ψu u Y s) - vb b P u (chain b P ψu u Y (s + 1))) T]
    rw [Finset.sum_range_sub']
    rfl
  rw [htel]
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  calc _ ≤ ∑ t : Fin T, (2 * k * δ * ((Finset.univ.filter (fun p => b p = t)).card : ℝ) / N +
      ∑ p, (if b p = t then ∑ a, Ibad b P ψu u δ Y p a else 0)) :=
        Finset.sum_le_sum (fun t _ => block_bound b P ψu u hP hk hN Y t δ hδ)
    _ = 2 * k * δ + ∑ p, ∑ a, Ibad b P ψu u δ Y p a := by
      rw [Finset.sum_add_distrib]
      congr 1
      · rw [← Finset.sum_div, ← Finset.mul_sum]
        have hc : ∑ t : Fin T, ((Finset.univ.filter (fun p => b p = t)).card : ℝ) = N := by
          rw [← Nat.cast_sum, ← Finset.card_eq_sum_card_fiberwise
            (fun p _ => Finset.mem_univ (b p))]
          simp
        rw [hc, mul_div_assoc, div_self hNr.ne', mul_one]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun p _ => ?_)
        rw [Finset.sum_ite_eq]
        simp

theorem kc_bound (hP : ∀ v ζ, 0 ≤ P v ζ ∧ P v ζ ≤ 1) (hk : 1 ≤ k) (hσ : 0 < σ)
    (φ : Fin N → A) (t : Fin T) [Nonempty {q // b q ≠ t}] (p : Fin N) (a : A)
    (ε : ℝ) (hε : 0 < ε) :
    mean (fun z : Fin σ → {q // b q ≠ t} =>
      if ε + (k:ℝ) ^ 2 / σ ≤ |hS b P u φ t z p a - hF b P u φ t p a| then (1:ℝ) else 0) ≤
      2 * Real.exp (-2 * ε ^ 2 * σ / (k:ℝ) ^ 2) := by
  have : Nonempty (Fin σ) := ⟨⟨0, hσ⟩⟩
  let g : (Fin k → Fin σ) → (Fin k → {q // b q ≠ t}) → ℝ := fun _ x =>
    (1 / (k:ℝ)) * ∑ j, loc b P u φ p a j (fun r => (x r).val)
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hg : ∀ i x, 0 ≤ g i x ∧ g i x ≤ 1 := by
    intro i x
    constructor
    · apply mul_nonneg (by positivity)
      exact Finset.sum_nonneg (fun j _ => (loc_bounds b P u hP φ p a j _).1)
    · have hs : ∑ j, loc b P u φ p a j (fun r => (x r).val) ≤ k := by
        calc _ ≤ ∑ _j : Fin k, (1:ℝ) :=
              Finset.sum_le_sum (fun j _ => (loc_bounds b P u hP φ p a j _).2)
          _ = k := by simp
      show (1 / (k:ℝ)) * _ ≤ 1
      rw [div_mul_eq_mul_div, one_mul, div_le_one hk0]
      exact hs
  have h := (TestingEstimation.Dense.FF.kernel_concentration σ k hσ g hg).2.2 ε hε
  have e1 : ∀ z : Fin σ → {q // b q ≠ t},
      mean (fun i : Fin k → Fin σ => g i (z ∘ i)) = hS b P u φ t z p a := by
    intro z
    unfold hS
    rw [← mean_sum, ← mean_smul]
    rfl
  have e2 : mean (fun i : Fin k → Fin σ => mean (fun x => g i x)) = hF b P u φ t p a := by
    have hfun : (fun i : Fin k → Fin σ => mean (fun x => g i x)) = fun _ => hF b P u φ t p a := by
      funext i
      unfold hF
      rw [← mean_sum, ← mean_smul]
    rw [hfun, mean_const]
  simp only [e1, e2] at h
  exact h

theorem bad_prob (hP : ∀ v ζ, 0 ≤ P v ζ ∧ P v ζ ≤ 1) (hk : 1 ≤ k) (hσ : 0 < σ)
    [∀ t, Nonempty {q // b q ≠ t}] (p : Fin N) (a : A) (ε : ℝ) (hε : 0 < ε) :
    mean (fun Y : (t : Fin T) → Fin σ → {q // b q ≠ t} =>
      Ibad b P ψu u (ε + (k:ℝ) ^ 2 / σ) Y p a) ≤
      2 * Real.exp (-2 * ε ^ 2 * σ / (k:ℝ) ^ 2) := by
  have : Nonempty (Fin σ) := ⟨⟨0, hσ⟩⟩
  have hres := mean_resample' (β := fun t => Fin σ → {q // b q ≠ t}) (b p)
    (fun Y z => if ε + (k:ℝ) ^ 2 / σ ≤
        |hS b P u (chain b P ψu u Y (b p).val) (b p) z p a -
          hF b P u (chain b P ψu u Y (b p).val) (b p) p a| then (1:ℝ) else 0)
    (by
      intro Y w z
      show (if _ then _ else _) = _
      rw [chain_indep b P ψu u Y (b p) w (b p).val le_rfl])
  have hI : (fun Y : (t : Fin T) → Fin σ → {q // b q ≠ t} =>
      Ibad b P ψu u (ε + (k:ℝ) ^ 2 / σ) Y p a) =
      (fun Y => (fun Y z => if ε + (k:ℝ) ^ 2 / σ ≤
        |hS b P u (chain b P ψu u Y (b p).val) (b p) z p a -
          hF b P u (chain b P ψu u Y (b p).val) (b p) p a| then (1:ℝ) else 0) Y (Y (b p))) := by
    funext Y; rfl
  rw [hI, hres]
  apply mean_le_const
  intro Y
  exact kc_bound b P u hP hk hσ _ (b p) p a ε hε

end prob

end G2SS

noncomputable section
open TestingEstimation.Dense

namespace G2SS

theorem per_u {X A : Type} [Fintype X] [Fintype A] [Nonempty A] {k N T σ : ℕ}
    (b : Fin N → Fin T) (P : (Fin k → X) → (Fin k → A) → ℝ) (ψu : Fin N → A) (u : Fin N → X)
    (hP : ∀ v ζ, 0 ≤ P v ζ ∧ P v ζ ≤ 1) (hk : 1 ≤ k) (hN : 0 < N) (hσ : 0 < σ)
    [∀ t, Nonempty {q // b q ≠ t}] (ε : ℝ) (hε : 0 < ε) :
    mean (fun Y : (t : Fin T) → Fin σ → {q // b q ≠ t} =>
      vb b P u ψu - vb b P u (chain b P ψu u Y T)) ≤
      2 * k * (ε + (k:ℝ) ^ 2 / σ) +
        2 * N * Fintype.card A * Real.exp (-2 * ε ^ 2 * σ / (k:ℝ) ^ 2) := by
  have : Nonempty (Fin σ) := ⟨⟨0, hσ⟩⟩
  have hδ : 0 ≤ ε + (k:ℝ) ^ 2 / σ := by positivity
  calc _ ≤ mean (fun Y : (t : Fin T) → Fin σ → {q // b q ≠ t} =>
        2 * k * (ε + (k:ℝ) ^ 2 / σ) +
          ∑ p, ∑ a, Ibad b P ψu u (ε + (k:ℝ) ^ 2 / σ) Y p a) :=
        mean_mono _ _ (fun Y => diff_bound b P ψu u hP hk hN Y _ hδ)
    _ = 2 * k * (ε + (k:ℝ) ^ 2 / σ) +
          ∑ p, ∑ a, mean (fun Y : (t : Fin T) → Fin σ → {q // b q ≠ t} =>
            Ibad b P ψu u (ε + (k:ℝ) ^ 2 / σ) Y p a) := by
        rw [mean_add, mean_const, mean_sum]
        congr 1
        refine Finset.sum_congr rfl (fun p _ => ?_)
        rw [mean_sum]
    _ ≤ 2 * k * (ε + (k:ℝ) ^ 2 / σ) +
          ∑ _p : Fin N, ∑ _a : A, 2 * Real.exp (-2 * ε ^ 2 * σ / (k:ℝ) ^ 2) := by
        gcongr with p _ a _
        exact bad_prob b P ψu u hP hk hσ p a ε hε
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

end G2SS

open TestingEstimation.Dense in
theorem solution {X A : Type} [Fintype X] [Nonempty X] [Fintype A] [Nonempty A]
    (k N T σ : ℕ) (hk : 1 ≤ k) (hT : 2 ≤ T) (hTN : T ≤ N) (hσ : 1 ≤ σ)
    (P : (Fin k → X) → (Fin k → A) → ℝ) (hP : ∀ v ζ, 0 ≤ P v ζ ∧ P v ζ ≤ 1)
    (ε : ℝ) (hε : 0 < ε) (ψ : (Fin N → X) → Fin N → A) :
    let b : Fin N → Fin T := fun p => ⟨p.val % T, Nat.mod_lt _ (by omega)⟩
    let vb : (Fin N → X) → (Fin N → A) → ℝ := fun u φ =>
      mean (fun i : Fin k → Fin N =>
        if Function.Injective (b ∘ i) then P (u ∘ i) (φ ∘ i) else 0)
    ∃ y : Fin T → Fin σ → Fin N, (∀ t r, b (y t r) ≠ t) ∧
    ∃ Φ : (Fin T → Fin σ → X) → (Fin T → Fin σ → A) → Fin T → X → A,
    ∃ sel : (Fin N → X) → (Fin T → Fin σ → A),
      mean (fun u : Fin N → X => vb u (ψ u) -
          vb u (fun p => Φ (fun t r => u (y t r)) (sel u) (b p) (u p))) ≤
        2 * k * (ε + (k:ℝ) ^ 2 / σ) +
          2 * N * Fintype.card A * Real.exp (-2 * ε ^ 2 * σ / (k:ℝ) ^ 2) := by
  intro b vb'
  have hN : 0 < N := by omega
  have hσ0 : 0 < σ := by omega
  have hne : ∀ t : Fin T, Nonempty {q // b q ≠ t} := by
    intro t
    have ht := t.isLt
    refine ⟨⟨⟨(t.val + 1) % T, by
      have := Nat.mod_lt (t.val + 1) (by omega : 0 < T); omega⟩, ?_⟩⟩
    intro h
    have h2 := congrArg Fin.val h
    have h3 : ((t.val + 1) % T) % T = t.val := h2
    rw [Nat.mod_mod] at h3
    rcases Nat.lt_or_ge (t.val + 1) T with h1 | h1
    · rw [Nat.mod_eq_of_lt h1] at h3; omega
    · have h4 : t.val + 1 = T := by omega
      rw [h4, Nat.mod_self] at h3; omega
  have hbound : mean (fun Y : (t : Fin T) → Fin σ → {q // b q ≠ t} =>
      mean (fun u : Fin N → X => G2SS.vb b P u (ψ u) - G2SS.vb b P u (G2SS.chain b P (ψ u) u Y T))) ≤
      2 * k * (ε + (k:ℝ) ^ 2 / σ) +
        2 * N * Fintype.card A * Real.exp (-2 * ε ^ 2 * σ / (k:ℝ) ^ 2) := by
    rw [← G2SS.mean_swap]
    have : Nonempty (Fin N → X) := inferInstance
    apply G2SS.mean_le_const
    intro u
    exact G2SS.per_u b P (ψ u) u hP hk hN hσ0 ε hε
  have : Nonempty (Fin σ) := ⟨⟨0, hσ0⟩⟩
  obtain ⟨Y, hY⟩ := G2SS.exists_le_of_mean_le _ _ hbound
  refine ⟨fun t r => (Y t r).val, fun t r => (Y t r).property,
    fun w τ t x => G2SS.BR b P t (G2SS.ypos b Y t) x (w t) (τ t),
    fun u t => G2SS.chain b P (ψ u) u Y t.val ∘ G2SS.ypos b Y t, ?_⟩
  refine le_trans (le_of_eq ?_) hY
  congr 1
  funext u
  have hext : (fun p => G2SS.BR b P (b p) (G2SS.ypos b Y (b p)) (u p)
      ((fun t r => u ((Y t r).val)) (b p))
      ((fun t => G2SS.chain b P (ψ u) u Y t.val ∘ G2SS.ypos b Y t) (b p))) =
      G2SS.chain b P (ψ u) u Y T := by
    funext p
    exact (G2SS.chain_final b P (ψ u) u Y p T (b p).isLt).symm
  show G2SS.vb b P u (ψ u) - G2SS.vb b P u (fun p => G2SS.BR b P (b p) (G2SS.ypos b Y (b p)) (u p)
      ((fun t r => u ((Y t r).val)) (b p))
      ((fun t => G2SS.chain b P (ψ u) u Y t.val ∘ G2SS.ypos b Y t) (b p))) = _
  rw [hext]
