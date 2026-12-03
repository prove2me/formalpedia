-- Prove2me | solution 1 for MPCRO.honest_majority
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-01T00:55:20.908167+00:00
-- url     : https://prove2.me/submissions/f0660077-3a94-4507-aece-c1765f26a46b

import Theorems.hex_88.hex_46.Thm_MPCRO_eavesdrop
import Theorems.hex_3d.hex_10.Thm_MPCRO_decode

open MPCRO PIRLB

namespace MPCROHMAux

lemma avg_nonneg {Ω : Type*} [Fintype Ω] (g : Ω → ℝ) (h : ∀ ω, 0 ≤ g ω) : 0 ≤ avg g :=
  div_nonneg (Finset.sum_nonneg fun ω _ => h ω) (Nat.cast_nonneg _)

lemma avg_mono {Ω : Type*} [Fintype Ω] (g h : Ω → ℝ) (hgh : ∀ ω, g ω ≤ h ω) : avg g ≤ avg h :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => hgh ω) (Nat.cast_nonneg _)

lemma avg_prod {A B : Type*} [Fintype A] [Fintype B] [Nonempty B] (g : A × B → ℝ) :
    avg g = avg (fun a => avg (fun b => g (a, b))) := by
  unfold avg
  rw [Fintype.sum_prod_type, Fintype.card_prod, ← Finset.sum_div]
  have : (0 : ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  push_cast
  rw [div_div, mul_comm]

lemma exists_ge_of_le_avg {A : Type*} [Fintype A] [Nonempty A] (g : A → ℝ) (B : ℝ)
    (h : B ≤ avg g) : ∃ a, B ≤ g a := by
  by_contra hc
  push_neg at hc
  have hpos : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have : avg g < B := by
    unfold avg
    rw [div_lt_iff₀ hpos]
    calc ∑ a, g a < ∑ _a : A, B := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
            fun a _ => hc a
      _ = B * Fintype.card A := by simp [mul_comm]
  linarith

lemma cost_cut_le {n : ℕ} (S : Finset (Fin n)) (τ : Transcript n) : cost (cut S τ) ≤ cost τ := by
  unfold cost cut
  rw [List.map_map]
  apply List.sum_le_sum
  intro m _
  simp only [Function.comp]
  apply Finset.sum_le_sum; intro a _
  apply Finset.sum_le_sum; intro b _
  split_ifs <;> simp

lemma delta_nonneg {n : ℕ} {X : Type} [Fintype X] [DecidableEq X] {ℓ : ℕ}
    {In Out : Fin n → Type} (P : Protocol n X ℓ In Out) (f : (∀ a, In a) → ∀ a, Out a)
    (S : Finset (Fin n)) (δ : ℝ) (q : ℕ) (h : P.CutPrivateFor f S δ q) (x : ∀ a, In a) :
    0 ≤ δ := by
  have := h x x (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => OComp.ret true)
    (fun _ _ O => by simp [OComp.queries])
  simp at this
  linarith

/-- Bits of a `b`-bit entry. -/
def EB (b : ℕ) : (Fin b → Bool) ≃ Fin (2 ^ b) :=
  (Equiv.arrowCongr (Equiv.refl _) finTwoEquiv.symm).trans finFunctionFinEquiv

/-- The `m`-bit binary representation of `e < 2^m`. -/
def toBits {m : ℕ} (e : ℕ) (he : e < 2 ^ m) : Fin m → Bool :=
  fun k => decide (finFunctionFinEquiv.symm (⟨e, he⟩ : Fin (2 ^ m)) k = 1)

lemma ofBits_toBits {m : ℕ} (e : ℕ) (he : e < 2 ^ m) : ofBits (toBits e he) = e := by
  have h := finFunctionFinEquiv_apply (finFunctionFinEquiv.symm (⟨e, he⟩ : Fin (2 ^ m)))
  rw [Equiv.apply_symm_apply] at h
  simp only at h
  refine Eq.trans ?_ h.symm
  unfold ofBits toBits
  apply Finset.sum_congr rfl
  intro k _
  generalize finFunctionFinEquiv.symm (⟨e, he⟩ : Fin (2 ^ m)) k = v
  fin_cases v <;> simp

end MPCROHMAux

open MPCROHMAux

theorem solution : ∃ C : ℕ, ∀ (n t ℓ : ℕ) (K : Type) [Field K] [Fintype K]
    [DecidableEq K] (X : Type) [Fintype X] [DecidableEq X] (ℓO : ℕ)
    (P : Protocol n X ℓO (fun _ => HMIn t ℓ K) (fun _ => K)) (Q : ℕ) (ε δ : ℝ),
    1 ≤ t → 2 * t + 2 ≤ n → P.QueryBound Q → P.SelfDelimiting → P.Correct (hmSelect n t ℓ K) ε →
    P.CutPrivate (hmSelect n t ℓ K) t δ (C * (Q + 1) ^ 2) → 2 * ε + 6 * δ ≤ 2 / 5 →
    ∃ x : Fin n → HMIn t ℓ K,
      (t * ℓ : ℝ) * Real.logb 2 (Fintype.card K) / 100 ≤ P.expCost x := by
  obtain ⟨C, hC⟩ := MPCRO.eavesdrop
  refine ⟨C, ?_⟩
  intro n t ℓ K _ _ _ X _ _ ℓO P Q ε δ ht htn hQ hsd hcor hpriv hεδ
  have hn : 0 < n := by omega
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  -- degenerate case ℓ = 0
  rcases Nat.eq_zero_or_pos ℓ with hℓ | hℓ
  · subst hℓ
    refine ⟨fun _ => (fun _ => 0, fun _ => false), ?_⟩
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div]
    exact avg_nonneg _ fun _ => Nat.cast_nonneg _
  -- field size and bits per entry
  set q := Fintype.card K with hqdef
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  set b := Nat.log 2 q with hbdef
  have hb : 0 < b := Nat.log_pos (by norm_num) hq2
  have hpow : 2 ^ b ≤ q := Nat.pow_log_le_self 2 (by omega)
  let eK : K ≃ Fin q := Fintype.equivFin K
  let emb : Fin (2 ^ b) → K := fun v => eK.symm ⟨v, lt_of_lt_of_le v.2 hpow⟩
  let unemb : K → Fin (2 ^ b) := fun o =>
    if h : (eK o : ℕ) < 2 ^ b then ⟨_, h⟩ else ⟨0, by positivity⟩
  have unemb_emb : ∀ v, unemb (emb v) = v := by
    intro v
    simp [unemb, emb]
  -- index bits
  set m := Nat.clog 2 (t * ℓ) with hmdef
  have hle : t * ℓ ≤ 2 ^ m := Nat.le_pow_clog (by norm_num) _
  -- bit-level database
  let N' := t * ℓ * b
  let ej : Fin N' → Fin (t * ℓ) := fun j => (finProdFinEquiv.symm j).1
  let rj : Fin N' → Fin b := fun j => (finProdFinEquiv.symm j).2
  let entryVal : (Fin N' → Bool) → Fin (t * ℓ) → Fin (2 ^ b) :=
    fun D e => EB b (fun r => D (finProdFinEquiv (e, r)))
  let data : (Fin N' → Bool) → Fin t → Fin ℓ → K :=
    fun D c k => emb (entryVal D (finProdFinEquiv (c, k)))
  let x : (Fin N' → Bool) → Fin N' → Fin n → HMIn t ℓ K := fun D j a =>
    if h : (a : ℕ) < t then (data D ⟨a, h⟩, fun _ => false)
    else if (a : ℕ) + 1 = n then (fun _ => 0, toBits (m := m) (ej j) (lt_of_lt_of_le (ej j).2 hle))
    else (fun _ => 0, fun _ => false)
  let S : Finset (Fin n) := Finset.univ.filter fun a => (a : ℕ) < t
  let c : Fin n := ⟨n - 1, by omega⟩
  have hc : c ∉ S := by simp [S, c]; omega
  let dec : Fin N' → K → Bool := fun j o => (EB b).symm (unemb o) (rj j)
  have hS : ∀ D i i', ∀ a ∈ S, x D i a = x D i' a := by
    intro D i i' a ha
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    simp [x, ha]
  have hSc : ∀ D D' i, ∀ a ∉ S, x D i a = x D' i a := by
    intro D D' i a ha
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    simp [x, ha]
  have hfS : ∀ D i i', ∀ a ∈ S, hmSelect n t ℓ K (x D i) a = hmSelect n t ℓ K (x D i') a := by
    intro D i i' a ha
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    have : ¬ ((a : ℕ) + 1 = n) := by omega
    simp [hmSelect, this]
  have hdec : ∀ D j, dec j (hmSelect n t ℓ K (x D j) c) = D j := by
    intro D j
    have hc1 : (c : ℕ) + 1 = n := by simp [c]; omega
    have hc2 : ¬ ((c : ℕ) < t) := by simp [c]; omega
    have hxc : (x D j c).2 = toBits (m := m) (ej j) (lt_of_lt_of_le (ej j).2 hle) := by
      simp [x, hc1, hc2]
    have hsel : hmSelect n t ℓ K (x D j) c = emb (entryVal D (ej j)) := by
      unfold hmSelect
      rw [if_pos hc1, hxc, ofBits_toBits]
      unfold concatEntry
      rw [dif_pos (ej j).2]
      have h1 : ((finProdFinEquiv.symm (⟨ej j, (ej j).2⟩ : Fin (t * ℓ))).1 : ℕ) < n := by
        have := (finProdFinEquiv.symm (⟨ej j, (ej j).2⟩ : Fin (t * ℓ))).1.2
        omega
      beta_reduce
      rw [dif_pos h1]
      have h2 : ((finProdFinEquiv.symm (⟨ej j, (ej j).2⟩ : Fin (t * ℓ))).1 : ℕ) < t :=
        (finProdFinEquiv.symm (⟨ej j, (ej j).2⟩ : Fin (t * ℓ))).1.2
      simp only [x, dif_pos h2, data]
      congr 2
      exact finProdFinEquiv.apply_symm_apply (ej j)
    rw [hsel]
    simp only [dec, unemb_emb, entryVal, Equiv.symm_apply_apply]
    exact congrArg D (finProdFinEquiv.apply_symm_apply j)
  have hδ : 0 ≤ δ := delta_nonneg P _ S δ _ (hpriv S (by
      simp only [S]
      calc (Finset.univ.filter fun a : Fin n => (a : ℕ) < t).card
          ≤ (Finset.range t).card :=
            Finset.card_le_card_of_injOn (fun a : Fin n => (a : ℕ))
              (by intro a ha; simp at ha ⊢; exact ha)
              (by intro a _ a' _ h; exact Fin.ext h)
        _ = t := Finset.card_range t)) (x (fun _ => false) ⟨0, by positivity⟩)
  have hN' : 0 < N' := by positivity
  let i₀ : Fin N' := ⟨0, hN'⟩
  obtain ⟨E, -, hE⟩ := hC P (hmSelect n t ℓ K) S c hc N' x dec hS hSc hfS hdec Q ε δ hQ hcor
    (hpriv S (by
      simp only [S]
      calc (Finset.univ.filter fun a : Fin n => (a : ℕ) < t).card
          ≤ (Finset.range t).card :=
            Finset.card_le_card_of_injOn (fun a : Fin n => (a : ℕ))
              (by intro a ha; simp at ha ⊢; exact ha)
              (by intro a _ a' _ h; exact Fin.ext h)
        _ = t := Finset.card_range t)) i₀
  have hdecode := MPCRO.decode P S N' (fun D => x D i₀)
    (fun j O r τ => (E j r τ).eval O) hsd (fun j => le_trans (by linarith) (hE j))
  have hcost : (N' : ℝ) / 50 ≤
      avg fun p : (Fin N' → Bool) × P.Coins => (cost (P.trans (x p.1 i₀) p.2) : ℝ) :=
    le_trans hdecode (avg_mono _ _ fun p => by exact_mod_cast cost_cut_le S _)
  rw [avg_prod] at hcost
  obtain ⟨D, hD⟩ := exists_ge_of_le_avg _ _ hcost
  refine ⟨x D i₀, le_trans ?_ hD⟩
  -- log₂ q ≤ 2b
  have hlog : Real.logb 2 q ≤ 2 * b := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by exact_mod_cast (by omega : 0 < q))]
    have hlt : q < 2 ^ (b + 1) := Nat.lt_pow_succ_log_self (by norm_num) q
    have : q ≤ 2 ^ (2 * b) := le_trans hlt.le (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [show (2 * (b : ℝ)) = ((2 * b : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    exact_mod_cast this
  show (t * ℓ : ℝ) * Real.logb 2 q / 100 ≤ ((t * ℓ * b : ℕ) : ℝ) / 50
  push_cast
  have : (0 : ℝ) ≤ t * ℓ := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hlog this]
