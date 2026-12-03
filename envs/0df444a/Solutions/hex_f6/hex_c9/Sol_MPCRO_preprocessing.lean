-- Prove2me | solution 1 for MPCRO.preprocessing
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-01T00:55:21.578395+00:00
-- url     : https://prove2.me/submissions/fa42a590-16be-47fb-8250-f3f4b193db20

import Theorems.hex_88.hex_46.Thm_MPCRO_eavesdrop
import Theorems.hex_3d.hex_10.Thm_MPCRO_decode

open MPCRO PIRLB

namespace MPCROPPAux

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


lemma avg_sum {ι Ω : Type*} [Fintype ι] [Fintype Ω] (F : ι → Ω → ℝ) :
    avg (fun w => ∑ k, F k w) = ∑ k, avg (F k) := by
  unfold avg; rw [Finset.sum_comm, Finset.sum_div]

lemma avg_comp_equiv {Ω : Type*} [Fintype Ω] (e : Ω ≃ Ω) (g : Ω → ℝ) :
    avg (fun w => g (e w)) = avg g := by
  unfold avg; rw [Equiv.sum_comp e g]

lemma avg_swap {A B : Type*} [Fintype A] [Fintype B] (g : A → B → ℝ) :
    avg (fun a => avg (fun b => g a b)) = avg (fun b => avg (fun a => g a b)) := by
  simp only [avg, ← Finset.sum_div, div_div]
  rw [Finset.sum_comm, mul_comm]

lemma prob_eq_avg {Ω : Type*} [Fintype Ω] (R : Ω → Prop) :
    prob R = avg (fun ω => by classical exact if R ω then (1 : ℝ) else 0) := by
  classical
  unfold prob avg
  congr 1
  rw [Finset.sum_boole]

lemma prob_prod {A B : Type*} [Fintype A] [Fintype B] [Nonempty B] (R : A × B → Prop) :
    prob R = avg (fun a => prob (fun b => R (a, b))) := by
  rw [prob_eq_avg, avg_prod]
  congr 1; funext a; rw [prob_eq_avg]

/-- Post-processing an oracle algorithm's output. -/
def mapC {X Y α β : Type} (f : α → β) : OComp X Y α → OComp X Y β
  | .ret a => .ret (f a)
  | .query x k => .query x (fun y => mapC f (k y))

lemma eval_mapC {X Y α β : Type} (f : α → β) (O : X → Y) (c : OComp X Y α) :
    (mapC f c).eval O = f (c.eval O) := by
  induction c with
  | ret a => rfl
  | query x k ih => exact ih (O x)

lemma queries_mapC {X Y α β : Type} (f : α → β) (O : X → Y) (c : OComp X Y α) :
    (mapC f c).queries O = c.queries O := by
  induction c with
  | ret a => rfl
  | query x k ih => simp only [mapC, OComp.queries, ih]

lemma xor_single {n m : ℕ} (z : Fin n → Fin m → Bool) (c : Fin n)
    (h : ∀ a, a ≠ c → ∀ k, z a k = false) :
    (fun k => decide ((Finset.univ.filter fun a => z a k = true).card % 2 = 1)) = z c := by
  funext k
  have hf : (Finset.univ.filter fun a => z a k = true) = if z c k then {c} else ∅ := by
    ext a
    by_cases ha : a = c
    · subst ha; by_cases hz : z a k = true <;> simp [hz]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, h a ha k]
      split_ifs <;> simp [ha]
  rw [hf]; cases z c k <;> simp

lemma memG {s : ℕ} (hs : 0 < s) (a k : ℕ) : a / s = k ↔ k * s ≤ a ∧ a < k * s + s := by
  constructor
  · rintro rfl
    exact ⟨Nat.div_mul_le_self a s, Nat.lt_div_mul_add hs⟩
  · rintro ⟨h1, h2⟩
    exact Nat.div_eq_of_lt_le h1 (by rw [Nat.succ_mul]; exact h2)

/-- The complement of the group `[M, M+s)`. -/
def Sset (n M s : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun a => ¬ (M ≤ (a : ℕ) ∧ (a : ℕ) < M + s)

lemma sum_single (g c L : ℕ) : ∑ k : Fin g, (if (k : ℕ) = c then L else 0) ≤ L := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
  have h : (Finset.univ.filter fun k : Fin g => (k : ℕ) = c).card ≤ 1 :=
    Finset.card_le_one.mpr fun a ha b hb => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact Fin.ext (by omega)
  calc _ ≤ 1 * L := Nat.mul_le_mul_right _ h
    _ = L := one_mul _

lemma round_le (n s g : ℕ) (hs : 0 < s) (m : RoundMsgs n) :
    ∑ k : Fin g, (∑ a : Fin n, ∑ b : Fin n, if a = b then 0 else
      (if (a ∈ Sset n (k * s) s ↔ b ∈ Sset n (k * s) s) then [] else m a b).length) ≤
    2 * ∑ a : Fin n, ∑ b : Fin n, if a = b then 0 else (m a b).length := by
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum; intro a _
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum; intro b _
  by_cases hab : a = b
  · simp [hab]
  simp only [hab, if_false]
  set L := (m a b).length
  calc ∑ k : Fin g, (if (a ∈ Sset n (k * s) s ↔ b ∈ Sset n (k * s) s) then [] else m a b).length
      ≤ ∑ k : Fin g, ((if (k : ℕ) = (a : ℕ) / s then L else 0) +
          (if (k : ℕ) = (b : ℕ) / s then L else 0)) := by
        apply Finset.sum_le_sum; intro k _
        have hle : (if (a ∈ Sset n (k * s) s ↔ b ∈ Sset n (k * s) s) then [] else m a b).length
            ≤ L := by split_ifs <;> simp [L]
        by_cases h1 : (k : ℕ) = (a : ℕ) / s
        · rw [if_pos h1]; omega
        by_cases h2 : (k : ℕ) = (b : ℕ) / s
        · rw [if_pos h2]; omega
        have hA : a ∈ Sset n (k * s) s := by
          simp only [Sset, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← memG hs]; exact fun h => h1 h.symm
        have hB : b ∈ Sset n (k * s) s := by
          simp only [Sset, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← memG hs]; exact fun h => h2 h.symm
        rw [if_neg h1, if_neg h2, if_pos (iff_of_true hA hB)]; simp
    _ = ∑ k : Fin g, (if (k : ℕ) = (a : ℕ) / s then L else 0) +
          ∑ k : Fin g, (if (k : ℕ) = (b : ℕ) / s then L else 0) := Finset.sum_add_distrib
    _ ≤ L + L := add_le_add (sum_single _ _ _) (sum_single _ _ _)
    _ = 2 * L := by ring

lemma sum_cut_le (n s g : ℕ) (hs : 0 < s) (τ : Transcript n) :
    ∑ k : Fin g, cost (cut (Sset n (k * s) s) τ) ≤ 2 * cost τ := by
  induction τ with
  | nil => simp [cost, cut]
  | cons m τ ih =>
    simp only [cost, cut, List.map_cons, List.sum_cons] at ih ⊢
    rw [Finset.sum_add_distrib, mul_add]
    exact add_le_add (round_le n s g hs m) ih

lemma avg_const {Ω : Type*} [Fintype Ω] [Nonempty Ω] (c : ℝ) : avg (fun _ : Ω => c) = c := by
  unfold avg
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  field_simp

lemma avg_sub_const {Ω : Type*} [Fintype Ω] [Nonempty Ω] (g : Ω → ℝ) (c : ℝ) :
    avg (fun ω => g ω - c) = avg g - c := by
  unfold avg
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  field_simp

lemma avg_mul_left {Ω : Type*} [Fintype Ω] (c : ℝ) (g : Ω → ℝ) :
    avg (fun ω => c * g ω) = c * avg g := by
  unfold avg; rw [← Finset.mul_sum, mul_div_assoc]

/-- Flipping the bits selected by `U`. -/
def xorEquiv {A B C : Type} (U : A → B → C → Bool) : (A → B → C → Bool) ≃ (A → B → C → Bool) where
  toFun W := fun a q r => xor (W a q r) (U a q r)
  invFun W := fun a q r => xor (W a q r) (U a q r)
  left_inv W := by funext a q r; simp [Bool.xor_assoc]
  right_inv W := by funext a q r; simp [Bool.xor_assoc]

/-- The `p`-th party of the complement of the group `[M, M+s)`. -/
def sig (n t s M : ℕ) (hst : t + s = n) (p : Fin t) : Fin n :=
  ⟨if (p : ℕ) < M then p else p + s, by have := p.2; split_ifs <;> omega⟩

lemma sig_mem (n t s M : ℕ) (hst : t + s = n) (p : Fin t) : sig n t s M hst p ∈ Sset n M s := by
  simp only [Sset, sig, Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs <;> omega

lemma Sset_card (n t s M : ℕ) (hst : t + s = n) (hM : M + s ≤ n) : (Sset n M s).card ≤ t := by
  calc (Sset n M s).card ≤ (Finset.range t).card :=
        Finset.card_le_card_of_injOn (fun a : Fin n => if (a : ℕ) < M then (a : ℕ) else a - s)
          (by
            intro a ha
            simp only [Sset, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at ha
            simp only [Finset.coe_range, Set.mem_Iio]
            have := a.2
            split_ifs <;> omega)
          (by
            intro a ha a' ha' h
            simp only [Sset, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at ha ha'
            simp only at h
            apply Fin.ext
            split_ifs at h <;> omega)
    _ = t := Finset.card_range t

/-- Bit `r` of entry `q` of block `p`. -/
def bitIdx {t ℓ b : ℕ} (p : Fin t) (q : Fin ℓ) (r : Fin b) : Fin (t * ℓ * b) :=
  finProdFinEquiv (finProdFinEquiv (p, q), r)

/-- Spreading a database of the complement's bits over all parties (zero on the group). -/
def lift (n t s M ℓ b : ℕ) (hst : t + s = n) (hM : M + s ≤ n) (D : Fin (t * ℓ * b) → Bool) :
    Fin n → Fin ℓ → Fin b → Bool :=
  fun a q r => if h : (a : ℕ) < M then D (bitIdx ⟨a, by omega⟩ q r)
    else if h2 : M + s ≤ (a : ℕ) then D (bitIdx ⟨a - s, by have := a.2; omega⟩ q r) else false

lemma lift_sig (n t s M ℓ b : ℕ) (hst : t + s = n) (hM : M + s ≤ n) (D : Fin (t * ℓ * b) → Bool)
    (p : Fin t) (q : Fin ℓ) (r : Fin b) :
    lift n t s M ℓ b hst hM D (sig n t s M hst p) q r = D (bitIdx p q r) := by
  unfold lift
  by_cases hp : (p : ℕ) < M
  · have e : ((sig n t s M hst p : Fin n) : ℕ) = p := by simp [sig, hp]
    rw [dif_pos (by rw [e]; exact hp)]
    congr 2; exact Fin.ext e
  · have e : ((sig n t s M hst p : Fin n) : ℕ) = p + s := by simp [sig, hp]
    rw [dif_neg (by omega), dif_pos (by omega)]
    congr 2; exact Fin.ext (by simp only [e]; omega)

end MPCROPPAux

open MPCROPPAux

theorem solution : ∃ C : ℕ, ∀ (n t ℓ : ℕ) (K : Type) [Field K] [Fintype K] [DecidableEq K]
    (X : Type) [Fintype X] [DecidableEq X] (ℓO : ℕ)
    (P : Protocol n X ℓO (fun _ => SelIn n ℓ K) (fun _ => K)) (Q : ℕ) (ε δ : ℝ),
    1 ≤ t → t + 1 ≤ n → P.QueryBound Q → P.SelfDelimiting → P.Correct (select n ℓ K) ε →
    P.CutPrivate (select n ℓ K) t δ (C * (Q + 1) ^ 2) → 2 * ε + 6 * δ ≤ 2 / 5 →
    ∃ x : Fin n → SelIn n ℓ K,
      (n * ℓ * t : ℝ) * Real.logb 2 (Fintype.card K) / (400 * ((n : ℝ) - t)) ≤ P.expCost x := by
  obtain ⟨C, hC⟩ := MPCRO.eavesdrop
  refine ⟨C, ?_⟩
  intro n t ℓ K _ _ _ X _ _ ℓO P Q ε δ ht htn hQ hsd hcor hpriv hεδ
  have hn : 0 < n := by omega
  -- degenerate case ℓ = 0
  rcases Nat.eq_zero_or_pos ℓ with hℓ | hℓ
  · subst hℓ
    refine ⟨fun _ => (fun _ => 0, fun _ => false, false), ?_⟩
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
  -- groups of size s = n - t
  set s := n - t with hsdef
  have hs : 0 < s := by omega
  have hst : t + s = n := by omega
  set g := n / s with hgdef
  have hg1 : 1 ≤ g := Nat.div_pos (by omega) hs
  have hng : n < g * s + s := Nat.lt_div_mul_add hs
  have hkM : ∀ k : Fin g, (k : ℕ) * s + s ≤ n := fun k => by
    have h1 : (k : ℕ) + 1 ≤ n / s := k.2
    have h2 := (Nat.le_div_iff_mul_le hs).1 h1
    nlinarith
  -- index bits
  set m := Nat.clog 2 (n * ℓ) with hmdef
  have hle : n * ℓ ≤ 2 ^ m := Nat.le_pow_clog (by norm_num) _
  set N := t * ℓ * b with hNdef
  have hN : 0 < N := by positivity
  let data : (Fin n → Fin ℓ → Fin b → Bool) → Fin n → Fin ℓ → K :=
    fun V a k => emb (EB b (fun r => V a k r))
  let xstar : (Fin n → Fin ℓ → Fin b → Bool) → Fin n → SelIn n ℓ K :=
    fun V a => (data V a, fun _ => false, false)
  let F : Fin g → (Fin n → Fin ℓ → Fin b → Bool) → ℝ := fun k V =>
    avg fun ω : P.Coins => (cost (cut (Sset n (k * s) s) (P.trans (xstar V) ω)) : ℝ)
  have hgroup : ∀ k : Fin g, (N : ℝ) / 50 ≤ avg (F k) := by
    intro k
    have hM := hkM k
    let S := Sset n (k * s) s
    let L := lift n t s (k * s) ℓ b hst hM
    let σ := sig n t s (k * s) hst
    let c : Fin n := ⟨k * s, by omega⟩
    have hc : c ∉ S := by simp [S, Sset, c]; omega
    have hcard : S.card ≤ t := Sset_card n t s _ hst hM
    have hδ : 0 ≤ δ := delta_nonneg P _ S δ _ (hpriv S hcard) (xstar fun _ _ _ => false)
    have hW : ∀ W : Fin n → Fin ℓ → Fin b → Bool,
        (N : ℝ) / 50 ≤ avg fun D : Fin N → Bool => F k (xorEquiv (L D) W) := by
      intro W
      let V : (Fin N → Bool) → Fin n → Fin ℓ → Fin b → Bool := fun D => xorEquiv (L D) W
      let pj : Fin N → Fin t := fun j => (finProdFinEquiv.symm (finProdFinEquiv.symm j).1).1
      let qj : Fin N → Fin ℓ := fun j => (finProdFinEquiv.symm (finProdFinEquiv.symm j).1).2
      let rj : Fin N → Fin b := fun j => (finProdFinEquiv.symm j).2
      have hj : ∀ j, bitIdx (pj j) (qj j) (rj j) = j := by
        intro j; simp only [bitIdx, pj, qj, rj, Prod.mk.eta, Equiv.apply_symm_apply]
      let pos : Fin N → Fin (n * ℓ) := fun j => finProdFinEquiv (σ (pj j), qj j)
      let xc : (Fin N → Bool) → Fin N → Fin n → SelIn n ℓ K := fun D j a =>
        if a ∈ S then (data (V D) a, fun _ => false, false)
        else if a = c then (fun _ => 0, toBits (m := m) (pos j) (lt_of_lt_of_le (pos j).2 hle), true)
        else (fun _ => 0, fun _ => false, false)
      let dec : Fin N → K → Bool := fun j o =>
        xor ((EB b).symm (unemb o) (rj j)) (W (σ (pj j)) (qj j) (rj j))
      have hS : ∀ D i i', ∀ a ∈ S, xc D i a = xc D i' a := by
        intro D i i' a ha; simp [xc, ha]
      have hSc : ∀ D D' i, ∀ a ∉ S, xc D i a = xc D' i a := by
        intro D D' i a ha; simp [xc, ha]
      have hfS : ∀ D i i', ∀ a ∈ S, select n ℓ K (xc D i) a = select n ℓ K (xc D i') a := by
        intro D i i' a ha; simp [select, xc, ha]
      have hdec : ∀ D j, dec j (select n ℓ K (xc D j) c) = D j := by
        intro D j
        have hxc_c : xc D j c =
            (fun _ => 0, toBits (m := m) (pos j) (lt_of_lt_of_le (pos j).2 hle), true) := by
          simp [xc, hc]
        have hz : ∀ a, a ≠ c → ∀ k', (xc D j a).2.1 k' = false := by
          intro a ha k'
          by_cases haS : a ∈ S <;> simp [xc, haS, ha]
        have hZ := xor_single (fun a => (xc D j a).2.1) c hz
        have hσS : σ (pj j) ∈ S := sig_mem n t s _ hst _
        have hsel : select n ℓ K (xc D j) c = data (V D) (σ (pj j)) (qj j) := by
          have e : select n ℓ K (xc D j) c = if (xc D j c).2.2 then
              concatEntry (fun a => (xc D j a).1) (ofBits (fun k' => decide
                ((Finset.univ.filter fun a => (xc D j a).2.1 k' = true).card % 2 = 1)))
              else 0 := rfl
          rw [e, hZ, hxc_c]
          dsimp only
          rw [if_pos rfl, ofBits_toBits]
          unfold concatEntry
          rw [dif_pos (pos j).2]
          simp only [Fin.eta, pos, Equiv.symm_apply_apply]
          simp [xc, hσS]
        rw [hsel]
        simp only [dec, data, unemb_emb, Equiv.symm_apply_apply, V, xorEquiv, Equiv.coe_fn_mk]
        rw [show L D (σ (pj j)) (qj j) (rj j) = D j by
          simp only [L, σ]; rw [lift_sig]; exact congrArg D (hj j)]
        simp only [Bool.xor_assoc]
        generalize W (σ (pj j)) (qj j) (rj j) = u
        generalize D j = v
        cases u <;> cases v <;> rfl
      obtain ⟨E, hEq, hE⟩ := hC P (select n ℓ K) S c hc N xc dec hS hSc hfS hdec Q ε δ hQ hcor
        (hpriv S hcard) ⟨0, hN⟩
      have hG : ∀ j, 59 / 100 ≤ prob fun p : (Fin N → Bool) × P.Coins =>
          (E j (P.corrOn S (P.corr p.2)) (cut S (P.trans (xstar (V p.1)) p.2))).eval p.2.1
            = p.1 j := by
        intro j
        have h1 := hE j
        rw [prob_prod] at h1 ⊢
        have hper : ∀ D : Fin N → Bool,
            prob (fun ω : P.Coins => (E j (P.corrOn S (P.corr ω))
              (cut S (P.trans (xc D ⟨0, hN⟩) ω))).eval ω.1 = D j) - 2 * δ ≤
            prob (fun ω : P.Coins => (E j (P.corrOn S (P.corr ω))
              (cut S (P.trans (xstar (V D)) ω))).eval ω.1 = D j) := by
          intro D
          have hagree : ∀ a ∈ S, xc D ⟨0, hN⟩ a = xstar (V D) a := by
            intro a ha; simp [xc, xstar, ha]
          have hout : ∀ a ∈ S, select n ℓ K (xc D ⟨0, hN⟩) a = select n ℓ K (xstar (V D)) a := by
            intro a ha; simp [select, xc, xstar, ha]
          have hp := hpriv S hcard (xc D ⟨0, hN⟩) (xstar (V D)) hagree hout
            (fun r τ => mapC (fun v => decide (v = D j)) (E j r τ))
            (fun r τ O => by rw [queries_mapC]; exact hEq j r τ O)
          simp only [eval_mapC, decide_eq_true_eq] at hp
          linarith [(abs_le.1 hp).2]
        calc (59 / 100 : ℝ) ≤ avg (fun D : Fin N → Bool => prob (fun ω : P.Coins =>
                (E j (P.corrOn S (P.corr ω)) (cut S (P.trans (xc D ⟨0, hN⟩) ω))).eval ω.1
                  = D j)) - 2 * δ := by linarith
          _ = avg (fun D : Fin N → Bool => prob (fun ω : P.Coins =>
                (E j (P.corrOn S (P.corr ω)) (cut S (P.trans (xc D ⟨0, hN⟩) ω))).eval ω.1
                  = D j) - 2 * δ) := (avg_sub_const _ _).symm
          _ ≤ _ := avg_mono _ _ hper
      have hdecode := MPCRO.decode P S N (fun D => xstar (V D))
        (fun j O r τ => (E j r τ).eval O) hsd hG
      rw [avg_prod] at hdecode
      exact hdecode
    calc (N : ℝ) / 50 = avg (fun _ : Fin n → Fin ℓ → Fin b → Bool => (N : ℝ) / 50) :=
          (avg_const _).symm
      _ ≤ avg fun W => avg fun D : Fin N → Bool => F k (xorEquiv (L D) W) := avg_mono _ _ hW
      _ = avg fun D : Fin N → Bool => avg fun W => F k (xorEquiv (L D) W) := avg_swap _
      _ = avg fun _ : Fin N → Bool => avg (F k) := by
          congr 1; funext D; exact avg_comp_equiv (xorEquiv (L D)) (F k)
      _ = avg (F k) := avg_const _
  -- summing over the groups
  have hsum : ∀ W, ∑ k : Fin g, F k W ≤ 2 * P.expCost (xstar W) := by
    intro W
    simp only [F, Protocol.expCost]
    rw [← avg_sum, ← avg_mul_left]
    apply avg_mono
    intro ω
    have := sum_cut_le n s g hs (P.trans (xstar W) ω)
    exact_mod_cast this
  have htot : (g : ℝ) * ((N : ℝ) / 50) ≤
      2 * avg fun W : Fin n → Fin ℓ → Fin b → Bool => P.expCost (xstar W) := by
    calc (g : ℝ) * ((N : ℝ) / 50) = ∑ _k : Fin g, (N : ℝ) / 50 := by simp
      _ ≤ ∑ k : Fin g, avg (F k) := Finset.sum_le_sum fun k _ => hgroup k
      _ = avg fun W => ∑ k : Fin g, F k W := (avg_sum _).symm
      _ ≤ avg fun W => 2 * P.expCost (xstar W) := avg_mono _ _ hsum
      _ = _ := avg_mul_left _ _
  obtain ⟨W, hWc⟩ := exists_ge_of_le_avg (fun W : Fin n → Fin ℓ → Fin b → Bool =>
    P.expCost (xstar W)) ((g : ℝ) * ((N : ℝ) / 50) / 2) (by linarith)
  refine ⟨xstar W, le_trans ?_ hWc⟩
  -- arithmetic: n ℓ t log q / (400 (n - t)) ≤ g N / 100
  have hlog : Real.logb 2 q ≤ 2 * b := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by exact_mod_cast (by omega : 0 < q))]
    have hlt : q < 2 ^ (b + 1) := Nat.lt_pow_succ_log_self (by norm_num) q
    have : q ≤ 2 ^ (2 * b) := le_trans hlt.le (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [show (2 * (b : ℝ)) = ((2 * b : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    exact_mod_cast this
  have hlog0 : 0 ≤ Real.logb 2 q :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ q))
  have hsR : ((n : ℝ) - t) = (s : ℝ) := by
    rw [hsdef, Nat.cast_sub (by omega)]
  rw [hsR, hNdef]
  have hsR0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hn2 : (n : ℝ) ≤ 2 * g * s := by
    have : n ≤ 2 * g * s := by nlinarith
    exact_mod_cast this
  have h1 : (n : ℝ) * Real.logb 2 q ≤ (2 * g * s) * (2 * b) :=
    mul_le_mul hn2 hlog hlog0 (by positivity)
  rw [div_le_iff₀ (by positivity)]
  push_cast
  have hℓt : (0 : ℝ) ≤ ℓ * t := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 hℓt]
