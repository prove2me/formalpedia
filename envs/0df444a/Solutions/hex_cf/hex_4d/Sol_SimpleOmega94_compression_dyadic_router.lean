-- Prove2me | solution 1 for SimpleOmega94.compression_dyadic_router
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T21:46:30.623876+00:00
-- url     : https://prove2.me/submissions/cc3f29b5-2c40-4723-bf90-94af6f728364

import Definitions.hex_9b.hex_30.Def_SimpleOmega94_Networks
import Theorems.hex_a0.hex_24.Thm_SimpleOmega94_compression_prep
import Theorems.hex_48.hex_db.Thm_SimpleOmega94_compression_batcher
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic

set_option autoImplicit false

noncomputable section

open BigOperators
open scoped Classical

namespace SimpleOmega94.DyadicRouter

/-! ## Section 1: Core Modular Compilation, Bit Utilities, and Disjoint Tensor Product -/

private def singleVertNet {K : Type} [Field K] (d : ℕ) (f : (Fin d → Bool) → K) :
    TensorNet K d where
  numVerts := 1
  numIntEdges := 0
  deg := fun _ => d
  wire := fun _ p => Sum.inr p
  int_deg_le_two := fun e => e.elim0
  ext_deg_le_one := fun b => by
    have hsub : (Finset.univ.filter fun vp : Σ _ : Fin 1, Fin d =>
        Sum.inr vp.2 = (Sum.inr b : Fin 0 ⊕ Fin d)) ⊆ {⟨0, b⟩} := by
      intro vp hvp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sum.inr.injEq,
        Finset.mem_singleton] at hvp ⊢
      cases vp with
      | mk v p =>
        have hv : v = 0 := Subsingleton.elim v 0
        subst hv; subst hvp; rfl
    exact le_trans (Finset.card_le_card hsub) (by simp)
  table := fun _ y => f y

private lemma singleVertNet_eval {K : Type} [Field K] (d : ℕ) (f : (Fin d → Bool) → K)
    (x : Fin d → Bool) : (singleVertNet d f).eval x = f x := by
  unfold TensorNet.eval singleVertNet
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton, Finset.sum_singleton]
  rfl

private lemma singleVertNet_triv {K : Type} [Field K] {d : ℕ} (hd : d ≤ 3)
    (f : (Fin d → Bool) → K) : (singleVertNet d f).isTrivalent := fun _ => hd

private lemma compileTrivModNet {K : Type} [Field K] {nExt : ℕ}
    (IntVar Mod : Type) [Fintype IntVar] [Fintype Mod]
    (arity : Mod → ℕ)
    (net : ∀ m : Mod, TensorNet K (arity m))
    (hTriv : ∀ m : Mod, (net m).isTrivalent)
    (wire : ∀ m : Mod, Fin (arity m) → IntVar ⊕ Fin nExt) :
    ∃ N : TensorNet K nExt,
      N.isTrivalent ∧
      (∀ x : Fin nExt → Bool,
        N.eval x = ∑ assign : IntVar → Bool,
          ∏ m : Mod, (net m).eval (fun p => Sum.elim assign x (wire m p))) ∧
      N.size ≤ (∑ m : Mod, 3 * (net m).size) + Fintype.card IntVar + nExt := by
  have hPrep3 := (SimpleOmega94.compression_prep).2.2.1
  obtain ⟨N, hDeg, hEv, hSz⟩ := hPrep3 K nExt 0 Fin.elim0 (fun r => r.elim0)
    IntVar Mod (fun _ => none) arity net hTriv wire
  refine ⟨N, ?_, ?_, ?_⟩
  · intro v
    rcases hDeg v with hv | ⟨r, _, _⟩
    · exact hv
    · exact r.elim0
  · intro x; simpa using hEv x
  · refine le_trans hSz (Nat.add_le_add_right (Nat.add_le_add_right ?_ _) _)
    refine Finset.sum_le_sum fun m _ => ?_
    have h1 : (net m).numVerts + (net m).numIntEdges + 3 * arity m ≤ 3 * (net m).size := by
      unfold TensorNet.size; omega
    exact h1

private lemma prod_eq_ite_of_zero_or_one {K : Type} [Field K] {ι : Type} [Fintype ι]
    (f : ι → K) (h01 : ∀ i, f i = 0 ∨ f i = 1) :
    (∏ i : ι, f i) = if ∀ i, f i = 1 then 1 else 0 := by
  by_cases h : ∀ i, f i = 1
  · rw [if_pos h]; exact Finset.prod_eq_one fun i _ => h i
  · rw [if_neg h]
    push Not at h
    obtain ⟨i₀, hi₀⟩ := h
    have hz : f i₀ = 0 := (h01 i₀).resolve_right hi₀
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) hz

private lemma sum_ite_eq_val {K : Type} [Field K] {α : Type} {finst : Fintype α}
    (a : α) (c : K) {d : ∀ x : α, Decidable (x = a)} :
    (∑ x : α, @ite K (x = a) (d x) c 0) = c := by
  rw [Finset.sum_eq_single a]
  · simp only [↓reduceIte]
  · intro x _ hxa; simp only [hxa, ↓reduceIte]
  · intro ha; exact absurd (@Finset.mem_univ α finst a) ha

private lemma netVol_le_of_exists {K : Type} [Field K] {n : ℕ}
    {f : (Fin n → Bool) → K} (N : TensorNet K n) (hT : N.isTrivalent) (hE : N.eval = f) :
    netVol K f ≤ N.size := by
  unfold netVol
  exact Nat.sInf_le ⟨N, hT, hE, rfl⟩

private lemma exists_trivalent_any {K : Type} [Field K] (t : ℕ) (f : (Fin t → Bool) → K) :
    ∃ N : TensorNet K t, N.isTrivalent ∧ N.eval = f := by
  let Node := Σ k : Fin (t + 1), Fin k.1 → Bool
  let Mod := Unit ⊕ (Σ k : Fin t, (Fin k.1 → Bool) × Bool) ⊕ (Fin t → Bool)
  let rootNode : Node := ⟨⟨0, by omega⟩, Fin.elim0⟩
  let childNode (k : Fin t) (w : Fin k.1 → Bool) (bit : Bool) : Node :=
    ⟨⟨k.1 + 1, by omega⟩, Fin.snoc w bit⟩
  let arity : Mod → ℕ := Sum.elim (fun _ => 1) (Sum.elim (fun _ => 3) (fun _ => 1))
  let net : ∀ m : Mod, TensorNet K (arity m) := fun m =>
    match m with
    | Sum.inl () => singleVertNet 1 (fun a => if a 0 = true then 1 else 0)
    | Sum.inr (Sum.inl ⟨_, _, bit⟩) =>
        singleVertNet 3 (fun a => if a 2 = (a 0 && (a 1 == bit)) then 1 else 0)
    | Sum.inr (Sum.inr z) => singleVertNet 1 (fun a => if a 0 = true then f z else 1)
  let wire : ∀ m : Mod, Fin (arity m) → Node ⊕ Fin t := fun m =>
    match m with
    | Sum.inl () => fun _ => Sum.inl rootNode
    | Sum.inr (Sum.inl ⟨k, w, bit⟩) => fun q =>
        if q.1 = 0 then Sum.inl ⟨⟨k.1, by omega⟩, w⟩
        else if q.1 = 1 then Sum.inr k
        else Sum.inl (childNode k w bit)
    | Sum.inr (Sum.inr z) => fun _ => Sum.inl ⟨⟨t, by omega⟩, z⟩
  have hTriv : ∀ m : Mod, (net m).isTrivalent := fun m => by
    rcases m with ⟨⟩ | ⟨k, w, bit⟩ | z
    · dsimp only [net, arity, Sum.elim]; exact singleVertNet_triv (by omega) _
    · dsimp only [net, arity, Sum.elim]; exact singleVertNet_triv (by omega) _
    · dsimp only [net, arity, Sum.elim]; exact singleVertNet_triv (by omega) _
  obtain ⟨N, hNtriv, hNeval, _⟩ := compileTrivModNet Node Mod arity net hTriv wire
  refine ⟨N, hNtriv, ?_⟩
  funext x
  rw [hNeval x]
  let good : Node → Bool := fun ⟨k, w⟩ => decide (∀ i : Fin k.1, x ⟨i.1, by omega⟩ = w i)
  have hterm : ∀ assign : Node → Bool,
      (∏ m : Mod, (net m).eval (fun p => Sum.elim assign x (wire m p))) =
      if assign = good then f x else 0 := by
    intro assign
    rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_unique]
    have hroot : (net (Sum.inl ())).eval (fun p => Sum.elim assign x (wire (Sum.inl ()) p)) =
        if assign rootNode = true then 1 else 0 := singleVertNet_eval 1 _ _
    have hint : (∏ p : Σ k : Fin t, (Fin k.1 → Bool) × Bool,
        (net (Sum.inr (Sum.inl p))).eval
          (fun q => Sum.elim assign x (wire (Sum.inr (Sum.inl p)) q))) =
        if ∀ (k : Fin t) (w : Fin k.1 → Bool) (bit : Bool),
            assign (childNode k w bit) = (assign ⟨⟨k.1, by omega⟩, w⟩ && (x k == bit))
        then 1 else 0 := by
      have h1 : ∀ p : Σ k : Fin t, (Fin k.1 → Bool) × Bool,
          (net (Sum.inr (Sum.inl p))).eval
            (fun q => Sum.elim assign x (wire (Sum.inr (Sum.inl p)) q)) =
          if assign (childNode p.1 p.2.1 p.2.2) =
              (assign ⟨⟨p.1.1, by omega⟩, p.2.1⟩ && (x p.1 == p.2.2)) then 1 else 0 :=
        fun ⟨_, _, _⟩ => singleVertNet_eval 3 _ _
      simp_rw [h1]
      by_cases hall : ∀ (k : Fin t) (w : Fin k.1 → Bool) (bit : Bool),
          assign (childNode k w bit) = (assign ⟨⟨k.1, by omega⟩, w⟩ && (x k == bit))
      · rw [if_pos hall]; exact Finset.prod_eq_one fun ⟨k, w, bit⟩ _ => if_pos (hall k w bit)
      · rw [if_neg hall]
        have hex : ∃ p : Σ k : Fin t, (Fin k.1 → Bool) × Bool,
            assign (childNode p.1 p.2.1 p.2.2) ≠
              (assign ⟨⟨p.1.1, by omega⟩, p.2.1⟩ && (x p.1 == p.2.2)) := by
          by_contra hno; apply hall; intro k w bit
          by_contra hne; exact hno ⟨⟨k, (w, bit)⟩, hne⟩
        obtain ⟨p, hp⟩ := hex
        exact Finset.prod_eq_zero (Finset.mem_univ p) (if_neg hp)
    rw [hroot, hint]
    by_cases hgood : assign = good
    · rw [if_pos hgood]; subst hgood
      have hr : good rootNode = true := by simp [good, rootNode]
      have hi : ∀ (k : Fin t) (w : Fin k.1 → Bool) (bit : Bool),
          good (childNode k w bit) = (good ⟨⟨k.1, by omega⟩, w⟩ && (x k == bit)) := by
        intro k w bit
        dsimp only [good, childNode]
        rw [Bool.eq_iff_iff]
        simp only [decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]
        constructor
        · intro h
          refine ⟨fun i => ?_, ?_⟩
          · simpa [Fin.snoc, i.2] using h ⟨i.1, by omega⟩
          · simpa [Fin.snoc] using h ⟨k.1, by omega⟩
        · rintro ⟨hw, hbit⟩ ⟨i, hi⟩
          by_cases hlt : i < k.1
          · simpa [Fin.snoc, hlt] using hw ⟨i, hlt⟩
          · have heq : i = k.1 := by omega
            subst heq; simpa [Fin.snoc] using hbit
      rw [if_pos hr, if_pos hi, one_mul, one_mul]
      have hleaf : ∀ z : Fin t → Bool,
          (net (Sum.inr (Sum.inr z))).eval
            (fun p => Sum.elim good x (wire (Sum.inr (Sum.inr z)) p)) =
          if z = x then f x else 1 := by
        intro z
        have hstep := singleVertNet_eval 1 (fun a => if a 0 then f z else 1)
          (fun p => Sum.elim good x (wire (Sum.inr (Sum.inr z)) p))
        have hgz : good ⟨⟨t, by omega⟩, z⟩ = true ↔ z = x := by
          simp only [good, decide_eq_true_eq]
          exact ⟨fun h => funext fun i => (h i).symm, fun h i => by rw [h]⟩
        have hval : (net (Sum.inr (Sum.inr z))).eval
            (fun p => Sum.elim good x (wire (Sum.inr (Sum.inr z)) p)) =
            if good ⟨⟨t, by omega⟩, z⟩ = true then f z else 1 := hstep
        rw [hval]
        by_cases hzx : z = x
        · subst hzx; rw [if_pos (hgz.mpr rfl), if_pos rfl]
        · rw [if_neg (mt hgz.mp hzx), if_neg hzx]
      simp_rw [hleaf]
      rw [Finset.prod_eq_single x]
      · rw [if_pos rfl]
      · intro z _ hzx; rw [if_neg hzx]
      · intro hx; exact absurd (Finset.mem_univ x) hx
    · rw [if_neg hgood]
      by_cases hcond : assign rootNode = true ∧
          ∀ (k : Fin t) (w : Fin k.1 → Bool) (bit : Bool),
            assign (childNode k w bit) = (assign ⟨⟨k.1, by omega⟩, w⟩ && (x k == bit))
      · exfalso; apply hgood; funext ⟨⟨kv, hkv⟩, w⟩
        induction kv with
        | zero =>
          have hw : w = Fin.elim0 := funext fun i => i.elim0
          subst hw; exact hcond.1.trans (by simp [good])
        | succ k ih =>
          let w0 : Fin k → Bool := fun i => w ⟨i.1, by dsimp only; omega⟩
          let bit : Bool := w ⟨k, by dsimp only; omega⟩
          have hw : w = Fin.snoc w0 bit := by
            funext ⟨i, hi⟩
            by_cases hlt : i < k
            · simp [Fin.snoc, hlt, w0]
            · have heq : i = k := by dsimp only at hi; omega
              subst heq; simp [Fin.snoc, bit]
          have hch : (⟨⟨k + 1, hkv⟩, w⟩ : Node) = childNode ⟨k, by omega⟩ w0 bit := by
            simp [childNode, hw]
          rw [hch, hcond.2 ⟨k, by omega⟩ w0 bit, ih (by omega) w0]
          dsimp only [good, childNode]
          rw [Bool.eq_iff_iff]
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
          constructor
          · rintro ⟨hw', hb'⟩ ⟨i, hi⟩
            by_cases hlt : i < k
            · simpa [Fin.snoc, hlt] using hw' ⟨i, hlt⟩
            · have heq : i = k := by omega
              subst heq; simpa [Fin.snoc] using hb'
          · intro h
            refine ⟨fun i => ?_, ?_⟩
            · simpa [Fin.snoc, i.2] using h ⟨i.1, by omega⟩
            · simpa [Fin.snoc] using h ⟨k, by omega⟩
      · by_cases h1 : assign rootNode = true
        · have h2 : ¬ ∀ (k : Fin t) (w : Fin k.1 → Bool) (bit : Bool),
              assign (childNode k w bit) = (assign ⟨⟨k.1, by omega⟩, w⟩ && (x k == bit)) :=
            fun h => hcond ⟨h1, h⟩
          rw [if_pos h1, if_neg h2]; ring
        · rw [if_neg h1]; ring
  simp_rw [hterm]
  exact sum_ite_eq_val good (f x)

private lemma netVol_exists_optimal {K : Type} [Field K] {n : ℕ} (U : (Fin n → Bool) → K) :
    ∃ N : TensorNet K n, N.isTrivalent ∧ N.eval = U ∧ N.size = netVol K U := by
  obtain ⟨N₀, hT₀, hE₀⟩ := exists_trivalent_any n U
  exact Nat.sInf_mem (s := { s : ℕ | ∃ N : TensorNet K n, N.isTrivalent ∧ N.eval = U ∧ N.size = s })
    ⟨N₀.size, N₀, hT₀, hE₀, rfl⟩

private lemma bitsToNat_natToBits {B n : ℕ} (hn : n < 2 ^ B) :
    bitsToNat (fun b : Fin B => Nat.testBit n b.1) = n := by
  induction B generalizing n with
  | zero => simp [bitsToNat]; omega
  | succ B ih =>
    unfold bitsToNat
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Fin.val_succ]
    have hlt : n / 2 < 2 ^ B := by rw [pow_succ, mul_comm] at hn; omega
    have hsum : (∑ i : Fin B, (if Nat.testBit n (i.1 + 1) then 2 ^ (i.1 + 1) else 0)) =
        2 * bitsToNat (fun i : Fin B => Nat.testBit (n / 2) i.1) := by
      unfold bitsToNat; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only; rw [← Nat.testBit_div_two, pow_succ, mul_comm (2 ^ i.1) 2]; split_ifs <;> simp
    rw [hsum, ih hlt]
    have h0 : (if Nat.testBit n 0 = true then 1 else 0) = n % 2 := by
      rw [Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
    rw [h0]; omega

private lemma bitsToNat_testBit {B : ℕ} (a : Fin B → Bool) (i : Fin B) :
    Nat.testBit (bitsToNat a) i.1 = a i := by
  induction B with
  | zero => exact i.elim0
  | succ B ih =>
    have hstep : bitsToNat a = (if a 0 then 1 else 0) + 2 * bitsToNat (fun j : Fin B => a j.succ) := by
      unfold bitsToNat; rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, pow_zero]
      congr 1
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Fin.val_succ, pow_succ]; split_ifs <;> ring
    rw [hstep]
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.val_zero, Nat.testBit_zero]
      cases h0 : a 0 <;> simp [Nat.add_mul_mod_self_left]
    | succ j =>
      simp only [Fin.val_succ, ← Nat.testBit_div_two]
      have hdiv : ((if a 0 = true then 1 else 0) + 2 * bitsToNat (fun k : Fin B => a k.succ)) / 2 =
          bitsToNat (fun k : Fin B => a k.succ) := by
        cases a 0 <;> (simp; try omega)
      rw [hdiv, ih (fun k : Fin B => a k.succ) j]

private lemma bitsToNat_injective {B : ℕ} : Function.Injective (bitsToNat (m := B)) := by
  intro a b h; funext i; rw [← bitsToNat_testBit a i, ← bitsToNat_testBit b i, h]

private lemma bitsToNat_eq_zero_iff {B : ℕ} (a : Fin B → Bool) :
    bitsToNat a = 0 ↔ ∀ i : Fin B, a i = false := by
  constructor
  · intro h i
    have ht := bitsToNat_testBit a i
    rw [h, Nat.zero_testBit] at ht; exact ht.symm
  · intro h; unfold bitsToNat; exact Finset.sum_eq_zero fun i _ => by simp [h i]

private lemma bitsToNat_zero {m : ℕ} : bitsToNat (fun _ : Fin m => false) = 0 :=
  (bitsToNat_eq_zero_iff _).mpr fun _ => rfl

private lemma bitsToNat_concat {B1 B2 : ℕ} (f : Fin (B1 + B2) → Bool) :
    bitsToNat f =
      bitsToNat (fun i : Fin B1 => f ⟨i.1, by omega⟩) +
      2 ^ B1 * bitsToNat (fun j : Fin B2 => f ⟨B1 + j.1, by omega⟩) := by
  unfold bitsToNat
  rw [Fin.sum_univ_add]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Fin.natAdd, pow_add]
  split_ifs <;> ring

private lemma condZeroPinNet_exists {K : Type} [Field K] (B : ℕ) :
    ∃ N : TensorNet K (1 + B),
      N.isTrivalent ∧
      (∀ x : Fin (1 + B) → Bool,
        N.eval x =
          if x ⟨0, by omega⟩ = false → ∀ i : Fin B, x ⟨1 + i.1, by omega⟩ = false
          then 1 else 0) ∧
      N.size ≤ 12 * (B + 1) := by
  let net : Fin B → TensorNet K 2 := fun _ =>
    singleVertNet 2 (fun a => if a 0 = false → a 1 = false then 1 else 0)
  let wire : ∀ i : Fin B, Fin 2 → Empty ⊕ Fin (1 + B) := fun i q =>
    if q.1 = 0 then Sum.inr ⟨0, by omega⟩ else Sum.inr ⟨1 + i.1, by omega⟩
  obtain ⟨N, hT, hE, hS⟩ :=
    compileTrivModNet Empty (Fin B) (fun _ => 2) net
      (fun _ => singleVertNet_triv (by omega) _) wire
  refine ⟨N, hT, ?_, ?_⟩
  · intro x
    rw [hE x, Fintype.sum_unique]
    have hf : ∀ (a : Empty → Bool) (i : Fin B),
        (net i).eval (fun p => Sum.elim a x (wire i p)) =
        if x ⟨0, by omega⟩ = false → x ⟨1 + i.1, by omega⟩ = false then 1 else 0 := fun _ _ =>
      singleVertNet_eval 2 _ _
    simp_rw [hf]
    by_cases h : x ⟨0, by omega⟩ = false → ∀ i : Fin B, x ⟨1 + i.1, by omega⟩ = false
    · rw [if_pos h]; exact Finset.prod_eq_one fun i _ => if_pos (fun hc => h hc i)
    · rw [if_neg h]
      have hex : ∃ i : Fin B, ¬ (x ⟨0, by omega⟩ = false → x ⟨1 + i.1, by omega⟩ = false) := by
        by_contra hno; apply h; intro hc i
        by_contra hne; exact hno ⟨i, fun h' => hne (h' hc)⟩
      obtain ⟨i, hi⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  · refine le_trans hS ?_
    have hsz : ∀ i : Fin B, 3 * (net i).size = 9 := fun _ => rfl
    simp_rw [hsz]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Fintype.card_empty]
    omega

/-- Disjoint union (exact tensor product) of an indexed family of `TensorNet`s over a given
    bijection of external legs. Preserves every vertex degree and table verbatim and has exact
    size equal to the sum of the component sizes. -/
private lemma tensorNetProd_exists {K : Type} [Field K] {ι : Type} [Fintype ι]
    (n : ι → ℕ) (nets : ∀ i : ι, TensorNet K (n i))
    (totExt : ℕ) (eExt : (Σ i : ι, Fin (n i)) ≃ Fin totExt) :
    ∃ N : TensorNet K totExt,
      (∀ v : Fin N.numVerts,
        ∃ (i : ι) (v₀ : Fin (nets i).numVerts) (hdeg : N.deg v = (nets i).deg v₀),
          ∀ y : Fin (N.deg v) → Bool,
            N.table v y = (nets i).table v₀ (fun q => y (Fin.cast hdeg.symm q))) ∧
      (∀ x : Fin totExt → Bool,
        N.eval x = ∏ i : ι, (nets i).eval (fun b => x (eExt ⟨i, b⟩))) ∧
      N.size = ∑ i : ι, (nets i).size := by
  let V_tot : ℕ := ∑ i : ι, (nets i).numVerts
  let E_tot : ℕ := ∑ i : ι, (nets i).numIntEdges
  have hVcard : Fintype.card (Σ i : ι, Fin (nets i).numVerts) = V_tot := by simp [V_tot]
  have hEcard : Fintype.card (Σ i : ι, Fin (nets i).numIntEdges) = E_tot := by simp [E_tot]
  let eV : (Σ i : ι, Fin (nets i).numVerts) ≃ Fin V_tot := Fintype.equivFinOfCardEq hVcard
  let eE : (Σ i : ι, Fin (nets i).numIntEdges) ≃ Fin E_tot := Fintype.equivFinOfCardEq hEcard
  let degN (v : Fin V_tot) : ℕ := (nets (eV.symm v).1).deg (eV.symm v).2
  let wireOf (q : Σ i : ι, Fin (nets i).numVerts) (p : Fin ((nets q.1).deg q.2)) : Fin E_tot ⊕ Fin totExt :=
    match (nets q.1).wire q.2 p with
    | Sum.inl e => Sum.inl (eE ⟨q.1, e⟩)
    | Sum.inr b => Sum.inr (eExt ⟨q.1, b⟩)
  let wireN (v : Fin V_tot) (p : Fin (degN v)) : Fin E_tot ⊕ Fin totExt := wireOf (eV.symm v) p
  have hWire_at : ∀ (i : ι) (v₀ : Fin (nets i).numVerts) (v : Fin V_tot)
      (hv : eV.symm v = ⟨i, v₀⟩) (p₀ : Fin ((nets i).deg v₀)) (p : Fin (degN v)),
      p.1 = p₀.1 →
      wireN v p = Sum.map (fun e => eE ⟨i, e⟩) (fun b => eExt ⟨i, b⟩) ((nets i).wire v₀ p₀) := by
    intro i v₀ v hv p₀ p hp
    have hgen : ∀ (q : Σ i : ι, Fin (nets i).numVerts) (hq : q = ⟨i, v₀⟩)
        (r : Fin ((nets q.1).deg q.2)), r.1 = p₀.1 →
        wireOf q r = Sum.map (fun e => eE ⟨i, e⟩) (fun b => eExt ⟨i, b⟩) ((nets i).wire v₀ p₀) := by
      rintro _ rfl r hr
      have : r = p₀ := Fin.ext hr
      subst this; dsimp only [wireOf]; cases (nets i).wire v₀ r <;> rfl
    exact hgen (eV.symm v) hv p hp
  let N : TensorNet K totExt :=
    { numVerts := V_tot
      numIntEdges := E_tot
      deg := degN
      wire := wireN
      int_deg_le_two := fun e => by
        let i₀ := (eE.symm e).1
        let e₀ := (eE.symm e).2
        have hcard : (Finset.univ.filter fun vp : Σ v : Fin V_tot, Fin (degN v) =>
            wireN vp.1 vp.2 = Sum.inl e).card =
            (Finset.univ.filter fun vp : Σ v : Fin (nets i₀).numVerts, Fin ((nets i₀).deg v) =>
              (nets i₀).wire vp.1 vp.2 = Sum.inl e₀).card := by
          symm
          refine Finset.card_bij
            (fun vp _ => ⟨eV ⟨i₀, vp.1⟩, Fin.cast (by dsimp only [degN]; rw [eV.symm_apply_apply]) vp.2⟩)
            ?_ ?_ ?_
          · intro vp hvp
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hvp ⊢
            rw [hWire_at i₀ vp.1 (eV ⟨i₀, vp.1⟩) (eV.symm_apply_apply _) vp.2 _ (by simp), hvp]
            exact congrArg Sum.inl (eE.apply_symm_apply e)
          · intro vp₁ _ vp₂ _ heq
            have h1 : eV ⟨i₀, vp₁.1⟩ = eV ⟨i₀, vp₂.1⟩ := congrArg Sigma.fst heq
            have hv : vp₁.1 = vp₂.1 := eq_of_heq (Sigma.mk.inj (eV.injective h1)).2
            cases vp₁ with | mk v₁ p₁ =>
            cases vp₂ with | mk v₂ p₂ =>
            dsimp only at hv; subst hv
            have hp : p₁.1 = p₂.1 := by
              have hval := congrArg (fun x : Σ v : Fin V_tot, Fin (degN v) => x.2.1) heq
              simpa using hval
            exact Sigma.ext rfl (heq_of_eq (Fin.ext hp))
          · intro vp hvp
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hvp
            cases hpair : eV.symm vp.1 with | mk i₁ v₁ =>
            have hdeg : degN vp.1 = (nets i₁).deg v₁ := by dsimp only [degN]; rw [hpair]
            let p₁ : Fin ((nets i₁).deg v₁) := Fin.cast hdeg vp.2
            have hw := hWire_at i₁ v₁ vp.1 hpair p₁ vp.2 (by simp [p₁])
            rw [hw] at hvp
            cases hw0 : (nets i₁).wire v₁ p₁ with
            | inr b => rw [hw0] at hvp; exact absurd hvp (by simp)
            | inl e₁ =>
              rw [hw0] at hvp
              have heqE : (⟨i₁, e₁⟩ : Σ i, Fin (nets i).numIntEdges) = ⟨i₀, e₀⟩ := by
                have h1 : eE ⟨i₁, e₁⟩ = e := Sum.inl.inj hvp
                calc (⟨i₁, e₁⟩ : Σ i, Fin (nets i).numIntEdges)
                    = eE.symm (eE ⟨i₁, e₁⟩) := (eE.symm_apply_apply _).symm
                  _ = eE.symm e := congrArg eE.symm h1
                  _ = ⟨i₀, e₀⟩ := rfl
              have hi : i₁ = i₀ := congrArg Sigma.fst heqE
              subst hi
              have he1 : e₁ = e₀ := eq_of_heq (Sigma.mk.inj heqE).2
              subst he1
              refine ⟨⟨v₁, p₁⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw0⟩, ?_⟩
              have hveq : eV ⟨i₀, v₁⟩ = vp.1 := by rw [← hpair, eV.apply_symm_apply]
              exact Sigma.ext hveq ((Fin.heq_ext_iff (congrArg degN hveq)).mpr (by simp [p₁]))
        rw [hcard]; exact (nets i₀).int_deg_le_two e₀
      ext_deg_le_one := fun b => by
        let i₀ := (eExt.symm b).1
        let b₀ := (eExt.symm b).2
        have hcard : (Finset.univ.filter fun vp : Σ v : Fin V_tot, Fin (degN v) =>
            wireN vp.1 vp.2 = Sum.inr b).card =
            (Finset.univ.filter fun vp : Σ v : Fin (nets i₀).numVerts, Fin ((nets i₀).deg v) =>
              (nets i₀).wire vp.1 vp.2 = Sum.inr b₀).card := by
          symm
          refine Finset.card_bij
            (fun vp _ => ⟨eV ⟨i₀, vp.1⟩, Fin.cast (by dsimp only [degN]; rw [eV.symm_apply_apply]) vp.2⟩)
            ?_ ?_ ?_
          · intro vp hvp
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hvp ⊢
            rw [hWire_at i₀ vp.1 (eV ⟨i₀, vp.1⟩) (eV.symm_apply_apply _) vp.2 _ (by simp), hvp]
            exact congrArg Sum.inr (eExt.apply_symm_apply b)
          · intro vp₁ _ vp₂ _ heq
            have h1 : eV ⟨i₀, vp₁.1⟩ = eV ⟨i₀, vp₂.1⟩ := congrArg Sigma.fst heq
            have hv : vp₁.1 = vp₂.1 := eq_of_heq (Sigma.mk.inj (eV.injective h1)).2
            cases vp₁ with | mk v₁ p₁ =>
            cases vp₂ with | mk v₂ p₂ =>
            dsimp only at hv; subst hv
            have hp : p₁.1 = p₂.1 := by
              have hval := congrArg (fun x : Σ v : Fin V_tot, Fin (degN v) => x.2.1) heq
              simpa using hval
            exact Sigma.ext rfl (heq_of_eq (Fin.ext hp))
          · intro vp hvp
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hvp
            cases hpair : eV.symm vp.1 with | mk i₁ v₁ =>
            have hdeg : degN vp.1 = (nets i₁).deg v₁ := by dsimp only [degN]; rw [hpair]
            let p₁ : Fin ((nets i₁).deg v₁) := Fin.cast hdeg vp.2
            have hw := hWire_at i₁ v₁ vp.1 hpair p₁ vp.2 (by simp [p₁])
            rw [hw] at hvp
            cases hw0 : (nets i₁).wire v₁ p₁ with
            | inl e => rw [hw0] at hvp; exact absurd hvp (by simp)
            | inr b₁ =>
              rw [hw0] at hvp
              have heqB : (⟨i₁, b₁⟩ : Σ i, Fin (n i)) = ⟨i₀, b₀⟩ := by
                have h1 : eExt ⟨i₁, b₁⟩ = b := Sum.inr.inj hvp
                calc (⟨i₁, b₁⟩ : Σ i, Fin (n i))
                    = eExt.symm (eExt ⟨i₁, b₁⟩) := (eExt.symm_apply_apply _).symm
                  _ = eExt.symm b := congrArg eExt.symm h1
                  _ = ⟨i₀, b₀⟩ := rfl
              have hi : i₁ = i₀ := congrArg Sigma.fst heqB
              subst hi
              have hb1 : b₁ = b₀ := eq_of_heq (Sigma.mk.inj heqB).2
              subst hb1
              refine ⟨⟨v₁, p₁⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw0⟩, ?_⟩
              have hveq : eV ⟨i₀, v₁⟩ = vp.1 := by rw [← hpair, eV.apply_symm_apply]
              exact Sigma.ext hveq ((Fin.heq_ext_iff (congrArg degN hveq)).mpr (by simp [p₁]))
        rw [hcard]; exact (nets i₀).ext_deg_le_one b₀
      table := fun v y => (nets (eV.symm v).1).table (eV.symm v).2 y }
  refine ⟨N, ?_, ?_, ?_⟩
  · intro v
    exact ⟨(eV.symm v).1, (eV.symm v).2, rfl, fun y => rfl⟩
  · intro x
    unfold TensorNet.eval
    let eAssign : (Fin E_tot → Bool) ≃ (∀ i : ι, Fin (nets i).numIntEdges → Bool) :=
      { toFun := fun a i e => a (eE ⟨i, e⟩)
        invFun := fun f e => f (eE.symm e).1 (eE.symm e).2
        left_inv := fun a => funext fun e => by
          change a (eE (eE.symm e)) = a e; rw [eE.apply_symm_apply]
        right_inv := fun f => funext fun i => funext fun e => by
          dsimp only; rw [eE.symm_apply_apply] }
    rw [Fintype.sum_equiv eAssign
      (fun a => ∏ v : Fin V_tot, N.table v (fun p => Sum.elim a x (N.wire v p)))
      (fun f => ∏ i : ι, ∏ v₀ : Fin (nets i).numVerts,
        (nets i).table v₀ (fun p => Sum.elim (f i) (fun b => x (eExt ⟨i, b⟩)) ((nets i).wire v₀ p)))]
    · convert (Fintype.prod_sum (fun i a => ∏ v₀ : Fin (nets i).numVerts,
        (nets i).table v₀ (fun p => Sum.elim a (fun b => x (eExt ⟨i, b⟩)) ((nets i).wire v₀ p)))).symm
    · intro a
      rw [Fintype.prod_equiv eV.symm
        (fun v => N.table v (fun p => Sum.elim a x (N.wire v p)))
        (fun iv => (nets iv.1).table iv.2
          (fun p => Sum.elim (eAssign a iv.1) (fun b => x (eExt ⟨iv.1, b⟩)) ((nets iv.1).wire iv.2 p)))]
      · rw [Fintype.prod_sigma]
      · intro v
        dsimp only [N, wireN, wireOf, degN, eAssign]
        congr 1; funext p
        cases hw : (nets (eV.symm v).1).wire (eV.symm v).2 p with
        | inl e => rfl
        | inr b => rfl
  · have hExtCard : totExt = ∑ i : ι, n i := by
      have h1 := Fintype.card_congr eExt
      simp only [Fintype.card_sigma, Fintype.card_fin] at h1
      exact h1.symm
    change V_tot + E_tot + totExt = ∑ i : ι, ((nets i).numVerts + (nets i).numIntEdges + n i)
    rw [hExtCard]
    dsimp only [V_tot, E_tot]
    simp only [Finset.sum_add_distrib]

/-! ## Section 2: Part 1a & 1b — Pure Combinatorics of Dyadic Bucket Allocation -/

private lemma dyadic_capacity_le (P L_dy C_tot : ℕ) :
    let N_b (b : Fin (L_dy + 1)) : ℕ := if b.1 = 0 then P else min P ((2 * C_tot) / 2 ^ b.1)
    (∑ b : Fin (L_dy + 1), 2 ^ b.1 * N_b b) ≤ P + 2 * L_dy * C_tot := by
  intro N_b
  rw [Fin.sum_univ_succ]
  have h0 : 2 ^ (0 : Fin (L_dy + 1)).1 * N_b 0 = P := by simp [N_b]
  have htail : (∑ b : Fin L_dy, 2 ^ (b.succ : Fin (L_dy + 1)).1 * N_b b.succ) ≤
      2 * L_dy * C_tot := by
    calc (∑ b : Fin L_dy, 2 ^ (b.succ : Fin (L_dy + 1)).1 * N_b b.succ)
        ≤ ∑ _b : Fin L_dy, (2 * C_tot) := by
          refine Finset.sum_le_sum fun b _ => ?_
          dsimp only [N_b]
          have hne : (b.succ : Fin (L_dy + 1)).1 ≠ 0 := by simp
          rw [if_neg hne]
          calc 2 ^ (b.succ : Fin (L_dy + 1)).1 * min P ((2 * C_tot) / 2 ^ (b.succ : Fin (L_dy + 1)).1)
              ≤ 2 ^ (b.succ : Fin (L_dy + 1)).1 * ((2 * C_tot) / 2 ^ (b.succ : Fin (L_dy + 1)).1) :=
                Nat.mul_le_mul_left _ (min_le_right _ _)
            _ ≤ 2 * C_tot := Nat.mul_div_le _ _
      _ = L_dy * (2 * C_tot) := by simp
      _ = 2 * L_dy * C_tot := by ring
  rw [h0]; omega

private lemma dyadic_chunks_le (P L_dy C_tot w : ℕ) (hw : 1 ≤ w) :
    let N_b (b : Fin (L_dy + 1)) : ℕ := if b.1 = 0 then P else min P ((2 * C_tot) / 2 ^ b.1)
    (∑ b : Fin (L_dy + 1), N_b b * ((2 ^ b.1 + w - 1) / w)) * w ≤
      P + 2 * L_dy * C_tot + (L_dy + 1) * P * w := by
  intro N_b
  rw [Finset.sum_mul]
  have hstep : ∀ b : Fin (L_dy + 1),
      N_b b * ((2 ^ b.1 + w - 1) / w) * w ≤ 2 ^ b.1 * N_b b + P * w := by
    intro b
    have hdiv : ((2 ^ b.1 + w - 1) / w) * w ≤ 2 ^ b.1 + w := by
      have h1 := Nat.div_mul_le_self (2 ^ b.1 + w - 1) w
      have h2 := Nat.two_pow_pos b.1
      omega
    have hNb : N_b b ≤ P := by dsimp only [N_b]; split_ifs <;> [exact le_rfl; exact min_le_left _ _]
    calc N_b b * ((2 ^ b.1 + w - 1) / w) * w
        = N_b b * (((2 ^ b.1 + w - 1) / w) * w) := Nat.mul_assoc _ _ _
      _ ≤ N_b b * (2 ^ b.1 + w) := Nat.mul_le_mul_left _ hdiv
      _ = 2 ^ b.1 * N_b b + N_b b * w := by ring
      _ ≤ 2 ^ b.1 * N_b b + P * w := Nat.add_le_add_left (Nat.mul_le_mul_right w hNb) _
  calc (∑ b : Fin (L_dy + 1), N_b b * ((2 ^ b.1 + w - 1) / w) * w)
      ≤ ∑ b : Fin (L_dy + 1), (2 ^ b.1 * N_b b + P * w) := Finset.sum_le_sum fun b _ => hstep b
    _ = (∑ b : Fin (L_dy + 1), 2 ^ b.1 * N_b b) + (L_dy + 1) * P * w := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        ring
    _ ≤ P + 2 * L_dy * C_tot + (L_dy + 1) * P * w :=
        Nat.add_le_add_right (dyadic_capacity_le P L_dy C_tot) _

private lemma dyBucket_iff_least (L_dy c : ℕ) (b : Fin (L_dy + 1)) :
    (c ≤ 2 ^ L_dy ∧ b.1 = (⟨min L_dy (if c ≤ 1 then 0 else Nat.clog 2 c), by omega⟩ : Fin (L_dy + 1)).1) ↔
    (c ≤ 2 ^ b.1 ∧ ∀ b' : Fin (L_dy + 1), b'.1 < b.1 → ¬ (c ≤ 2 ^ b'.1)) := by
  dsimp only
  constructor
  · rintro ⟨hcL, hbeq⟩
    by_cases hc1 : c ≤ 1
    · rw [if_pos hc1, Nat.min_zero] at hbeq
      refine ⟨by rw [hbeq]; simp; omega, fun b' hb' => by omega⟩
    · rw [if_neg hc1] at hbeq
      have hclog_le : Nat.clog 2 c ≤ L_dy := Nat.clog_le_iff_le_pow (by omega) |>.mpr hcL
      rw [min_eq_right hclog_le] at hbeq
      refine ⟨by rw [hbeq]; exact Nat.le_pow_clog (by omega) c, fun b' hb' hle => ?_⟩
      have := (Nat.clog_le_iff_le_pow (by omega)).mpr hle
      omega
  · rintro ⟨hcb, hleast⟩
    have hcL : c ≤ 2 ^ L_dy := le_trans hcb (Nat.pow_le_pow_right (by omega) (by omega))
    refine ⟨hcL, ?_⟩
    by_cases hc1 : c ≤ 1
    · rw [if_pos hc1, Nat.min_zero]
      by_contra hne
      exact hleast ⟨0, by omega⟩ (by dsimp only; omega) (by simp; omega)
    · rw [if_neg hc1]
      have hclog_le : Nat.clog 2 c ≤ L_dy := (Nat.clog_le_iff_le_pow (by omega)).mpr hcL
      rw [min_eq_right hclog_le]
      have h1 : Nat.clog 2 c ≤ b.1 := (Nat.clog_le_iff_le_pow (by omega)).mpr hcb
      have h2 : ¬ (Nat.clog 2 c < b.1) := fun hlt =>
        hleast ⟨Nat.clog 2 c, by omega⟩ hlt (Nat.le_pow_clog (by omega) c)
      omega

private lemma dyadic_canonical_exists_unique (P L_dy C_tot : ℕ)
    (charge : Fin P → ℕ) (hChg : ∀ y : Fin P, charge y ≤ 2 ^ L_dy)
    (hSum : (∑ y : Fin P, charge y) ≤ C_tot) :
    let N_b (b : Fin (L_dy + 1)) : ℕ := if b.1 = 0 then P else min P ((2 * C_tot) / 2 ^ b.1)
    let dyBucket (c : ℕ) : Fin (L_dy + 1) := ⟨min L_dy (if c ≤ 1 then 0 else Nat.clog 2 c), by omega⟩
    ∃! data :
        (Fin P → ℕ) × (Fin P → ℕ) ×
        (∀ b : Fin (L_dy + 1), Fin (N_b b) → Bool) ×
        (∀ b : Fin (L_dy + 1), Fin (N_b b) → ℕ) ×
        (∀ b : Fin (L_dy + 1), Fin (N_b b) → ℕ),
      let b_y := data.1
      let s_y := data.2.1
      let occ := data.2.2.1
      let proc := data.2.2.2.1
      let chg := data.2.2.2.2
      (∀ y : Fin P, b_y y = (dyBucket (charge y)).1 ∧ s_y y < N_b (dyBucket (charge y))) ∧
      (∀ y₁ y₂ : Fin P, b_y y₁ = b_y y₂ → s_y y₁ = s_y y₂ → y₁ = y₂) ∧
      (∀ y : Fin P,
        ∃ (b : Fin (L_dy + 1)) (s : Fin (N_b b)),
          occ b s = true ∧ b.1 = b_y y ∧ s.1 = s_y y ∧
          proc b s = y.1 ∧ chg b s = charge y) ∧
      (∀ (b : Fin (L_dy + 1)) (s : Fin (N_b b)),
        occ b s = true →
          ∃ y : Fin P, b_y y = b.1 ∧ s_y y = s.1 ∧
            proc b s = y.1 ∧ chg b s = charge y) ∧
      (∀ (b : Fin (L_dy + 1)) (s : Fin (N_b b)),
        occ b s = false → proc b s = 0 ∧ chg b s = 0) ∧
      (∀ (b : Fin (L_dy + 1)) (s : Fin (N_b b)) (hs : s.1 + 1 < N_b b),
        occ b ⟨s.1 + 1, hs⟩ = true →
          occ b s = true ∧ proc b s < proc b ⟨s.1 + 1, hs⟩) := by
  intro N_b dyBucket
  let bucketSet (b : Fin (L_dy + 1)) : Finset (Fin P) :=
    Finset.univ.filter fun y : Fin P => dyBucket (charge y) = b
  have hCardLe : ∀ b : Fin (L_dy + 1), (bucketSet b).card ≤ N_b b := by
    intro b
    have hleP : (bucketSet b).card ≤ P := by
      calc (bucketSet b).card ≤ (Finset.univ : Finset (Fin P)).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = P := Fintype.card_fin P
    dsimp only [N_b]
    by_cases hb0 : b.1 = 0
    · rw [if_pos hb0]; exact hleP
    · rw [if_neg hb0]
      refine le_min hleP ?_
      rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos b.1)]
      have hlow : ∀ y ∈ bucketSet b, 2 ^ (b.1 - 1) < charge y := by
        intro y hy
        have hby : dyBucket (charge y) = b := (Finset.mem_filter.mp hy).2
        have hbyVal : b.1 = (dyBucket (charge y)).1 := (congrArg Fin.val hby).symm
        have hspec := (dyBucket_iff_least L_dy (charge y) b).mp ⟨hChg y, hbyVal⟩
        have hnot := hspec.2 ⟨b.1 - 1, by omega⟩ (by dsimp only; omega)
        dsimp only at hnot
        omega
      have hsum_b : (bucketSet b).card * 2 ^ (b.1 - 1) ≤ ∑ y ∈ bucketSet b, charge y := by
        calc (bucketSet b).card * 2 ^ (b.1 - 1)
            = ∑ _y ∈ bucketSet b, 2 ^ (b.1 - 1) := by simp
          _ ≤ ∑ y ∈ bucketSet b, charge y := Finset.sum_le_sum fun y hy => le_of_lt (hlow y hy)
      have hsub : (∑ y ∈ bucketSet b, charge y) ≤ C_tot :=
        le_trans (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)) hSum
      have hpow : 2 ^ b.1 = 2 * 2 ^ (b.1 - 1) := by
        have : b.1 = (b.1 - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ, mul_comm]
      rw [hpow]
      calc (bucketSet b).card * (2 * 2 ^ (b.1 - 1))
          = 2 * ((bucketSet b).card * 2 ^ (b.1 - 1)) := by ring
        _ ≤ 2 * C_tot := Nat.mul_le_mul_left 2 (le_trans hsum_b hsub)
  let emb (b : Fin (L_dy + 1)) : Fin (bucketSet b).card ↪o Fin P := (bucketSet b).orderEmbOfFin rfl
  let rankIn (b : Fin (L_dy + 1)) (y : Fin P) : ℕ :=
    (Finset.univ.filter fun y' : Fin P => y' < y ∧ dyBucket (charge y') = b).card
  have hEmbRank : ∀ (b : Fin (L_dy + 1)) (k : Fin (bucketSet b).card),
      rankIn b (emb b k) = k.1 := by
    intro b k
    have heq : (Finset.univ.filter fun y' : Fin P => y' < emb b k ∧ dyBucket (charge y') = b) =
        Finset.univ.image (fun j : Fin k.1 => emb b ⟨j.1, lt_trans j.2 k.2⟩) := by
      ext y'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨hlt, hby⟩
        have hmem : y' ∈ bucketSet b := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hby⟩
        have hrange : y' ∈ Set.range (emb b) := by
          rw [Finset.range_orderEmbOfFin]; exact hmem
        obtain ⟨j, hj⟩ := hrange
        have hjk : j < k := by rw [← (emb b).lt_iff_lt, hj]; exact hlt
        exact ⟨⟨j.1, hjk⟩, by exact hj⟩
      · rintro ⟨j, rfl⟩
        refine ⟨(emb b).strictMono (by show j.1 < k.1; exact j.2), ?_⟩
        have hmem := Finset.orderEmbOfFin_mem (bucketSet b) rfl ⟨j.1, lt_trans j.2 k.2⟩
        exact (Finset.mem_filter.mp hmem).2
    dsimp only [rankIn]; rw [heq, Finset.card_image_of_injective]
    · simp
    · intro j₁ j₂ hj; exact Fin.ext (Fin.mk.inj ((emb b).injective hj))
  have hMemEmb : ∀ (b : Fin (L_dy + 1)) (y : Fin P), dyBucket (charge y) = b →
      ∃ k : Fin (bucketSet b).card, emb b k = y ∧ k.1 = rankIn b y := by
    intro b y hby
    have hmem : y ∈ Set.range (emb b) := by
      rw [Finset.range_orderEmbOfFin]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hby⟩
    obtain ⟨k, hk⟩ := hmem
    exact ⟨k, hk, by rw [← hEmbRank b k, hk]⟩
  let b0 (y : Fin P) : ℕ := (dyBucket (charge y)).1
  let s0 (y : Fin P) : ℕ := rankIn (dyBucket (charge y)) y
  let occ0 (b : Fin (L_dy + 1)) (s : Fin (N_b b)) : Bool := decide (s.1 < (bucketSet b).card)
  let proc0 (b : Fin (L_dy + 1)) (s : Fin (N_b b)) : ℕ :=
    if hs : s.1 < (bucketSet b).card then (emb b ⟨s.1, hs⟩).1 else 0
  let chg0 (b : Fin (L_dy + 1)) (s : Fin (N_b b)) : ℕ :=
    if hs : s.1 < (bucketSet b).card then charge (emb b ⟨s.1, hs⟩) else 0
  refine ⟨(b0, s0, occ0, proc0, chg0), ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro y
      obtain ⟨k, _, hk⟩ := hMemEmb (dyBucket (charge y)) y rfl
      exact ⟨rfl, lt_of_lt_of_le (by dsimp only [s0]; rw [← hk]; exact k.2) (hCardLe _)⟩
    · intro y₁ y₂ hb hs
      have hbe : dyBucket (charge y₁) = dyBucket (charge y₂) := Fin.ext hb
      obtain ⟨k₁, hk₁, hr₁⟩ := hMemEmb (dyBucket (charge y₁)) y₁ rfl
      obtain ⟨k₂, hk₂, hr₂⟩ := hMemEmb (dyBucket (charge y₁)) y₂ hbe.symm
      have hkeq : k₁ = k₂ := Fin.ext (by
        dsimp only [s0] at hs; rw [← hbe] at hs; exact hr₁.trans (hs.trans hr₂.symm))
      rw [← hk₁, ← hk₂, hkeq]
    · intro y
      let b := dyBucket (charge y)
      obtain ⟨k, hk, hr⟩ := hMemEmb b y rfl
      let s : Fin (N_b b) := ⟨k.1, lt_of_lt_of_le k.2 (hCardLe b)⟩
      refine ⟨b, s, by simp [occ0, s, k.2], rfl, hr, ?_, ?_⟩
      · dsimp only [proc0, s]; rw [dif_pos k.2, hk]
      · dsimp only [chg0, s]; rw [dif_pos k.2, hk]
    · intro b s hs
      have hlt : s.1 < (bucketSet b).card := of_decide_eq_true hs
      let y := emb b ⟨s.1, hlt⟩
      have hby : dyBucket (charge y) = b :=
        (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem (bucketSet b) rfl ⟨s.1, hlt⟩)).2
      refine ⟨y, by dsimp only [b0]; rw [hby], ?_, ?_, ?_⟩
      · dsimp only [s0]; rw [hby]; exact hEmbRank b ⟨s.1, hlt⟩
      · dsimp only [proc0]; rw [dif_pos hlt]
      · dsimp only [chg0]; rw [dif_pos hlt]
    · intro b s hs
      have hge : ¬ (s.1 < (bucketSet b).card) := of_decide_eq_false hs
      exact ⟨by dsimp only [proc0]; rw [dif_neg hge], by dsimp only [chg0]; rw [dif_neg hge]⟩
    · intro b s hs hocc'
      have hlt' : s.1 + 1 < (bucketSet b).card := of_decide_eq_true hocc'
      have hlt : s.1 < (bucketSet b).card := by omega
      refine ⟨decide_eq_true hlt, ?_⟩
      dsimp only [proc0]; rw [dif_pos hlt, dif_pos hlt']
      exact (emb b).strictMono (by show s.1 < s.1 + 1; omega)
  · rintro ⟨b1, s1, occ1, proc1, chg1⟩ ⟨hBS, hInj, hFwd, hBwd, hZero, hMono⟩
    dsimp only at hBS hInj hFwd hBwd hZero hMono
    have hbEq : b1 = b0 := funext fun y => (hBS y).1
    have hPrefix : ∀ (b : Fin (L_dy + 1)) (s₁ s₂ : Fin (N_b b)), s₁ < s₂ →
        occ1 b s₂ = true → occ1 b s₁ = true ∧ proc1 b s₁ < proc1 b s₂ := by
      intro b s₁ s₂ hlt h2
      cases s₂ with | mk v₂ hv₂ =>
      induction v₂ with
      | zero => exact absurd hlt (by simp [Fin.lt_def])
      | succ m ih =>
        obtain ⟨hm, hpm⟩ := hMono b ⟨m, by omega⟩ hv₂ h2
        by_cases he : s₁.1 = m
        · have hs : s₁ = ⟨m, by omega⟩ := Fin.ext he
          rw [hs]; exact ⟨hm, hpm⟩
        · have hlt' : s₁ < ⟨m, by omega⟩ := by simp only [Fin.lt_def] at hlt ⊢; omega
          obtain ⟨h1, hp1⟩ := ih (by omega) hlt' hm
          exact ⟨h1, lt_trans hp1 hpm⟩
    have hOccCard : ∀ b : Fin (L_dy + 1),
        (Finset.univ.filter fun s : Fin (N_b b) => occ1 b s = true).card = (bucketSet b).card := by
      intro b
      refine Finset.card_bij
        (fun s hs => (hBwd b s (Finset.mem_filter.mp hs).2).choose) ?_ ?_ ?_
      · intro s hs
        have hsp := (hBwd b s (Finset.mem_filter.mp hs).2).choose_spec
        have hbe : (dyBucket (charge (hBwd b s (Finset.mem_filter.mp hs).2).choose)).1 = b.1 :=
          (congrFun hbEq _).symm.trans hsp.1
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext hbe⟩
      · intro s₁ hs₁ s₂ hs₂ heq
        have h1 := (hBwd b s₁ (Finset.mem_filter.mp hs₁).2).choose_spec
        have h2 := (hBwd b s₂ (Finset.mem_filter.mp hs₂).2).choose_spec
        rw [heq] at h1
        exact Fin.ext (h1.2.1.symm.trans h2.2.1)
      · intro y hy
        have hby : b1 y = b.1 := by rw [hbEq]; exact congrArg Fin.val (Finset.mem_filter.mp hy).2
        obtain ⟨b', s, hocc, hb', hs', hpr, _⟩ := hFwd y
        have hbb : b' = b := Fin.ext (hb'.trans hby)
        subst hbb
        refine ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hocc⟩, ?_⟩
        have hsp := (hBwd b' s hocc).choose_spec
        exact Fin.ext (hsp.2.2.1.symm.trans hpr)
    have hOccEq : occ1 = occ0 := by
      funext b s
      have hiff : occ1 b s = true ↔ s.1 < (bucketSet b).card := by
        constructor
        · intro ho
          have hsub : (Finset.univ.filter fun s' : Fin (N_b b) => s'.1 ≤ s.1) ⊆
              Finset.univ.filter fun s' : Fin (N_b b) => occ1 b s' = true := by
            intro s' hs'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs' ⊢
            by_cases he : s' = s
            · exact he ▸ ho
            · exact (hPrefix b s' s (lt_of_le_of_ne hs' he) ho).1
          have hc := Finset.card_le_card hsub
          have hL : (Finset.univ.filter fun s' : Fin (N_b b) => s'.1 ≤ s.1).card = s.1 + 1 := by
            have hfs : Finset.univ.filter (fun s' : Fin (N_b b) => s'.1 ≤ s.1) =
                Finset.attachFin (Finset.range (s.1 + 1)) (fun a ha => by
                  have := Finset.mem_range.mp ha; omega) := by
              ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_attachFin,
                Finset.mem_range]; exact Nat.lt_succ_iff.symm
            rw [hfs, Finset.card_attachFin, Finset.card_range]
          rw [hL, hOccCard b] at hc; omega
        · intro hlt
          by_contra hnot
          have hsub : (Finset.univ.filter fun s' : Fin (N_b b) => occ1 b s' = true) ⊆
              Finset.univ.filter fun s' : Fin (N_b b) => s'.1 < s.1 := by
            intro s' hs'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs' ⊢
            by_contra hge
            have hge' : s.1 ≤ s'.1 := Nat.le_of_not_lt hge
            by_cases he : s = s'
            · exact hnot (he ▸ hs')
            · exact hnot (hPrefix b s s' (lt_of_le_of_ne hge' he) hs').1
          have hc := Finset.card_le_card hsub
          have hR : (Finset.univ.filter fun s' : Fin (N_b b) => s'.1 < s.1).card = s.1 := by
            have hfs : Finset.univ.filter (fun s' : Fin (N_b b) => s'.1 < s.1) =
                Finset.attachFin (Finset.range s.1) (fun a ha => lt_trans (Finset.mem_range.mp ha) s.2) := by
              ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_attachFin,
                Finset.mem_range]
            rw [hfs, Finset.card_attachFin, Finset.card_range]
          rw [hOccCard b, hR] at hc; omega
      rw [Bool.eq_iff_iff]; simpa [occ0] using hiff
    have hProcChg : ∀ (b : Fin (L_dy + 1)) (s : Fin (N_b b)),
        proc1 b s = proc0 b s ∧ chg1 b s = chg0 b s := by
      intro b s
      by_cases hlt : s.1 < (bucketSet b).card
      · have ho : occ1 b s = true := by rw [hOccEq]; exact decide_eq_true hlt
        obtain ⟨y, hby, hsy, hpr, hch⟩ := hBwd b s ho
        have hby0 : dyBucket (charge y) = b := Fin.ext ((congrFun hbEq y).symm.trans hby)
        have hRank : rankIn b y = s.1 := by
          have hbij : (Finset.univ.filter fun y' : Fin P => y' < y ∧ dyBucket (charge y') = b).card =
              (Finset.univ.filter fun s' : Fin (N_b b) => s'.1 < s.1).card := by
            symm
            refine Finset.card_bij
              (fun s' hs' => (hBwd b s' (by
                rw [hOccEq]; exact decide_eq_true (lt_trans (Finset.mem_filter.mp hs').2 hlt))).choose)
              ?_ ?_ ?_
            · intro s' hs'
              have hs'lt : s' < s := (Finset.mem_filter.mp hs').2
              have ho' : occ1 b s' = true := by
                rw [hOccEq]; exact decide_eq_true (lt_trans hs'lt hlt)
              have hsp := (hBwd b s' ho').choose_spec
              have hplt := (hPrefix b s' s hs'lt ho).2
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_,
                Fin.ext ((congrFun hbEq _).symm.trans hsp.1)⟩
              show ((hBwd b s' ho').choose).1 < y.1
              rw [← hsp.2.2.1, ← hpr]; exact hplt
            · intro s₁ hs₁ s₂ hs₂ heq
              have ho₁ : occ1 b s₁ = true := by
                rw [hOccEq]; exact decide_eq_true (lt_trans (Finset.mem_filter.mp hs₁).2 hlt)
              have ho₂ : occ1 b s₂ = true := by
                rw [hOccEq]; exact decide_eq_true (lt_trans (Finset.mem_filter.mp hs₂).2 hlt)
              have h1 := (hBwd b s₁ ho₁).choose_spec
              have h2 := (hBwd b s₂ ho₂).choose_spec
              rw [heq] at h1
              exact Fin.ext (h1.2.1.symm.trans h2.2.1)
            · intro y' hy'
              obtain ⟨hylt, hyb⟩ := (Finset.mem_filter.mp hy').2
              obtain ⟨b', s', ho', hb', hs', hpr', _⟩ := hFwd y'
              have hbb : b' = b := Fin.ext (hb'.trans (by rw [hbEq]; exact congrArg Fin.val hyb))
              subst hbb
              have hs'lt : s'.1 < s.1 := by
                by_contra hge
                have hge' : s.1 ≤ s'.1 := Nat.le_of_not_lt hge
                rcases eq_or_lt_of_le hge' with heq | hgt
                · have hse : s = s' := Fin.ext heq
                  subst hse; have : y'.1 = y.1 := hpr'.symm.trans hpr
                  exact absurd (Fin.ext this) (ne_of_lt hylt)
                · have hplt := (hPrefix b' s s' hgt ho').2
                  have hpr1 : proc1 b' s = y.1 := hpr
                  have hpr2 : proc1 b' s' = y'.1 := hpr'
                  rw [hpr1, hpr2] at hplt
                  have : y'.1 < y.1 := hylt
                  omega
              refine ⟨s', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs'lt⟩, ?_⟩
              have hsp := (hBwd b' s' ho').choose_spec
              exact Fin.ext (hsp.2.2.1.symm.trans hpr')
          have hR : (Finset.univ.filter fun s' : Fin (N_b b) => s'.1 < s.1).card = s.1 := by
            have hfs : Finset.univ.filter (fun s' : Fin (N_b b) => s'.1 < s.1) =
                Finset.attachFin (Finset.range s.1) (fun a ha => lt_trans (Finset.mem_range.mp ha) s.2) := by
              ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_attachFin,
                Finset.mem_range]
            rw [hfs, Finset.card_attachFin, Finset.card_range]
          exact hbij.trans hR
        obtain ⟨k, hk, hrk⟩ := hMemEmb b y hby0
        have hks : k = ⟨s.1, hlt⟩ := Fin.ext (hrk.trans hRank)
        have hyeq : y = emb b ⟨s.1, hlt⟩ := by rw [← hk, hks]
        refine ⟨?_, ?_⟩
        · dsimp only [proc0]; rw [dif_pos hlt, ← hyeq]; exact hpr
        · dsimp only [chg0]; rw [dif_pos hlt, ← hyeq]; exact hch
      · have ho : occ1 b s = false := by rw [hOccEq]; exact decide_eq_false hlt
        obtain ⟨hp, hc⟩ := hZero b s ho
        exact ⟨by dsimp only [proc0]; rw [dif_neg hlt]; exact hp,
               by dsimp only [chg0]; rw [dif_neg hlt]; exact hc⟩
    have hProcEq : proc1 = proc0 := funext fun b => funext fun s => (hProcChg b s).1
    have hChgEq : chg1 = chg0 := funext fun b => funext fun s => (hProcChg b s).2
    have hsEq : s1 = s0 := by
      funext y
      obtain ⟨b, s, ho, hb', hs', hpr, _⟩ := hFwd y
      have hbb : b = dyBucket (charge y) := Fin.ext (hb'.trans (congrFun hbEq y))
      subst hbb
      rw [hOccEq] at ho
      have hlt : s.1 < (bucketSet (dyBucket (charge y))).card := of_decide_eq_true ho
      rw [hProcEq] at hpr; dsimp only [proc0] at hpr; rw [dif_pos hlt] at hpr
      have hyeq : emb (dyBucket (charge y)) ⟨s.1, hlt⟩ = y := Fin.ext hpr
      rw [← hs', ← hEmbRank (dyBucket (charge y)) ⟨s.1, hlt⟩, hyeq]
    simp only [Prod.mk.injEq]
    exact ⟨hbEq, hsEq, hOccEq, hProcEq, hChgEq⟩

/-! ## Section 3: Part 1c — Trivalent Indicator Network for `dyadicSlotFun` -/

private lemma bitsToNat_le_two_pow_iff {B_c : ℕ} (c : Fin B_c → Bool) (b : ℕ) (hb : b < B_c) :
    bitsToNat c ≤ 2 ^ b ↔
      (∀ j : Fin B_c, b < j.1 → c j = false) ∧
      (c ⟨b, hb⟩ = false ∨ ∀ j : Fin B_c, j.1 < b → c j = false) := by
  let low : ℕ := ∑ j : Fin B_c, if j.1 < b then (if c j then 2 ^ j.1 else 0) else 0
  let mid : ℕ := if c ⟨b, hb⟩ then 2 ^ b else 0
  let high : ℕ := ∑ j : Fin B_c, if b < j.1 then (if c j then 2 ^ j.1 else 0) else 0
  have hsplit : bitsToNat c = low + mid + high := by
    unfold bitsToNat
    have hmid : mid = ∑ j : Fin B_c, if j.1 = b then (if c j then 2 ^ j.1 else 0) else 0 := by
      rw [Finset.sum_eq_single ⟨b, hb⟩]
      · simp [mid]
      · intro j _ hne; have hval : j.1 ≠ b := fun h => hne (Fin.ext h); simp [hval]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hmid]; dsimp only [low, high]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy j.1 b with hlt | heq | hgt
    · have h1 : ¬ (j.1 = b) := by omega
      have h2 : ¬ (b < j.1) := by omega
      simp [hlt, h1, h2]
    · have h1 : ¬ (j.1 < b) := by omega
      have h2 : ¬ (b < j.1) := by omega
      simp [heq]
    · have h1 : ¬ (j.1 < b) := by omega
      have h2 : ¬ (j.1 = b) := by omega
      simp [hgt, h1, h2]
  have hlow_eq : low = bitsToNat (fun i : Fin b => c ⟨i.1, lt_trans i.2 hb⟩) := by
    dsimp only [low]; unfold bitsToNat
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun i _ => ⟨i.1, lt_trans i.2 hb⟩) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩
    · intro i₁ _ i₂ _ h; exact Fin.ext (Fin.mk.inj h)
    · intro j hj
      have hlt : j.1 < b := (Finset.mem_filter.mp hj).2
      exact ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro i _; rfl
  have hlow_lt : low < 2 ^ b := hlow_eq ▸ bitsToNat_lt _
  have hlow_zero : low = 0 ↔ ∀ j : Fin B_c, j.1 < b → c j = false := by
    rw [hlow_eq, bitsToNat_eq_zero_iff]
    exact ⟨fun h j hj => h ⟨j.1, hj⟩, fun h i => h ⟨i.1, lt_trans i.2 hb⟩ i.2⟩
  have hhigh_zero : high = 0 ↔ ∀ j : Fin B_c, b < j.1 → c j = false := by
    dsimp only [high]
    rw [Finset.sum_eq_zero_iff]
    constructor
    · intro h j hj
      have h1 := h j (Finset.mem_univ j)
      rw [if_pos hj] at h1
      cases hc : c j
      · rfl
      · rw [hc] at h1; simp at h1
    · intro h j _
      split_ifs with hj hc
      · rw [h j hj] at hc; exact absurd hc (by decide)
      · rfl
      · rfl
  have hhigh_ge : (∃ j : Fin B_c, b < j.1 ∧ c j = true) → 2 ^ (b + 1) ≤ high := by
    rintro ⟨j, hj, hcj⟩
    have h1 := Finset.single_le_sum
      (f := fun k : Fin B_c => if b < k.1 then (if c k then 2 ^ k.1 else 0) else 0)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    rw [if_pos hj, if_pos hcj] at h1
    exact le_trans (Nat.pow_le_pow_right (by omega) (by omega)) h1
  constructor
  · intro hle
    have hhi : ∀ j : Fin B_c, b < j.1 → c j = false := by
      intro j hj
      cases hcj : c j
      · rfl
      · exfalso
        have hge := hhigh_ge ⟨j, hj, hcj⟩
        rw [pow_succ] at hge
        have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
        omega
    refine ⟨hhi, ?_⟩
    cases hcb : c ⟨b, hb⟩
    · exact Or.inl rfl
    · right
      have hhi0 : high = 0 := hhigh_zero.mpr hhi
      have hmidv : mid = 2 ^ b := by simp [mid, hcb]
      exact hlow_zero.mp (by omega)
  · rintro ⟨hhi, hcb | hlo⟩
    · have hhi0 : high = 0 := hhigh_zero.mpr hhi
      have hmid0 : mid = 0 := by simp [mid, hcb]
      omega
    · have hhi0 : high = 0 := hhigh_zero.mpr hhi
      have hlo0 : low = 0 := hlow_zero.mpr hlo
      have hmidle : mid ≤ 2 ^ b := by dsimp only [mid]; split_ifs <;> omega
      omega

private lemma dyBucketCheckNet_exists {K : Type} [Field K] (C_arith : ℕ)
    (hFG : ∀ C_cand L_c : ℕ,
      let firstGoodFun : (Fin (C_cand + L_c) → Bool) → K := fun x =>
        let good (j : Fin C_cand) : Bool := x ⟨j.1, by omega⟩
        let idx : ℕ := bitsToNat (fun b : Fin L_c => x ⟨C_cand + b.1, by omega⟩)
        if hlt : idx < C_cand then
          if good ⟨idx, hlt⟩ = true ∧ ∀ j : Fin C_cand, j.1 < idx → good j = false then 1 else 0
        else 0
      netVol K firstGoodFun ≤ C_arith * (C_cand + 1) * (L_c + 1))
    (B_c L_dy B_b : ℕ) (hBc : 2 ^ L_dy < 2 ^ B_c) :
    let dyBucket (c : ℕ) : Fin (L_dy + 1) := ⟨min L_dy (if c ≤ 1 then 0 else Nat.clog 2 c), by omega⟩
    ∃ N : TensorNet K (B_c + B_b),
      N.isTrivalent ∧
      (∀ x : Fin (B_c + B_b) → Bool,
        let c : ℕ := bitsToNat fun i : Fin B_c => x ⟨i.1, by omega⟩
        let b : ℕ := bitsToNat fun i : Fin B_b => x ⟨B_c + i.1, by omega⟩
        N.eval x = if c ≤ 2 ^ L_dy ∧ b = (dyBucket c).1 then 1 else 0) ∧
      N.size ≤ 3 * C_arith * (L_dy + 2) * (B_b + 1) + 40 * (B_c + L_dy + B_b + 1) := by
  intro dyBucket
  have hLlt : L_dy < B_c := by
    by_contra hge
    have : 2 ^ B_c ≤ 2 ^ L_dy := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  let fgFun : (Fin ((L_dy + 1) + B_b) → Bool) → K := fun y =>
    let good (j : Fin (L_dy + 1)) : Bool := y ⟨j.1, by omega⟩
    let idx : ℕ := bitsToNat (fun b : Fin B_b => y ⟨(L_dy + 1) + b.1, by omega⟩)
    if hlt : idx < L_dy + 1 then
      if good ⟨idx, hlt⟩ = true ∧ ∀ j : Fin (L_dy + 1), j.1 < idx → good j = false then 1 else 0
    else 0
  obtain ⟨N_fg, hFgT, hFgE, hFgSz⟩ := netVol_exists_optimal fgFun
  let IntVar := Fin B_c ⊕ Fin B_c ⊕ Fin (L_dy + 1) ⊕ Fin (L_dy + 1)
  let Mod := Fin B_c ⊕ Fin B_c ⊕ Fin (L_dy + 1) ⊕ Fin (L_dy + 1) ⊕ Unit
  let vLo (i : Fin B_c) : IntVar := Sum.inl i
  let vHi (i : Fin B_c) : IntVar := Sum.inr (Sum.inl i)
  let vLowOk (b : Fin (L_dy + 1)) : IntVar := Sum.inr (Sum.inr (Sum.inl b))
  let vLePow (b : Fin (L_dy + 1)) : IntVar := Sum.inr (Sum.inr (Sum.inr b))
  let arity : Mod → ℕ
    | Sum.inl _ => 3
    | Sum.inr (Sum.inl _) => 3
    | Sum.inr (Sum.inr (Sum.inl _)) => 3
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => 3
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) => (L_dy + 1) + B_b
  let net : ∀ m : Mod, TensorNet K (arity m) := fun m =>
    match m with
    | Sum.inl i =>
        if i.1 = 0 then singleVertNet 3 (fun a => if a 0 = false then 1 else 0)
        else singleVertNet 3 (fun a => if a 2 = (a 0 || a 1) then 1 else 0)
    | Sum.inr (Sum.inl i) =>
        if i.1 + 1 < B_c then singleVertNet 3 (fun a => if a 2 = (a 0 || a 1) then 1 else 0)
        else singleVertNet 3 (fun a => if a 0 = false then 1 else 0)
    | Sum.inr (Sum.inr (Sum.inl _)) =>
        singleVertNet 3 (fun a => if a 2 = (!a 0 || !a 1) then 1 else 0)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) =>
        singleVertNet 3 (fun a => if a 2 = (!a 0 && a 1) then 1 else 0)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) => N_fg
  let wire : ∀ m : Mod, Fin (arity m) → IntVar ⊕ Fin (B_c + B_b) := fun m =>
    match m with
    | Sum.inl i => fun q =>
        if h0 : i.1 = 0 then Sum.inl (vLo i)
        else if q.1 = 0 then Sum.inl (vLo ⟨i.1 - 1, by omega⟩)
        else if q.1 = 1 then Sum.inr ⟨i.1 - 1, by omega⟩
        else Sum.inl (vLo i)
    | Sum.inr (Sum.inl i) => fun q =>
        if hi : i.1 + 1 < B_c then
          if q.1 = 0 then Sum.inl (vHi ⟨i.1 + 1, hi⟩)
          else if q.1 = 1 then Sum.inr ⟨i.1 + 1, by omega⟩
          else Sum.inl (vHi i)
        else Sum.inl (vHi i)
    | Sum.inr (Sum.inr (Sum.inl b)) => fun q =>
        if q.1 = 0 then Sum.inr ⟨b.1, by omega⟩
        else if q.1 = 1 then Sum.inl (vLo ⟨b.1, by omega⟩)
        else Sum.inl (vLowOk b)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl b))) => fun q =>
        if q.1 = 0 then Sum.inl (vHi ⟨b.1, by omega⟩)
        else if q.1 = 1 then Sum.inl (vLowOk b)
        else Sum.inl (vLePow b)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) => fun q =>
        if hq : q.1 < L_dy + 1 then Sum.inl (vLePow ⟨q.1, hq⟩)
        else Sum.inr ⟨B_c + (q.1 - (L_dy + 1)), by
          have : q.1 < (L_dy + 1) + B_b := q.2; omega⟩
  have hTriv : ∀ m : Mod, (net m).isTrivalent := fun m => by
    rcases m with i | i | b | b | ⟨⟩
    · dsimp only [net, arity]; split_ifs <;> exact singleVertNet_triv (by omega) _
    · dsimp only [net, arity]; split_ifs <;> exact singleVertNet_triv (by omega) _
    · dsimp only [net, arity]; exact singleVertNet_triv (by omega) _
    · dsimp only [net, arity]; exact singleVertNet_triv (by omega) _
    · exact hFgT
  obtain ⟨N, hNT, hNE, hNSz⟩ := compileTrivModNet IntVar Mod arity net hTriv wire
  refine ⟨N, hNT, ?_, ?_⟩
  · intro x cVal bVal
    rw [hNE x]
    let cBits (i : Fin B_c) : Bool := x ⟨i.1, by omega⟩
    let bBits (i : Fin B_b) : Bool := x ⟨B_c + i.1, by omega⟩
    let loGood (i : Fin B_c) : Bool := decide (∃ j : Fin B_c, j.1 < i.1 ∧ cBits j = true)
    let hiGood (i : Fin B_c) : Bool := decide (∃ j : Fin B_c, i.1 < j.1 ∧ cBits j = true)
    let lowOkGood (b : Fin (L_dy + 1)) : Bool := !cBits ⟨b.1, by omega⟩ || !loGood ⟨b.1, by omega⟩
    let lePowGood (b : Fin (L_dy + 1)) : Bool := !hiGood ⟨b.1, by omega⟩ && lowOkGood b
    have hLePowSpec : ∀ b : Fin (L_dy + 1), lePowGood b = decide (cVal ≤ 2 ^ b.1) := by
      intro b
      rw [Bool.eq_iff_iff]
      dsimp only [lePowGood, lowOkGood, hiGood, loGood]
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        decide_eq_true_eq, not_exists, not_and]
      have hiff := bitsToNat_le_two_pow_iff cBits b.1 (by omega)
      change (∀ j : Fin B_c, b.1 < j.1 → cBits j ≠ true) ∧
        (cBits ⟨b.1, by omega⟩ = false ∨ ∀ j : Fin B_c, j.1 < b.1 → cBits j ≠ true) ↔
        bitsToNat cBits ≤ 2 ^ b.1
      rw [hiff]
      simp only [Bool.not_eq_true]
    let good : IntVar → Bool
      | Sum.inl i => loGood i
      | Sum.inr (Sum.inl i) => hiGood i
      | Sum.inr (Sum.inr (Sum.inl b)) => lowOkGood b
      | Sum.inr (Sum.inr (Sum.inr b)) => lePowGood b
    have hite1 : ∀ (P : Prop) [Decidable P], ((if P then (1 : K) else 0) = 1) ↔ P := fun P _ => by
      by_cases hP : P <;> simp [hP]
    have hprod : ∀ assign : IntVar → Bool,
        (∏ m : Mod, (net m).eval (fun p => Sum.elim assign x (wire m p))) =
        if assign = good then if cVal ≤ 2 ^ L_dy ∧ bVal = (dyBucket cVal).1 then 1 else 0 else 0 := by
      intro assign
      have h01 : ∀ m : Mod,
          (net m).eval (fun p => Sum.elim assign x (wire m p)) = 0 ∨
          (net m).eval (fun p => Sum.elim assign x (wire m p)) = 1 := fun m => by
        rcases m with i | i | b | b | ⟨⟩
        · dsimp only [net, arity]; by_cases h0 : i.1 = 0 <;>
            simp only [h0, ↓reduceIte, singleVertNet_eval] <;> (split_ifs <;> simp)
        · dsimp only [net, arity]; by_cases hi : i.1 + 1 < B_c <;>
            simp only [hi, ↓reduceIte, singleVertNet_eval] <;> (split_ifs <;> simp)
        · dsimp only [net, arity]; rw [singleVertNet_eval]; split_ifs <;> simp
        · dsimp only [net, arity]; rw [singleVertNet_eval]; split_ifs <;> simp
        · change N_fg.eval _ = 0 ∨ _; rw [hFgE]; dsimp only [fgFun]; split_ifs <;> simp
      rw [prod_eq_ite_of_zero_or_one _ h01]
      have hAllIff : (∀ m : Mod, (net m).eval (fun p => Sum.elim assign x (wire m p)) = 1) ↔
          (assign = good ∧ cVal ≤ 2 ^ L_dy ∧ bVal = (dyBucket cVal).1) := by
        constructor
        · intro hall
          have hLo : ∀ i : Fin B_c, assign (vLo i) = loGood i := by
            intro ⟨iv, hiv⟩
            induction iv with
            | zero =>
              have h1 := hall (Sum.inl ⟨0, hiv⟩); dsimp only [net, wire] at h1
              simp only [↓reduceIte, ↓reduceDIte] at h1
              rw [singleVertNet_eval, hite1] at h1
              dsimp only [Sum.elim] at h1
              rw [h1]; symm; dsimp only [loGood]; exact decide_eq_false (by intro ⟨j, hj, _⟩; exact Nat.not_lt_zero j.1 hj)
            | succ m ih =>
              have h1 := hall (Sum.inl ⟨m + 1, hiv⟩); dsimp only [net, wire] at h1
              have hne : m + 1 ≠ 0 := by omega
              simp only [hne, ↓reduceIte, ↓reduceDIte] at h1
              rw [singleVertNet_eval, hite1] at h1
              simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.one_ne_zero, OfNat.ofNat_ne_zero,
                OfNat.ofNat_ne_one, ↓reduceIte, Sum.elim_inl, Sum.elim_inr, Nat.add_sub_cancel] at h1
              rw [h1, ih (by omega)]
              rw [Bool.eq_iff_iff]; dsimp only [loGood, cBits]
              simp only [Bool.or_eq_true, decide_eq_true_eq]
              constructor
              · rintro (⟨j, hj, hcj⟩ | hcm)
                · exact ⟨j, by omega, hcj⟩
                · exact ⟨⟨m, by omega⟩, by show m < m + 1; omega, hcm⟩
              · rintro ⟨j, hj, hcj⟩
                by_cases hjm : j.1 < m
                · exact Or.inl ⟨j, hjm, hcj⟩
                · have hjmEq : j = ⟨m, by omega⟩ := Fin.ext (show j.1 = m by omega)
                  rw [hjmEq] at hcj; exact Or.inr hcj
          have hHi : ∀ i : Fin B_c, assign (vHi i) = hiGood i := by
            intro ⟨iv, hiv⟩
            have hInd : ∀ d : ℕ, ∀ (k : ℕ) (hk : k < B_c), B_c - 1 - k = d →
                assign (vHi ⟨k, hk⟩) = hiGood ⟨k, hk⟩ := by
              intro d
              induction d with
              | zero =>
                intro k hk hkd
                have hnot : ¬ (k + 1 < B_c) := by omega
                have h1 := hall (Sum.inr (Sum.inl ⟨k, hk⟩)); dsimp only [net, wire] at h1
                simp only [hnot, ↓reduceIte, ↓reduceDIte] at h1
                rw [singleVertNet_eval, hite1] at h1
                dsimp only [Sum.elim] at h1
                rw [h1]; symm; dsimp only [hiGood]; exact decide_eq_false (by intro ⟨j, hj, _⟩; exact absurd hj (by omega))
              | succ d ih =>
                intro k hk hkd
                have hlt : k + 1 < B_c := by omega
                have h1 := hall (Sum.inr (Sum.inl ⟨k, hk⟩)); dsimp only [net, wire] at h1
                simp only [hlt, ↓reduceIte, ↓reduceDIte] at h1
                rw [singleVertNet_eval, hite1] at h1
                simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.one_ne_zero, OfNat.ofNat_ne_zero,
                  OfNat.ofNat_ne_one, ↓reduceIte, Sum.elim_inl, Sum.elim_inr] at h1
                rw [h1, ih (k + 1) hlt (by omega)]
                rw [Bool.eq_iff_iff]; dsimp only [hiGood, cBits]
                simp only [Bool.or_eq_true, decide_eq_true_eq]
                constructor
                · rintro (⟨j, hj, hcj⟩ | hc1)
                  · exact ⟨j, by omega, hcj⟩
                  · exact ⟨⟨k + 1, hlt⟩, by show k < k + 1; omega, hc1⟩
                · rintro ⟨j, hj, hcj⟩
                  by_cases hj1 : k + 1 < j.1
                  · exact Or.inl ⟨j, hj1, hcj⟩
                  · have hj1Eq : j = ⟨k + 1, hlt⟩ := Fin.ext (show j.1 = k + 1 by omega)
                    rw [hj1Eq] at hcj; exact Or.inr hcj
            exact hInd (B_c - 1 - iv) iv hiv rfl
          have hLowOk : ∀ b : Fin (L_dy + 1), assign (vLowOk b) = lowOkGood b := by
            intro b; have h1 := hall (Sum.inr (Sum.inr (Sum.inl b))); dsimp only [net, wire] at h1
            rw [singleVertNet_eval, hite1] at h1
            simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.one_ne_zero, OfNat.ofNat_ne_zero,
              OfNat.ofNat_ne_one, ↓reduceIte, Sum.elim_inl, Sum.elim_inr, hLo] at h1
            exact h1
          have hLeP : ∀ b : Fin (L_dy + 1), assign (vLePow b) = lePowGood b := by
            intro b; have h1 := hall (Sum.inr (Sum.inr (Sum.inr (Sum.inl b)))); dsimp only [net, wire] at h1
            rw [singleVertNet_eval, hite1] at h1
            simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.one_ne_zero, OfNat.ofNat_ne_zero,
              OfNat.ofNat_ne_one, ↓reduceIte, Sum.elim_inl, hHi, hLowOk] at h1
            exact h1
          have hAss : assign = good := by
            funext u; rcases u with i | i | b | b
            · exact hLo i
            · exact hHi i
            · exact hLowOk b
            · exact hLeP b
          have hFg := hall (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))
          change N_fg.eval _ = 1 at hFg
          rw [hFgE] at hFg; dsimp only [fgFun] at hFg
          have hIdx : bitsToNat (fun i : Fin B_b =>
              Sum.elim assign x (wire (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))
                ⟨(L_dy + 1) + i.1, by dsimp only [arity]; omega⟩)) =
              bVal := by
            dsimp only [bVal]; congr 1; funext i; dsimp only [wire]
            have hnot : ¬ ((L_dy + 1) + i.1 < L_dy + 1) := by omega
            simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left, Sum.elim_inr]
          have hGd : ∀ j : Fin (L_dy + 1),
              Sum.elim assign x (wire (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))
                ⟨j.1, by dsimp only [arity]; omega⟩) =
              decide (cVal ≤ 2 ^ j.1) := by
            intro j; dsimp only [wire]; simp only [j.2, ↓reduceDIte, Sum.elim_inl, hLeP, hLePowSpec]
          rw [hIdx] at hFg
          by_cases hlt : bVal < L_dy + 1
          · rw [dif_pos hlt, hite1] at hFg
            have hGdB : Sum.elim assign x (wire (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))
                ⟨bVal, by dsimp only [arity]; omega⟩) = decide (cVal ≤ 2 ^ bVal) := hGd ⟨bVal, hlt⟩
            rw [hGdB] at hFg
            simp only [hGd, decide_eq_true_eq, decide_eq_false_iff_not] at hFg
            exact ⟨hAss, (dyBucket_iff_least L_dy cVal ⟨bVal, hlt⟩).mpr hFg⟩
          · rw [dif_neg hlt] at hFg; exact absurd hFg zero_ne_one
        · rintro ⟨rfl, hcL, hbeq⟩ m
          rcases m with i | i | b | b | ⟨⟩
          · dsimp only [net, wire]
            by_cases h0 : i.1 = 0
            · simp only [h0, ↓reduceIte, ↓reduceDIte]; rw [singleVertNet_eval, hite1]
              dsimp only [good, vLo, loGood]; exact decide_eq_false (by intro ⟨j, hj, _⟩; omega)
            · simp only [h0, ↓reduceIte, ↓reduceDIte]; rw [singleVertNet_eval, hite1]
              simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.one_ne_zero, OfNat.ofNat_ne_zero,
                OfNat.ofNat_ne_one, ↓reduceIte, Sum.elim_inl, Sum.elim_inr, good, vLo]
              rw [Bool.eq_iff_iff]; dsimp only [loGood, cBits]
              simp only [Bool.or_eq_true, decide_eq_true_eq]
              constructor
              · rintro ⟨j, hj, hcj⟩
                by_cases hjm : j.1 < i.1 - 1
                · exact Or.inl ⟨j, hjm, hcj⟩
                · have hjmEq : j = ⟨i.1 - 1, by omega⟩ := Fin.ext (show j.1 = i.1 - 1 by omega)
                  rw [hjmEq] at hcj; exact Or.inr hcj
              · rintro (⟨j, hj, hcj⟩ | hcm)
                · exact ⟨j, by omega, hcj⟩
                · exact ⟨⟨i.1 - 1, by omega⟩, by show i.1 - 1 < i.1; omega, hcm⟩
          · dsimp only [net, wire]
            by_cases hi : i.1 + 1 < B_c
            · simp only [hi, ↓reduceIte, ↓reduceDIte]; rw [singleVertNet_eval, hite1]
              simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.one_ne_zero, OfNat.ofNat_ne_zero,
                OfNat.ofNat_ne_one, ↓reduceIte, Sum.elim_inl, Sum.elim_inr, good, vHi]
              rw [Bool.eq_iff_iff]; dsimp only [hiGood, cBits]
              simp only [Bool.or_eq_true, decide_eq_true_eq]
              constructor
              · rintro ⟨j, hj, hcj⟩
                by_cases hj1 : i.1 + 1 < j.1
                · exact Or.inl ⟨j, hj1, hcj⟩
                · have hj1Eq : j = ⟨i.1 + 1, hi⟩ := Fin.ext (show j.1 = i.1 + 1 by omega)
                  rw [hj1Eq] at hcj; exact Or.inr hcj
              · rintro (⟨j, hj, hcj⟩ | hc1)
                · exact ⟨j, by omega, hcj⟩
                · exact ⟨⟨i.1 + 1, hi⟩, by show i.1 < i.1 + 1; omega, hc1⟩
            · simp only [hi, ↓reduceIte, ↓reduceDIte]; rw [singleVertNet_eval, hite1]
              dsimp only [good, vHi, hiGood]; exact decide_eq_false (by intro ⟨j, hj, _⟩; omega)
          · dsimp only [net, wire]; rw [singleVertNet_eval, hite1]; rfl
          · dsimp only [net, wire]; rw [singleVertNet_eval, hite1]; rfl
          · change N_fg.eval _ = 1; rw [hFgE]; dsimp only [fgFun]
            have hIdx : bitsToNat (fun i : Fin B_b =>
                Sum.elim good x (wire (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))
                  ⟨(L_dy + 1) + i.1, by dsimp only [arity]; omega⟩)) =
                bVal := by
              dsimp only [bVal]; congr 1; funext i; dsimp only [wire]
              have hnot : ¬ ((L_dy + 1) + i.1 < L_dy + 1) := by omega
              simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left, Sum.elim_inr]
            have hGd : ∀ j : Fin (L_dy + 1),
                Sum.elim good x (wire (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))
                  ⟨j.1, by dsimp only [arity]; omega⟩) =
                decide (cVal ≤ 2 ^ j.1) := by
              intro j; dsimp only [wire]; simp only [j.2, ↓reduceDIte, Sum.elim_inl, good, vLePow, hLePowSpec]
            have hlt : bVal < L_dy + 1 := by rw [hbeq]; exact (dyBucket cVal).2
            rw [hIdx, dif_pos hlt, hite1]
            have hGdB : Sum.elim good x (wire (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))
                ⟨bVal, by dsimp only [arity]; omega⟩) = decide (cVal ≤ 2 ^ bVal) := hGd ⟨bVal, hlt⟩
            rw [hGdB]
            simp only [hGd, decide_eq_true_eq, decide_eq_false_iff_not]
            exact (dyBucket_iff_least L_dy cVal ⟨bVal, hlt⟩).mp ⟨hcL, hbeq⟩
      by_cases hg : assign = good
      · rw [if_pos hg]
        by_cases hc : cVal ≤ 2 ^ L_dy ∧ bVal = (dyBucket cVal).1
        · rw [if_pos (hAllIff.mpr ⟨hg, hc⟩), if_pos hc]
        · rw [if_neg (fun h => hc (hAllIff.mp h).2), if_neg hc]
      · rw [if_neg hg, if_neg (fun h => hg (hAllIff.mp h).1)]
    simp_rw [hprod]
    exact sum_ite_eq_val good _
  · refine le_trans hNSz ?_
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have s1 : (∑ i : Fin B_c, 3 * (net (Sum.inl i)).size) = 12 * B_c := by
      have : ∀ i : Fin B_c, 3 * (net (Sum.inl i)).size = 12 := fun i => by
        dsimp only [net, arity]; by_cases h0 : i.1 = 0 <;> simp only [h0, ↓reduceIte] <;> rfl
      simp_rw [this]; simp [Nat.mul_comm]
    have s2 : (∑ i : Fin B_c, 3 * (net (Sum.inr (Sum.inl i))).size) = 12 * B_c := by
      have : ∀ i : Fin B_c, 3 * (net (Sum.inr (Sum.inl i))).size = 12 := fun i => by
        dsimp only [net, arity]; by_cases hi : i.1 + 1 < B_c <;> simp only [hi, ↓reduceIte] <;> rfl
      simp_rw [this]; simp [Nat.mul_comm]
    have s3 : (∑ b : Fin (L_dy + 1), 3 * (net (Sum.inr (Sum.inr (Sum.inl b)))).size) = 12 * (L_dy + 1) := by
      have : ∀ b : Fin (L_dy + 1), 3 * (net (Sum.inr (Sum.inr (Sum.inl b)))).size = 12 := fun _ => rfl
      simp_rw [this]; simp [Nat.mul_comm]
    have s4 : (∑ b : Fin (L_dy + 1), 3 * (net (Sum.inr (Sum.inr (Sum.inr (Sum.inl b))))).size) =
        12 * (L_dy + 1) := by
      have : ∀ b : Fin (L_dy + 1), 3 * (net (Sum.inr (Sum.inr (Sum.inr (Sum.inl b))))).size = 12 := fun _ => rfl
      simp_rw [this]; simp [Nat.mul_comm]
    have s5 : (∑ u : Unit, 3 * (net (Sum.inr (Sum.inr (Sum.inr (Sum.inr u))))).size) ≤
        3 * C_arith * (L_dy + 2) * (B_b + 1) := by
      rw [Fintype.sum_unique]
      change 3 * N_fg.size ≤ _
      rw [hFgSz]
      have h1 := hFG (L_dy + 1) B_b
      calc 3 * netVol K fgFun ≤ 3 * (C_arith * ((L_dy + 1) + 1) * (B_b + 1)) := Nat.mul_le_mul_left 3 h1
        _ = 3 * C_arith * (L_dy + 2) * (B_b + 1) := by ring
    have hcard : Fintype.card IntVar = 2 * B_c + 2 * (L_dy + 1) := by
      dsimp only [IntVar]; simp only [Fintype.card_sum, Fintype.card_fin]; omega
    rw [s1, s2, s3, s4, hcard]; omega

/-- Canonical prefix-offset bijection `(Σ b, Fin (N_b b)) ≃ Fin totSlots`. -/
private def slotOffFn (P L_dy C_tot : ℕ) (b : Fin (L_dy + 1)) : ℕ :=
  ∑ b' : Fin (L_dy + 1), if b'.1 < b.1 then (if b'.1 = 0 then P else min P ((2 * C_tot) / 2 ^ b'.1)) else 0

private lemma slotOffFn_lt (P L_dy C_tot : ℕ) (b : Fin (L_dy + 1))
    (s : Fin (if b.1 = 0 then P else min P ((2 * C_tot) / 2 ^ b.1))) :
    slotOffFn P L_dy C_tot b + s.1 <
      ∑ b' : Fin (L_dy + 1), (if b'.1 = 0 then P else min P ((2 * C_tot) / 2 ^ b'.1)) := by
  let Nb (b' : Fin (L_dy + 1)) : ℕ := if b'.1 = 0 then P else min P ((2 * C_tot) / 2 ^ b'.1)
  have hsplit : (∑ b' : Fin (L_dy + 1), Nb b') =
      (∑ b' : Fin (L_dy + 1), if b'.1 < b.1 then Nb b' else 0) +
      (∑ b' : Fin (L_dy + 1), if ¬ (b'.1 < b.1) then Nb b' else 0) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun b' _ => ?_; split_ifs <;> omega
  have hge : Nb b ≤ ∑ b' : Fin (L_dy + 1), if ¬ (b'.1 < b.1) then Nb b' else 0 := by
    have h1 := Finset.single_le_sum
      (f := fun b' : Fin (L_dy + 1) => if ¬ (b'.1 < b.1) then Nb b' else 0)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
    simpa using h1
  unfold slotOffFn
  change (∑ b' : Fin (L_dy + 1), if b'.1 < b.1 then Nb b' else 0) + s.1 < ∑ b' : Fin (L_dy + 1), Nb b'
  have hs : s.1 < Nb b := s.2
  omega

private lemma slotOffFn_mono (P L_dy C_tot : ℕ) (b₁ b₂ : Fin (L_dy + 1)) (hlt : b₁.1 < b₂.1) :
    slotOffFn P L_dy C_tot b₁ + (if b₁.1 = 0 then P else min P ((2 * C_tot) / 2 ^ b₁.1)) ≤
      slotOffFn P L_dy C_tot b₂ := by
  let Nb (b' : Fin (L_dy + 1)) : ℕ := if b'.1 = 0 then P else min P ((2 * C_tot) / 2 ^ b'.1)
  unfold slotOffFn
  change (∑ b' : Fin (L_dy + 1), if b'.1 < b₁.1 then Nb b' else 0) + Nb b₁ ≤
    ∑ b' : Fin (L_dy + 1), if b'.1 < b₂.1 then Nb b' else 0
  have h1 : (∑ b' : Fin (L_dy + 1), if b'.1 < b₁.1 then Nb b' else 0) + Nb b₁ =
      ∑ b' : Fin (L_dy + 1), if b'.1 ≤ b₁.1 then Nb b' else 0 := by
    have hsingle : Nb b₁ = ∑ b' : Fin (L_dy + 1), if b'.1 = b₁.1 then Nb b' else 0 := by
      rw [Finset.sum_eq_single b₁]
      · simp
      · intro b' _ hne; have : b'.1 ≠ b₁.1 := fun h => hne (Fin.ext h); simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsingle, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b' _ => ?_
    by_cases h1' : b'.1 < b₁.1
    · have h2' : b'.1 ≠ b₁.1 := by omega
      have h3' : b'.1 ≤ b₁.1 := by omega
      simp [h1', h2', h3']
    · by_cases h2' : b'.1 = b₁.1
      · simp [h2']
      · have h3' : ¬ (b'.1 ≤ b₁.1) := by omega
        simp [h1', h2', h3']
  rw [h1]
  refine Finset.sum_le_sum fun b' _ => ?_
  split_ifs with hle hlt2
  · exact le_rfl
  · omega
  · exact Nat.zero_le _
  · exact le_rfl

private def slotIdxEquiv (P L_dy C_tot : ℕ) :
    (Σ b : Fin (L_dy + 1), Fin (if b.1 = 0 then P else min P ((2 * C_tot) / 2 ^ b.1))) ≃
      Fin (∑ b : Fin (L_dy + 1), (if b.1 = 0 then P else min P ((2 * C_tot) / 2 ^ b.1))) :=
  Equiv.ofBijective
    (fun q => ⟨slotOffFn P L_dy C_tot q.1 + q.2.1, slotOffFn_lt P L_dy C_tot q.1 q.2⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      intro ⟨b₁, s₁⟩ ⟨b₂, s₂⟩ heq
      have hv : slotOffFn P L_dy C_tot b₁ + s₁.1 = slotOffFn P L_dy C_tot b₂ + s₂.1 :=
        congrArg Fin.val heq
      have hbe : b₁ = b₂ := by
        rcases lt_trichotomy b₁.1 b₂.1 with hlt | heq' | hgt
        · have hm := slotOffFn_mono P L_dy C_tot b₁ b₂ hlt
          have hs₁ := s₁.2; omega
        · exact Fin.ext heq'
        · have hm := slotOffFn_mono P L_dy C_tot b₂ b₁ hgt
          have hs₂ := s₂.2; omega
      subst hbe
      exact Sigma.ext rfl (heq_of_eq (Fin.ext (Nat.add_left_cancel hv))),
      by simp⟩)

private inductive DyVar (SlotIdx : Type) : Type
  | vFalse
  | vTrue
  | vLeNext (q : SlotIdx)
  deriving DecidableEq

private def dyVarEquiv (SlotIdx : Type) : DyVar SlotIdx ≃ Unit ⊕ Unit ⊕ SlotIdx where
  toFun
    | .vFalse => Sum.inl ()
    | .vTrue => Sum.inr (Sum.inl ())
    | .vLeNext q => Sum.inr (Sum.inr q)
  invFun
    | Sum.inl () => .vFalse
    | Sum.inr (Sum.inl ()) => .vTrue
    | Sum.inr (Sum.inr q) => .vLeNext q
  left_inv := fun x => by cases x <;> rfl
  right_inv := fun x => by rcases x with ⟨⟩ | ⟨⟩ | q <;> rfl

private instance instFintypeDyVar (SlotIdx : Type) [Fintype SlotIdx] : Fintype (DyVar SlotIdx) :=
  Fintype.ofEquiv _ (dyVarEquiv SlotIdx).symm

private inductive DyMod (P : ℕ) (SlotIdx : Type) : Type
  | mFalse
  | mTrue
  | mBucket (y : Fin P)
  | mZeroP (q : SlotIdx)
  | mZeroC (q : SlotIdx)
  | mLeNext (q : SlotIdx)
  | mMonoChk (q : SlotIdx)
  | mMatch
  deriving DecidableEq

private def dyModEquiv (P : ℕ) (SlotIdx : Type) :
    DyMod P SlotIdx ≃ (Unit ⊕ Unit ⊕ Unit) ⊕ Fin P ⊕ (SlotIdx ⊕ SlotIdx ⊕ SlotIdx ⊕ SlotIdx) where
  toFun
    | .mFalse => Sum.inl (Sum.inl ())
    | .mTrue => Sum.inl (Sum.inr (Sum.inl ()))
    | .mMatch => Sum.inl (Sum.inr (Sum.inr ()))
    | .mBucket y => Sum.inr (Sum.inl y)
    | .mZeroP q => Sum.inr (Sum.inr (Sum.inl q))
    | .mZeroC q => Sum.inr (Sum.inr (Sum.inr (Sum.inl q)))
    | .mLeNext q => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl q))))
    | .mMonoChk q => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr q))))
  invFun
    | Sum.inl (Sum.inl ()) => .mFalse
    | Sum.inl (Sum.inr (Sum.inl ())) => .mTrue
    | Sum.inl (Sum.inr (Sum.inr ())) => .mMatch
    | Sum.inr (Sum.inl y) => .mBucket y
    | Sum.inr (Sum.inr (Sum.inl q)) => .mZeroP q
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl q))) => .mZeroC q
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl q)))) => .mLeNext q
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr q)))) => .mMonoChk q
  left_inv := fun x => by cases x <;> rfl
  right_inv := fun x => by rcases x with (⟨⟩ | ⟨⟩ | ⟨⟩) | y | (q | q | q | q) <;> rfl

private instance instFintypeDyMod (P : ℕ) (SlotIdx : Type) [Fintype SlotIdx] :
    Fintype (DyMod P SlotIdx) :=
  Fintype.ofEquiv _ (dyModEquiv P SlotIdx).symm

private lemma sum_dyMod {P : ℕ} {SlotIdx : Type} [Fintype SlotIdx] (f : DyMod P SlotIdx → ℕ) :
    (∑ m : DyMod P SlotIdx, f m) =
      f .mFalse + f .mTrue + f .mMatch + (∑ y : Fin P, f (.mBucket y)) +
      (∑ q : SlotIdx, f (.mZeroP q)) + (∑ q : SlotIdx, f (.mZeroC q)) +
      (∑ q : SlotIdx, f (.mLeNext q)) + (∑ q : SlotIdx, f (.mMonoChk q)) := by
  rw [Fintype.sum_equiv (dyModEquiv P SlotIdx) f (fun y => f ((dyModEquiv P SlotIdx).symm y))
    (fun m => by cases m <;> rfl)]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Fintype.sum_unique, dyModEquiv]
  change (f .mFalse + (f .mTrue + f .mMatch)) +
    ((∑ y : Fin P, f (.mBucket y)) +
     ((∑ q : SlotIdx, f (.mZeroP q)) + ((∑ q : SlotIdx, f (.mZeroC q)) +
      ((∑ q : SlotIdx, f (.mLeNext q)) + (∑ q : SlotIdx, f (.mMonoChk q)))))) = _
  omega

/-- Extracted wiring for `mMatch` inside `dyadicSlotFun_bound`. -/
private def dyMatchWire (P L_dy C_tot B_c B_b B_p : ℕ)
    (p : Fin ((P + ∑ b : Fin (L_dy + 1), (if b.1 = 0 then P else min P ((2 * C_tot) / 2 ^ b.1))) *
      (1 + (B_b + B_p) + (B_p + B_c)))) :
    DyVar (Σ b : Fin (L_dy + 1), Fin (if b.1 = 0 then P else min P ((2 * C_tot) / 2 ^ b.1))) ⊕
      Fin (P * (B_c + B_b + B_p) +
        (∑ b : Fin (L_dy + 1), (if b.1 = 0 then P else min P ((2 * C_tot) / 2 ^ b.1))) *
          (1 + B_p + B_c)) :=
  let totSlots := ∑ b : Fin (L_dy + 1), (if b.1 = 0 then P else min P ((2 * C_tot) / 2 ^ b.1))
  let recW := 1 + (B_b + B_p) + (B_p + B_c)
  let procRecW := B_c + B_b + B_p
  let slotRecW := 1 + B_p + B_c
  if hA : p.1 < P * recW then
    let y : Fin P := ⟨p.1 / recW, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hA (Nat.mul_comm P recW))⟩
    let r : ℕ := p.1 % recW
    if hr0 : r = 0 then Sum.inl .vTrue
    else if hr1 : r < 1 + B_b then
      Sum.inr ⟨y.1 * procRecW + B_c + (r - 1), by
        have h1 : (y.1 + 1) * procRecW ≤ P * procRecW := Nat.mul_le_mul_right procRecW (by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [procRecW] at h1 ⊢; omega⟩
    else if hr2 : r < 1 + B_b + B_p then
      Sum.inr ⟨y.1 * procRecW + B_c + B_b + (r - (1 + B_b)), by
        have h1 : (y.1 + 1) * procRecW ≤ P * procRecW := Nat.mul_le_mul_right procRecW (by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [procRecW] at h1 ⊢; omega⟩
    else if hr3 : r < 1 + B_b + B_p + B_p then
      if Nat.testBit y.1 (r - (1 + B_b + B_p)) then Sum.inl .vTrue else Sum.inl .vFalse
    else
      Sum.inr ⟨y.1 * procRecW + (r - (1 + B_b + B_p + B_p)), by
        have hrlt : r < recW := Nat.mod_lt p.1 (by dsimp only [recW]; omega)
        have h1 : (y.1 + 1) * procRecW ≤ P * procRecW := Nat.mul_le_mul_right procRecW (by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [procRecW, recW] at h1 hrlt ⊢; omega⟩
  else
    let off : ℕ := p.1 - P * recW
    have hoff_lt : off < totSlots * recW := by
      have hp : p.1 < P * recW + totSlots * recW :=
        lt_of_lt_of_eq p.2 (Nat.add_mul P totSlots recW)
      dsimp only [off]; omega
    let j : Fin totSlots := ⟨off / recW, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hoff_lt)⟩
    let r : ℕ := off % recW
    let q := (slotIdxEquiv P L_dy C_tot).symm j
    if hr0 : r = 0 then
      Sum.inr ⟨P * procRecW + j.1 * slotRecW, by
        have h1 : (j.1 + 1) * slotRecW ≤ totSlots * slotRecW := Nat.mul_le_mul_right slotRecW (by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [totSlots, procRecW, slotRecW] at h1 ⊢; omega⟩
    else if hr1 : r < 1 + B_b then
      if Nat.testBit q.1.1 (r - 1) then Sum.inl .vTrue else Sum.inl .vFalse
    else if hr2 : r < 1 + B_b + B_p then
      if Nat.testBit q.2.1 (r - (1 + B_b)) then Sum.inl .vTrue else Sum.inl .vFalse
    else if hr3 : r < 1 + B_b + B_p + B_p then
      Sum.inr ⟨P * procRecW + j.1 * slotRecW + 1 + (r - (1 + B_b + B_p)), by
        have h1 : (j.1 + 1) * slotRecW ≤ totSlots * slotRecW := Nat.mul_le_mul_right slotRecW (by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [totSlots, procRecW, slotRecW] at h1 ⊢; omega⟩
    else
      Sum.inr ⟨P * procRecW + j.1 * slotRecW + 1 + B_p + (r - (1 + B_b + B_p + B_p)), by
        have hrlt : r < recW := Nat.mod_lt off (by dsimp only [recW]; omega)
        have h1 : (j.1 + 1) * slotRecW ≤ totSlots * slotRecW := Nat.mul_le_mul_right slotRecW (by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [totSlots, procRecW, slotRecW, recW] at h1 hrlt ⊢; omega⟩

private lemma dyMatchWire_eval (P L_dy C_tot B_c B_b B_p : ℕ)
    (hBb : L_dy < 2 ^ B_b) (hBp : P ≤ 2 ^ B_p)
    (x : Fin (P * (B_c + B_b + B_p) +
        (∑ b : Fin (L_dy + 1), (if b.1 = 0 then P else min P ((2 * C_tot) / 2 ^ b.1))) *
          (1 + B_p + B_c)) → Bool)
    (assign : DyVar (Σ b : Fin (L_dy + 1), Fin (if b.1 = 0 then P else min P ((2 * C_tot) / 2 ^ b.1))) → Bool)
    (hF : assign .vFalse = false) (hT : assign .vTrue = true) :
    let totSlots := ∑ b : Fin (L_dy + 1), (if b.1 = 0 then P else min P ((2 * C_tot) / 2 ^ b.1))
    let recW := 1 + (B_b + B_p) + (B_p + B_c)
    let procRecW := B_c + B_b + B_p
    let slotRecW := 1 + B_p + B_c
    let eSlot := slotIdxEquiv P L_dy C_tot
    (∀ y : Fin P, Sum.elim assign x (dyMatchWire P L_dy C_tot B_c B_b B_p ⟨y.1 * recW, by
        have h1 := Nat.mul_le_mul_right recW (show y.1 + 1 ≤ P + totSlots by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [totSlots, recW] at h1 ⊢; omega⟩) = true) ∧
    (∀ y : Fin P, bitsToNat (fun i : Fin (B_b + B_p) =>
        Sum.elim assign x (dyMatchWire P L_dy C_tot B_c B_b B_p ⟨y.1 * recW + 1 + i.1, by
          have h1 := Nat.mul_le_mul_right recW (show y.1 + 1 ≤ P + totSlots by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [totSlots, recW] at h1 ⊢; omega⟩)) =
      (bitsToNat fun i : Fin B_b => x ⟨y.1 * procRecW + B_c + i.1, by
          have h1 := Nat.mul_le_mul_right procRecW (show y.1 + 1 ≤ P by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [procRecW] at h1 ⊢; omega⟩) +
      2 ^ B_b * (bitsToNat fun i : Fin B_p => x ⟨y.1 * procRecW + B_c + B_b + i.1, by
          have h1 := Nat.mul_le_mul_right procRecW (show y.1 + 1 ≤ P by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [procRecW] at h1 ⊢; omega⟩)) ∧
    (∀ y : Fin P, bitsToNat (fun i : Fin (B_p + B_c) =>
        Sum.elim assign x (dyMatchWire P L_dy C_tot B_c B_b B_p ⟨y.1 * recW + 1 + (B_b + B_p) + i.1, by
          have h1 := Nat.mul_le_mul_right recW (show y.1 + 1 ≤ P + totSlots by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [totSlots, recW] at h1 ⊢; omega⟩)) =
      y.1 + 2 ^ B_p * (bitsToNat fun i : Fin B_c => x ⟨y.1 * procRecW + i.1, by
          have h1 := Nat.mul_le_mul_right procRecW (show y.1 + 1 ≤ P by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [procRecW] at h1 ⊢; omega⟩)) ∧
    (∀ j : Fin totSlots, Sum.elim assign x (dyMatchWire P L_dy C_tot B_c B_b B_p ⟨(P + j.1) * recW, by
        have h1 := Nat.mul_le_mul_right recW (show P + j.1 + 1 ≤ P + totSlots by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [totSlots, recW] at h1 ⊢; omega⟩) =
      x ⟨P * procRecW + j.1 * slotRecW, by
        have h1 := Nat.mul_le_mul_right slotRecW (show j.1 + 1 ≤ totSlots by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [totSlots, procRecW, slotRecW] at h1 ⊢; omega⟩) ∧
    (∀ j : Fin totSlots, bitsToNat (fun i : Fin (B_b + B_p) =>
        Sum.elim assign x (dyMatchWire P L_dy C_tot B_c B_b B_p ⟨(P + j.1) * recW + 1 + i.1, by
          have h1 := Nat.mul_le_mul_right recW (show P + j.1 + 1 ≤ P + totSlots by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [totSlots, recW] at h1 ⊢; omega⟩)) =
      (eSlot.symm j).1.1 + 2 ^ B_b * (eSlot.symm j).2.1) ∧
    (∀ j : Fin totSlots, bitsToNat (fun i : Fin (B_p + B_c) =>
        Sum.elim assign x (dyMatchWire P L_dy C_tot B_c B_b B_p ⟨(P + j.1) * recW + 1 + (B_b + B_p) + i.1, by
          have h1 := Nat.mul_le_mul_right recW (show P + j.1 + 1 ≤ P + totSlots by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [totSlots, recW] at h1 ⊢; omega⟩)) =
      (bitsToNat fun i : Fin B_p => x ⟨P * procRecW + j.1 * slotRecW + 1 + i.1, by
          have h1 := Nat.mul_le_mul_right slotRecW (show j.1 + 1 ≤ totSlots by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [totSlots, procRecW, slotRecW] at h1 ⊢; omega⟩) +
      2 ^ B_p * (bitsToNat fun i : Fin B_c => x ⟨P * procRecW + j.1 * slotRecW + 1 + B_p + i.1, by
          have h1 := Nat.mul_le_mul_right slotRecW (show j.1 + 1 ≤ totSlots by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [totSlots, procRecW, slotRecW] at h1 ⊢; omega⟩)) := by
  intro totSlots recW procRecW slotRecW eSlot
  have hRecPos : 0 < recW := by dsimp only [recW]; omega
  have hA_lt : ∀ (y : Fin P) (r : ℕ), r < recW → y.1 * recW + r < P * recW := by
    intro y r hr
    have h1 : (y.1 + 1) * recW ≤ P * recW := Nat.mul_le_mul_right recW (by omega)
    rw [Nat.add_mul, one_mul] at h1; omega
  have hA_div : ∀ (y : Fin P) (r : ℕ), r < recW → (y.1 * recW + r) / recW = y.1 := by
    intro y r hr
    rw [Nat.mul_comm y.1 recW, Nat.mul_add_div hRecPos, Nat.div_eq_of_lt hr, add_zero]
  have hA_mod : ∀ (y : Fin P) (r : ℕ), r < recW → (y.1 * recW + r) % recW = r := by
    intro y r hr
    rw [Nat.mul_comm y.1 recW, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  have hB_ge : ∀ (j : Fin totSlots) (r : ℕ), ¬ ((P + j.1) * recW + r < P * recW) := by
    intro j r; rw [Nat.add_mul]; omega
  have hB_div : ∀ (j : Fin totSlots) (r : ℕ), r < recW →
      ((P + j.1) * recW + r - P * recW) / recW = j.1 := by
    intro j r hr
    have hsub : (P + j.1) * recW + r - P * recW = j.1 * recW + r := by rw [Nat.add_mul]; omega
    rw [hsub, Nat.mul_comm j.1 recW, Nat.mul_add_div hRecPos, Nat.div_eq_of_lt hr, add_zero]
  have hB_mod : ∀ (j : Fin totSlots) (r : ℕ), r < recW →
      ((P + j.1) * recW + r - P * recW) % recW = r := by
    intro j r hr
    have hsub : (P + j.1) * recW + r - P * recW = j.1 * recW + r := by rw [Nat.add_mul]; omega
    rw [hsub, Nat.mul_comm j.1 recW, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y; unfold dyMatchWire
    have hlt := hA_lt y 0 hRecPos; rw [add_zero] at hlt
    have hm := hA_mod y 0 hRecPos; rw [add_zero] at hm
    dsimp only [recW] at hlt hm ⊢
    simp only [hlt, ↓reduceDIte, hm, Sum.elim_inl, hT]
  · intro y; rw [bitsToNat_concat]; congr 1
    · congr 1; funext i; unfold dyMatchWire
      have hlt : y.1 * recW + 1 + i.1 < P * recW := by
        have := hA_lt y (1 + i.1) (by dsimp only [recW]; omega); omega
      have hd : (y.1 * recW + 1 + i.1) / recW = y.1 := by
        have := hA_div y (1 + i.1) (by dsimp only [recW]; omega); rwa [← Nat.add_assoc] at this
      have hm : (y.1 * recW + 1 + i.1) % recW = 1 + i.1 := by
        have := hA_mod y (1 + i.1) (by dsimp only [recW]; omega); rwa [← Nat.add_assoc] at this
      have hne0 : 1 + i.1 ≠ 0 := by omega
      have hlt1 : 1 + i.1 < 1 + B_b := by omega
      have hsub : 1 + i.1 - 1 = i.1 := by omega
      dsimp only [recW, procRecW] at hlt hd hm ⊢
      simp only [hlt, ↓reduceDIte, hm, hne0, hlt1, hsub, Sum.elim_inr]
      congr 1; exact Fin.ext (by dsimp only; rw [hd])
    · congr 2; funext i; unfold dyMatchWire
      have hlt : y.1 * recW + 1 + (B_b + i.1) < P * recW := by
        have := hA_lt y (1 + B_b + i.1) (by dsimp only [recW]; omega); omega
      have hd : (y.1 * recW + 1 + (B_b + i.1)) / recW = y.1 := by
        have := hA_div y (1 + B_b + i.1) (by dsimp only [recW]; omega)
        have heq : y.1 * recW + 1 + (B_b + i.1) = y.1 * recW + (1 + B_b + i.1) := by omega
        rw [heq]; exact this
      have hm : (y.1 * recW + 1 + (B_b + i.1)) % recW = 1 + B_b + i.1 := by
        have := hA_mod y (1 + B_b + i.1) (by dsimp only [recW]; omega)
        have heq : y.1 * recW + 1 + (B_b + i.1) = y.1 * recW + (1 + B_b + i.1) := by omega
        rw [heq]; exact this
      have hne0 : 1 + B_b + i.1 ≠ 0 := by omega
      have hnot1 : ¬ (1 + B_b + i.1 < 1 + B_b) := by omega
      have hlt2 : 1 + B_b + i.1 < 1 + B_b + B_p := by omega
      have hsub : 1 + B_b + i.1 - (1 + B_b) = i.1 := by omega
      dsimp only [recW, procRecW] at hlt hd hm ⊢
      simp only [hlt, ↓reduceDIte, hm, hne0, hnot1, hlt2, hsub, Sum.elim_inr]
      congr 1; exact Fin.ext (by dsimp only; rw [hd])
  · intro y; rw [bitsToNat_concat]; congr 1
    · have hlo : (fun i : Fin B_p => Sum.elim assign x (dyMatchWire P L_dy C_tot B_c B_b B_p
          ⟨y.1 * recW + 1 + (B_b + B_p) + i.1, by
            have h1 := Nat.mul_le_mul_right recW (show y.1 + 1 ≤ P + totSlots by omega)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [totSlots, recW] at h1 ⊢; omega⟩)) =
          (fun i : Fin B_p => Nat.testBit y.1 i.1) := by
        funext i; unfold dyMatchWire
        have hlt : y.1 * recW + 1 + (B_b + B_p) + i.1 < P * recW := by
          have := hA_lt y (1 + B_b + B_p + i.1) (by dsimp only [recW]; omega); omega
        have hd : (y.1 * recW + 1 + (B_b + B_p) + i.1) / recW = y.1 := by
          have := hA_div y (1 + B_b + B_p + i.1) (by dsimp only [recW]; omega)
          have heq : y.1 * recW + 1 + (B_b + B_p) + i.1 = y.1 * recW + (1 + B_b + B_p + i.1) := by omega
          rw [heq]; exact this
        have hm : (y.1 * recW + 1 + (B_b + B_p) + i.1) % recW = 1 + B_b + B_p + i.1 := by
          have := hA_mod y (1 + B_b + B_p + i.1) (by dsimp only [recW]; omega)
          have heq : y.1 * recW + 1 + (B_b + B_p) + i.1 = y.1 * recW + (1 + B_b + B_p + i.1) := by omega
          rw [heq]; exact this
        have hne0 : 1 + B_b + B_p + i.1 ≠ 0 := by omega
        have hnot1 : ¬ (1 + B_b + B_p + i.1 < 1 + B_b) := by omega
        have hnot2 : ¬ (1 + B_b + B_p + i.1 < 1 + B_b + B_p) := by omega
        have hlt3 : 1 + B_b + B_p + i.1 < 1 + B_b + B_p + B_p := by omega
        have hsub : 1 + B_b + B_p + i.1 - (1 + B_b + B_p) = i.1 := by omega
        dsimp only [recW] at hlt hd hm ⊢
        simp only [hlt, ↓reduceDIte, hm, hne0, hnot1, hnot2, hlt3, hsub]
        rw [hd]; cases Nat.testBit y.1 i.1 <;> simp [hF, hT]
      rw [hlo, bitsToNat_natToBits (lt_of_lt_of_le y.2 hBp)]
    · congr 2; funext i; unfold dyMatchWire
      have hlt : y.1 * recW + 1 + (B_b + B_p) + (B_p + i.1) < P * recW := by
        have := hA_lt y (1 + B_b + B_p + B_p + i.1) (by dsimp only [recW]; omega); omega
      have hd : (y.1 * recW + 1 + (B_b + B_p) + (B_p + i.1)) / recW = y.1 := by
        have := hA_div y (1 + B_b + B_p + B_p + i.1) (by dsimp only [recW]; omega)
        have heq : y.1 * recW + 1 + (B_b + B_p) + (B_p + i.1) = y.1 * recW + (1 + B_b + B_p + B_p + i.1) := by omega
        rw [heq]; exact this
      have hm : (y.1 * recW + 1 + (B_b + B_p) + (B_p + i.1)) % recW = 1 + B_b + B_p + B_p + i.1 := by
        have := hA_mod y (1 + B_b + B_p + B_p + i.1) (by dsimp only [recW]; omega)
        have heq : y.1 * recW + 1 + (B_b + B_p) + (B_p + i.1) = y.1 * recW + (1 + B_b + B_p + B_p + i.1) := by omega
        rw [heq]; exact this
      have hne0 : 1 + B_b + B_p + B_p + i.1 ≠ 0 := by omega
      have hnot1 : ¬ (1 + B_b + B_p + B_p + i.1 < 1 + B_b) := by omega
      have hnot2 : ¬ (1 + B_b + B_p + B_p + i.1 < 1 + B_b + B_p) := by omega
      have hnot3 : ¬ (1 + B_b + B_p + B_p + i.1 < 1 + B_b + B_p + B_p) := by omega
      have hsub : 1 + B_b + B_p + B_p + i.1 - (1 + B_b + B_p + B_p) = i.1 := by omega
      dsimp only [recW, procRecW] at hlt hd hm ⊢
      simp only [hlt, ↓reduceDIte, hm, hne0, hnot1, hnot2, hnot3, hsub, Sum.elim_inr]
      congr 1; exact Fin.ext (by dsimp only; rw [hd])
  · intro j; unfold dyMatchWire
    have hge := hB_ge j 0; rw [add_zero] at hge
    have hd := hB_div j 0 hRecPos; rw [add_zero] at hd
    have hm := hB_mod j 0 hRecPos; rw [add_zero] at hm
    dsimp only [recW, procRecW, slotRecW] at hge hd hm ⊢
    simp only [hge, ↓reduceDIte, hm, Sum.elim_inr]
    congr 1; exact Fin.ext (by dsimp only; rw [hd])
  · intro j; rw [bitsToNat_concat]; congr 1
    · have hlo : (fun i : Fin B_b => Sum.elim assign x (dyMatchWire P L_dy C_tot B_c B_b B_p
          ⟨(P + j.1) * recW + 1 + i.1, by
            have h1 := Nat.mul_le_mul_right recW (show P + j.1 + 1 ≤ P + totSlots by omega)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [totSlots, recW] at h1 ⊢; omega⟩)) =
          (fun i : Fin B_b => Nat.testBit (eSlot.symm j).1.1 i.1) := by
        funext i; unfold dyMatchWire
        have hge : ¬ ((P + j.1) * recW + 1 + i.1 < P * recW) := by have := hB_ge j (1 + i.1); omega
        have hd : ((P + j.1) * recW + 1 + i.1 - P * recW) / recW = j.1 := by
          have := hB_div j (1 + i.1) (by dsimp only [recW]; omega); rwa [← Nat.add_assoc] at this
        have hm : ((P + j.1) * recW + 1 + i.1 - P * recW) % recW = 1 + i.1 := by
          have := hB_mod j (1 + i.1) (by dsimp only [recW]; omega); rwa [← Nat.add_assoc] at this
        have hne0 : 1 + i.1 ≠ 0 := by omega
        have hlt1 : 1 + i.1 < 1 + B_b := by omega
        have hsub : 1 + i.1 - 1 = i.1 := by omega
        dsimp only [recW] at hge hd hm ⊢
        have hj : (⟨((P + j.1) * (1 + (B_b + B_p) + (B_p + B_c)) + 1 + i.1 -
            P * (1 + (B_b + B_p) + (B_p + B_c))) / (1 + (B_b + B_p) + (B_p + B_c)),
            by omega⟩ : Fin totSlots) = j := Fin.ext hd
        simp only [hge, ↓reduceDIte, hm, hne0, hlt1, hsub]
        rw [hj]; cases Nat.testBit (eSlot.symm j).1.1 i.1 <;> simp [hF, hT]
      rw [hlo, bitsToNat_natToBits (by have := (eSlot.symm j).1.2; omega)]
    · congr 1
      have hhi : (fun i : Fin B_p => Sum.elim assign x (dyMatchWire P L_dy C_tot B_c B_b B_p
          ⟨(P + j.1) * recW + 1 + (B_b + i.1), by
            have h1 := Nat.mul_le_mul_right recW (show P + j.1 + 1 ≤ P + totSlots by omega)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [totSlots, recW] at h1 ⊢; omega⟩)) =
          (fun i : Fin B_p => Nat.testBit (eSlot.symm j).2.1 i.1) := by
        funext i; unfold dyMatchWire
        have hge : ¬ ((P + j.1) * recW + 1 + (B_b + i.1) < P * recW) := by
          have := hB_ge j (1 + B_b + i.1); omega
        have hd : ((P + j.1) * recW + 1 + (B_b + i.1) - P * recW) / recW = j.1 := by
          have := hB_div j (1 + B_b + i.1) (by dsimp only [recW]; omega)
          have heq : (P + j.1) * recW + 1 + (B_b + i.1) = (P + j.1) * recW + (1 + B_b + i.1) := by omega
          rw [heq]; exact this
        have hm : ((P + j.1) * recW + 1 + (B_b + i.1) - P * recW) % recW = 1 + B_b + i.1 := by
          have := hB_mod j (1 + B_b + i.1) (by dsimp only [recW]; omega)
          have heq : (P + j.1) * recW + 1 + (B_b + i.1) = (P + j.1) * recW + (1 + B_b + i.1) := by omega
          rw [heq]; exact this
        have hne0 : 1 + B_b + i.1 ≠ 0 := by omega
        have hnot1 : ¬ (1 + B_b + i.1 < 1 + B_b) := by omega
        have hlt2 : 1 + B_b + i.1 < 1 + B_b + B_p := by omega
        have hsub : 1 + B_b + i.1 - (1 + B_b) = i.1 := by omega
        dsimp only [recW] at hge hd hm ⊢
        have hj : (⟨((P + j.1) * (1 + (B_b + B_p) + (B_p + B_c)) + 1 + (B_b + i.1) -
            P * (1 + (B_b + B_p) + (B_p + B_c))) / (1 + (B_b + B_p) + (B_p + B_c)),
            by omega⟩ : Fin totSlots) = j := Fin.ext hd
        simp only [hge, ↓reduceDIte, hm, hne0, hnot1, hlt2, hsub]
        rw [hj]; cases Nat.testBit (eSlot.symm j).2.1 i.1 <;> simp [hF, hT]
      have hslt : (eSlot.symm j).2.1 < 2 ^ B_p := by
        have h1 := (eSlot.symm j).2.2
        have h2 : (if (eSlot.symm j).1.1 = 0 then P else min P ((2 * C_tot) / 2 ^ (eSlot.symm j).1.1)) ≤ P := by
          split_ifs <;> [exact le_rfl; exact min_le_left _ _]
        omega
      rw [hhi, bitsToNat_natToBits hslt]
  · intro j; rw [bitsToNat_concat]; congr 1
    · congr 1; funext i; unfold dyMatchWire
      have hge : ¬ ((P + j.1) * recW + 1 + (B_b + B_p) + i.1 < P * recW) := by
        have := hB_ge j (1 + B_b + B_p + i.1); omega
      have hd : ((P + j.1) * recW + 1 + (B_b + B_p) + i.1 - P * recW) / recW = j.1 := by
        have := hB_div j (1 + B_b + B_p + i.1) (by dsimp only [recW]; omega)
        have heq : (P + j.1) * recW + 1 + (B_b + B_p) + i.1 = (P + j.1) * recW + (1 + B_b + B_p + i.1) := by omega
        rw [heq]; exact this
      have hm : ((P + j.1) * recW + 1 + (B_b + B_p) + i.1 - P * recW) % recW = 1 + B_b + B_p + i.1 := by
        have := hB_mod j (1 + B_b + B_p + i.1) (by dsimp only [recW]; omega)
        have heq : (P + j.1) * recW + 1 + (B_b + B_p) + i.1 = (P + j.1) * recW + (1 + B_b + B_p + i.1) := by omega
        rw [heq]; exact this
      have hne0 : 1 + B_b + B_p + i.1 ≠ 0 := by omega
      have hnot1 : ¬ (1 + B_b + B_p + i.1 < 1 + B_b) := by omega
      have hnot2 : ¬ (1 + B_b + B_p + i.1 < 1 + B_b + B_p) := by omega
      have hlt3 : 1 + B_b + B_p + i.1 < 1 + B_b + B_p + B_p := by omega
      have hsub : 1 + B_b + B_p + i.1 - (1 + B_b + B_p) = i.1 := by omega
      dsimp only [recW, procRecW, slotRecW] at hge hd hm ⊢
      simp only [hge, ↓reduceDIte, hm, hne0, hnot1, hnot2, hlt3, hsub, Sum.elim_inr]
      congr 1; exact Fin.ext (by dsimp only; rw [hd])
    · congr 2; funext i; unfold dyMatchWire
      have hge : ¬ ((P + j.1) * recW + 1 + (B_b + B_p) + (B_p + i.1) < P * recW) := by
        have := hB_ge j (1 + B_b + B_p + B_p + i.1); omega
      have hd : ((P + j.1) * recW + 1 + (B_b + B_p) + (B_p + i.1) - P * recW) / recW = j.1 := by
        have := hB_div j (1 + B_b + B_p + B_p + i.1) (by dsimp only [recW]; omega)
        have heq : (P + j.1) * recW + 1 + (B_b + B_p) + (B_p + i.1) = (P + j.1) * recW + (1 + B_b + B_p + B_p + i.1) := by omega
        rw [heq]; exact this
      have hm : ((P + j.1) * recW + 1 + (B_b + B_p) + (B_p + i.1) - P * recW) % recW = 1 + B_b + B_p + B_p + i.1 := by
        have := hB_mod j (1 + B_b + B_p + B_p + i.1) (by dsimp only [recW]; omega)
        have heq : (P + j.1) * recW + 1 + (B_b + B_p) + (B_p + i.1) = (P + j.1) * recW + (1 + B_b + B_p + B_p + i.1) := by omega
        rw [heq]; exact this
      have hne0 : 1 + B_b + B_p + B_p + i.1 ≠ 0 := by omega
      have hnot1 : ¬ (1 + B_b + B_p + B_p + i.1 < 1 + B_b) := by omega
      have hnot2 : ¬ (1 + B_b + B_p + B_p + i.1 < 1 + B_b + B_p) := by omega
      have hnot3 : ¬ (1 + B_b + B_p + B_p + i.1 < 1 + B_b + B_p + B_p) := by omega
      have hsub : 1 + B_b + B_p + B_p + i.1 - (1 + B_b + B_p + B_p) = i.1 := by omega
      dsimp only [recW, procRecW, slotRecW] at hge hd hm ⊢
      simp only [hge, ↓reduceDIte, hm, hne0, hnot1, hnot2, hnot3, hsub, Sum.elim_inr]
      congr 1; exact Fin.ext (by dsimp only; rw [hd])

private lemma div_mod_pair_eq {M a₁ b₁ a₂ b₂ : ℕ} (ha₁ : a₁ < M) (ha₂ : a₂ < M)
    (heq : a₁ + M * b₁ = a₂ + M * b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have hM : 0 < M := by omega
  have hm := congrArg (· % M) heq
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha₁, Nat.mod_eq_of_lt ha₂] at hm
  have hd := congrArg (· / M) heq
  rw [Nat.add_mul_div_left _ _ hM, Nat.add_mul_div_left _ _ hM, Nat.div_eq_of_lt ha₁, Nat.div_eq_of_lt ha₂,
      zero_add, zero_add] at hd
  exact ⟨hm, hd⟩

private lemma dySlot_size_arith (C_arith C_bs P totSlots L_dy B_c B_b B_p
    N_bkt_sz N_zp_sz N_zc_sz N_le_sz N_mt_sz N_sz : ℕ)
    (hBkt : N_bkt_sz ≤ 3 * C_arith * (L_dy + 2) * (B_b + 1) + 40 * (B_c + L_dy + B_b + 1))
    (hZP : N_zp_sz ≤ 12 * (B_p + 1)) (hZC : N_zc_sz ≤ 12 * (B_c + 1))
    (hLe : N_le_sz ≤ C_arith * (B_p + 1))
    (hMt : N_mt_sz ≤ C_bs * 2 ^ (max 1 (Nat.clog 2 (P + totSlots))) *
      (max 1 (Nat.clog 2 (P + totSlots)) + 1) ^ 2 *
      ((B_b + B_p) + (B_p + B_c) + max 1 (Nat.clog 2 (P + totSlots)) + 2))
    (hN : N_sz ≤
      6 + 6 + 3 * N_mt_sz + P * (3 * N_bkt_sz) +
      totSlots * (3 * N_zp_sz) + totSlots * (3 * N_zc_sz) +
      totSlots * (3 * N_le_sz) + 12 * totSlots +
      (2 + totSlots) + (P * (B_c + B_b + B_p) + totSlots * (1 + B_p + B_c))) :
    let k_dy := max 1 (Nat.clog 2 (P + totSlots))
    N_sz ≤ (6 * C_bs + 25 * C_arith + 400) * 2 ^ k_dy * (k_dy + 1) ^ 2 *
      (B_c + B_p + (L_dy + 1) * (B_b + 1) + k_dy + 2) := by
  intro k_dy
  let Btot := B_c + B_p + (L_dy + 1) * (B_b + 1) + k_dy + 2
  have hPtot : P + totSlots ≤ 2 ^ k_dy := by
    calc P + totSlots ≤ 2 ^ Nat.clog 2 (P + totSlots) := Nat.le_pow_clog (by omega) _
      _ ≤ 2 ^ k_dy := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  have hk1 : 1 ≤ k_dy := le_max_left 1 _
  have h2k_ge : 2 ≤ 2 ^ k_dy := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k_dy := Nat.pow_le_pow_right (by omega) hk1
  have h1_k1 : 1 ≤ (k_dy + 1) ^ 2 := by
    calc 1 = 1 * 1 := rfl
      _ ≤ (k_dy + 1) * (k_dy + 1) := Nat.mul_le_mul (by omega) (by omega)
      _ = (k_dy + 1) ^ 2 := by ring
  have hL1B : L_dy + 1 ≤ (L_dy + 1) * (B_b + 1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have hB1B : B_b + 1 ≤ (L_dy + 1) * (B_b + 1) :=
    Nat.le_mul_of_pos_left _ (by omega)
  have hL2B : (L_dy + 2) * (B_b + 1) ≤ 2 * ((L_dy + 1) * (B_b + 1)) := by
    have : L_dy + 2 ≤ 2 * (L_dy + 1) := by omega
    calc (L_dy + 2) * (B_b + 1) ≤ (2 * (L_dy + 1)) * (B_b + 1) := Nat.mul_le_mul_right _ this
      _ = 2 * ((L_dy + 1) * (B_b + 1)) := by ring
  have hBtot_ge : 3 ≤ Btot := by dsimp only [Btot]; omega
  have hMtB : 3 * N_mt_sz ≤ 6 * C_bs * 2 ^ k_dy * (k_dy + 1) ^ 2 * Btot := by
    have hW : (B_b + B_p) + (B_p + B_c) + k_dy + 2 ≤ 2 * Btot := by dsimp only [Btot]; omega
    calc 3 * N_mt_sz
        ≤ 3 * (C_bs * 2 ^ k_dy * (k_dy + 1) ^ 2 * ((B_b + B_p) + (B_p + B_c) + k_dy + 2)) :=
          Nat.mul_le_mul_left 3 hMt
      _ ≤ 3 * (C_bs * 2 ^ k_dy * (k_dy + 1) ^ 2 * (2 * Btot)) :=
          Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left _ hW)
      _ = 6 * C_bs * 2 ^ k_dy * (k_dy + 1) ^ 2 * Btot := by ring
  have hBktB : P * (3 * N_bkt_sz) ≤ (18 * C_arith + 240) * 2 ^ k_dy * Btot := by
    have h1 : 3 * N_bkt_sz ≤ (18 * C_arith + 240) * Btot := by
      have ha : 9 * C_arith * (L_dy + 2) * (B_b + 1) ≤ 18 * C_arith * Btot := by
        calc 9 * C_arith * (L_dy + 2) * (B_b + 1)
            = 9 * C_arith * ((L_dy + 2) * (B_b + 1)) := by ring
          _ ≤ 9 * C_arith * (2 * ((L_dy + 1) * (B_b + 1))) := Nat.mul_le_mul_left _ hL2B
          _ ≤ 9 * C_arith * (2 * Btot) := Nat.mul_le_mul_left _ (by dsimp only [Btot]; omega)
          _ = 18 * C_arith * Btot := by ring
      have hb : 120 * (B_c + L_dy + B_b + 1) ≤ 240 * Btot := by dsimp only [Btot]; omega
      have h3 : 3 * N_bkt_sz ≤ 9 * C_arith * (L_dy + 2) * (B_b + 1) + 120 * (B_c + L_dy + B_b + 1) := by
        have := Nat.mul_le_mul_left 3 hBkt
        linarith
      linarith
    calc P * (3 * N_bkt_sz) ≤ 2 ^ k_dy * ((18 * C_arith + 240) * Btot) :=
          Nat.mul_le_mul (by omega) h1
      _ = (18 * C_arith + 240) * 2 ^ k_dy * Btot := by ring
  have hLeB : totSlots * (3 * N_le_sz) ≤ 3 * C_arith * 2 ^ k_dy * Btot := by
    have h1 : 3 * N_le_sz ≤ 3 * C_arith * Btot := by
      calc 3 * N_le_sz ≤ 3 * (C_arith * (B_p + 1)) := Nat.mul_le_mul_left 3 hLe
        _ = 3 * C_arith * (B_p + 1) := by ring
        _ ≤ 3 * C_arith * Btot := Nat.mul_le_mul_left _ (by dsimp only [Btot]; omega)
    calc totSlots * (3 * N_le_sz) ≤ 2 ^ k_dy * (3 * C_arith * Btot) :=
          Nat.mul_le_mul (by omega) h1
      _ = 3 * C_arith * 2 ^ k_dy * Btot := by ring
  have hZPB : totSlots * (3 * N_zp_sz) ≤ 36 * 2 ^ k_dy * Btot := by
    calc totSlots * (3 * N_zp_sz) ≤ 2 ^ k_dy * (36 * Btot) :=
          Nat.mul_le_mul (by omega) (by dsimp only [Btot]; omega)
      _ = 36 * 2 ^ k_dy * Btot := by ring
  have hZCB : totSlots * (3 * N_zc_sz) ≤ 36 * 2 ^ k_dy * Btot := by
    calc totSlots * (3 * N_zc_sz) ≤ 2 ^ k_dy * (36 * Btot) :=
          Nat.mul_le_mul (by omega) (by dsimp only [Btot]; omega)
      _ = 36 * 2 ^ k_dy * Btot := by ring
  have hExtB : P * (B_c + B_b + B_p) + totSlots * (1 + B_p + B_c) ≤ 2 * 2 ^ k_dy * Btot := by
    have h1 : P * (B_c + B_b + B_p) ≤ 2 ^ k_dy * Btot :=
      Nat.mul_le_mul (by omega) (by dsimp only [Btot]; omega)
    have h2 : totSlots * (1 + B_p + B_c) ≤ 2 ^ k_dy * Btot :=
      Nat.mul_le_mul (by omega) (by dsimp only [Btot]; omega)
    linarith
  have hSmB : 6 + 6 + 12 * totSlots + (2 + totSlots) ≤ 20 * 2 ^ k_dy * Btot := by
    have h1 : 6 + 6 + 12 * totSlots + (2 + totSlots) ≤ 20 * 2 ^ k_dy := by omega
    calc _ ≤ 20 * 2 ^ k_dy := h1
      _ = 20 * 2 ^ k_dy * 1 := (Nat.mul_one _).symm
      _ ≤ 20 * 2 ^ k_dy * Btot := Nat.mul_le_mul_left _ (by omega)
  have hNonMt : (18 * C_arith + 240) * 2 ^ k_dy * Btot + 36 * 2 ^ k_dy * Btot + 36 * 2 ^ k_dy * Btot +
      3 * C_arith * 2 ^ k_dy * Btot + 2 * 2 ^ k_dy * Btot + 20 * 2 ^ k_dy * Btot ≤
      (25 * C_arith + 400) * 2 ^ k_dy * (k_dy + 1) ^ 2 * Btot := by
    have h1 : (18 * C_arith + 240) * 2 ^ k_dy * Btot + 36 * 2 ^ k_dy * Btot + 36 * 2 ^ k_dy * Btot +
        3 * C_arith * 2 ^ k_dy * Btot + 2 * 2 ^ k_dy * Btot + 20 * 2 ^ k_dy * Btot ≤
        (25 * C_arith + 400) * 2 ^ k_dy * Btot := by
      have : (25 * C_arith + 400) * 2 ^ k_dy * Btot =
          (18 * C_arith + 240) * 2 ^ k_dy * Btot + 36 * 2 ^ k_dy * Btot + 36 * 2 ^ k_dy * Btot +
          3 * C_arith * 2 ^ k_dy * Btot + 2 * 2 ^ k_dy * Btot + 20 * 2 ^ k_dy * Btot +
          (4 * C_arith + 66) * 2 ^ k_dy * Btot := by ring
      omega
    calc _ ≤ (25 * C_arith + 400) * 2 ^ k_dy * Btot := h1
      _ = (25 * C_arith + 400) * 2 ^ k_dy * 1 * Btot := by ring
      _ ≤ (25 * C_arith + 400) * 2 ^ k_dy * (k_dy + 1) ^ 2 * Btot :=
          Nat.mul_le_mul_right Btot (Nat.mul_le_mul_left _ h1_k1)
  have hSplit : (6 * C_bs + 25 * C_arith + 400) * 2 ^ k_dy * (k_dy + 1) ^ 2 * Btot =
      6 * C_bs * 2 ^ k_dy * (k_dy + 1) ^ 2 * Btot +
      (25 * C_arith + 400) * 2 ^ k_dy * (k_dy + 1) ^ 2 * Btot := by ring
  change N_sz ≤ (6 * C_bs + 25 * C_arith + 400) * 2 ^ k_dy * (k_dy + 1) ^ 2 * Btot
  rw [hSplit]; omega

/-- Part 1c: Trivalent network bound for `dyadicSlotFun`. -/
private lemma dyadicSlotFun_bound {K : Type} [Field K] (C_arith C_bs : ℕ)
    (hLe : ∀ B : ℕ,
      let leFun : (Fin (2 * B + 1) → Bool) → K := fun x =>
        if x ⟨2 * B, by omega⟩ =
            decide (bitsToNat (fun i : Fin B => x ⟨i.1, by omega⟩) ≤
                    bitsToNat (fun i : Fin B => x ⟨B + i.1, by omega⟩))
        then 1 else 0
      netVol K leFun ≤ C_arith * (B + 1))
    (hFG : ∀ C_cand L_c : ℕ,
      let firstGoodFun : (Fin (C_cand + L_c) → Bool) → K := fun x =>
        let good (j : Fin C_cand) : Bool := x ⟨j.1, by omega⟩
        let idx : ℕ := bitsToNat (fun b : Fin L_c => x ⟨C_cand + b.1, by omega⟩)
        if hlt : idx < C_cand then
          if good ⟨idx, hlt⟩ = true ∧ ∀ j : Fin C_cand, j.1 < idx → good j = false then 1 else 0
        else 0
      netVol K firstGoodFun ≤ C_arith * (C_cand + 1) * (L_c + 1))
    (hMatchB : ∀ N_A N_B lkey v : ℕ,
      let k : ℕ := max 1 (Nat.clog 2 (N_A + N_B))
      let recW : ℕ := 1 + lkey + v
      let matchPairsFun : (Fin ((N_A + N_B) * recW) → Bool) → K := fun input =>
        let actA (i : Fin N_A) : Bool :=
          input ⟨i.1 * recW, by
            have h1 : (i.1 + 1) * recW ≤ (N_A + N_B) * recW := Nat.mul_le_mul_right recW (by omega)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
        let keyA (i : Fin N_A) : ℕ :=
          bitsToNat fun b : Fin lkey =>
            input ⟨i.1 * recW + 1 + b.1, by
              have h1 : (i.1 + 1) * recW ≤ (N_A + N_B) * recW := Nat.mul_le_mul_right recW (by omega)
              rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
        let valA (i : Fin N_A) (b : Fin v) : Bool :=
          input ⟨i.1 * recW + 1 + lkey + b.1, by
            have h1 : (i.1 + 1) * recW ≤ (N_A + N_B) * recW := Nat.mul_le_mul_right recW (by omega)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
        let actB (j : Fin N_B) : Bool :=
          input ⟨(N_A + j.1) * recW, by
            have h1 : (N_A + j.1 + 1) * recW ≤ (N_A + N_B) * recW := Nat.mul_le_mul_right recW (by omega)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
        let keyB (j : Fin N_B) : ℕ :=
          bitsToNat fun b : Fin lkey =>
            input ⟨(N_A + j.1) * recW + 1 + b.1, by
              have h1 : (N_A + j.1 + 1) * recW ≤ (N_A + N_B) * recW := Nat.mul_le_mul_right recW (by omega)
              rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
        let valB (j : Fin N_B) (b : Fin v) : Bool :=
          input ⟨(N_A + j.1) * recW + 1 + lkey + b.1, by
            have h1 : (N_A + j.1 + 1) * recW ≤ (N_A + N_B) * recW := Nat.mul_le_mul_right recW (by omega)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
        if (∀ i₁ i₂ : Fin N_A, actA i₁ = true → actA i₂ = true → keyA i₁ = keyA i₂ → i₁ = i₂) ∧
           (∀ j₁ j₂ : Fin N_B, actB j₁ = true → actB j₂ = true → keyB j₁ = keyB j₂ → j₁ = j₂) ∧
           (∀ i : Fin N_A, actA i = true →
             ∃ j : Fin N_B, actB j = true ∧ keyB j = keyA i ∧ valB j = valA i) ∧
           (∀ j : Fin N_B, actB j = true →
             ∃ i : Fin N_A, actA i = true ∧ keyA i = keyB j ∧ valA i = valB j)
        then 1 else 0
      netVol K matchPairsFun ≤ C_bs * 2 ^ k * (k + 1) ^ 2 * (lkey + v + k + 2))
    (P L_dy C_tot B_c B_b B_p : ℕ)
    (hBc : 2 ^ L_dy < 2 ^ B_c) (hBb : L_dy < 2 ^ B_b) (hBp : P ≤ 2 ^ B_p) :
    let N_b (b : Fin (L_dy + 1)) : ℕ := if b.1 = 0 then P else min P ((2 * C_tot) / 2 ^ b.1)
    let dyBucket (c : ℕ) : Fin (L_dy + 1) := ⟨min L_dy (if c ≤ 1 then 0 else Nat.clog 2 c), by omega⟩
    let totSlots : ℕ := ∑ b : Fin (L_dy + 1), N_b b
    let slotOff (b : Fin (L_dy + 1)) : ℕ := ∑ b' : Fin (L_dy + 1), if b'.1 < b.1 then N_b b' else 0
    let procRecW : ℕ := B_c + B_b + B_p
    let slotRecW : ℕ := 1 + B_p + B_c
    let totIn : ℕ := P * procRecW + totSlots * slotRecW
    let k_dy : ℕ := max 1 (Nat.clog 2 (P + totSlots))
    let dyadicSlotFun : (Fin totIn → Bool) → K := fun x =>
      let charge (y : Fin P) : ℕ :=
        bitsToNat fun i : Fin B_c =>
          x ⟨y.1 * procRecW + i.1, by
            have h1 : (y.1 + 1) * procRecW ≤ P * procRecW := Nat.mul_le_mul_right procRecW (by omega)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, procRecW] at h1 ⊢; omega⟩
      let b_y (y : Fin P) : ℕ :=
        bitsToNat fun i : Fin B_b =>
          x ⟨y.1 * procRecW + B_c + i.1, by
            have h1 : (y.1 + 1) * procRecW ≤ P * procRecW := Nat.mul_le_mul_right procRecW (by omega)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, procRecW] at h1 ⊢; omega⟩
      let s_y (y : Fin P) : ℕ :=
        bitsToNat fun i : Fin B_p =>
          x ⟨y.1 * procRecW + B_c + B_b + i.1, by
            have h1 : (y.1 + 1) * procRecW ≤ P * procRecW := Nat.mul_le_mul_right procRecW (by omega)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, procRecW] at h1 ⊢; omega⟩
      let occ (b : Fin (L_dy + 1)) (s : Fin (N_b b)) : Bool :=
        x ⟨P * procRecW + (slotOff b + s.1) * slotRecW, by
          have hlt : slotOff b + s.1 < totSlots := slotOffFn_lt P L_dy C_tot b s
          have h1 : (slotOff b + s.1 + 1) * slotRecW ≤ totSlots * slotRecW :=
            Nat.mul_le_mul_right slotRecW (by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, slotRecW] at h1 ⊢; omega⟩
      let proc (b : Fin (L_dy + 1)) (s : Fin (N_b b)) : ℕ :=
        bitsToNat fun i : Fin B_p =>
          x ⟨P * procRecW + (slotOff b + s.1) * slotRecW + 1 + i.1, by
            have hlt : slotOff b + s.1 < totSlots := slotOffFn_lt P L_dy C_tot b s
            have h1 : (slotOff b + s.1 + 1) * slotRecW ≤ totSlots * slotRecW :=
              Nat.mul_le_mul_right slotRecW (by omega)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, slotRecW] at h1 ⊢; omega⟩
      let chg (b : Fin (L_dy + 1)) (s : Fin (N_b b)) : ℕ :=
        bitsToNat fun i : Fin B_c =>
          x ⟨P * procRecW + (slotOff b + s.1) * slotRecW + 1 + B_p + i.1, by
            have hlt : slotOff b + s.1 < totSlots := slotOffFn_lt P L_dy C_tot b s
            have h1 : (slotOff b + s.1 + 1) * slotRecW ≤ totSlots * slotRecW :=
              Nat.mul_le_mul_right slotRecW (by omega)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, slotRecW] at h1 ⊢; omega⟩
      if (∀ y : Fin P, charge y ≤ 2 ^ L_dy ∧ b_y y = (dyBucket (charge y)).1 ∧
            s_y y < N_b (dyBucket (charge y))) ∧
         (∀ y₁ y₂ : Fin P, b_y y₁ = b_y y₂ → s_y y₁ = s_y y₂ → y₁ = y₂) ∧
         (∀ y : Fin P,
           ∃ (b : Fin (L_dy + 1)) (s : Fin (N_b b)),
             occ b s = true ∧ b.1 = b_y y ∧ s.1 = s_y y ∧
             proc b s = y.1 ∧ chg b s = charge y) ∧
         (∀ (b : Fin (L_dy + 1)) (s : Fin (N_b b)),
           occ b s = true →
             ∃ y : Fin P, b_y y = b.1 ∧ s_y y = s.1 ∧
               proc b s = y.1 ∧ chg b s = charge y) ∧
         (∀ (b : Fin (L_dy + 1)) (s : Fin (N_b b)),
           occ b s = false → proc b s = 0 ∧ chg b s = 0) ∧
         (∀ (b : Fin (L_dy + 1)) (s : Fin (N_b b)) (hs : s.1 + 1 < N_b b),
           occ b ⟨s.1 + 1, hs⟩ = true →
             occ b s = true ∧ proc b s < proc b ⟨s.1 + 1, hs⟩)
      then 1 else 0
    netVol K dyadicSlotFun ≤
      (6 * C_bs + 25 * C_arith + 400) * 2 ^ k_dy * (k_dy + 1) ^ 2 *
        (B_c + B_p + (L_dy + 1) * (B_b + 1) + k_dy + 2) := by
  intro N_b dyBucket totSlots slotOff procRecW slotRecW totIn k_dy dyadicSlotFun
  let SlotIdx := Σ b : Fin (L_dy + 1), Fin (N_b b)
  let eSlot : SlotIdx ≃ Fin totSlots := slotIdxEquiv P L_dy C_tot
  have hCardSlot : Fintype.card SlotIdx = totSlots := by simp [SlotIdx, totSlots]
  let recW : ℕ := 1 + (B_b + B_p) + (B_p + B_c)
  obtain ⟨N_bkt, hBktT, hBktE, hBktSz⟩ := dyBucketCheckNet_exists (K := K) C_arith hFG B_c L_dy B_b hBc
  obtain ⟨N_zp, hZPT, hZPE, hZPSz⟩ := condZeroPinNet_exists (K := K) B_p
  obtain ⟨N_zc, hZCT, hZCE, hZCSz⟩ := condZeroPinNet_exists (K := K) B_c
  let leFunBp : (Fin (2 * B_p + 1) → Bool) → K := fun y =>
    if y ⟨2 * B_p, by omega⟩ =
        decide (bitsToNat (fun i : Fin B_p => y ⟨i.1, by omega⟩) ≤
                bitsToNat (fun i : Fin B_p => y ⟨B_p + i.1, by omega⟩))
    then 1 else 0
  obtain ⟨N_le, hLeT, hLeE, hLeSz⟩ := netVol_exists_optimal leFunBp
  let matchFun : (Fin ((P + totSlots) * recW) → Bool) → K := fun input =>
    let actA (i : Fin P) : Bool :=
      input ⟨i.1 * recW, by
        have h1 : (i.1 + 1) * recW ≤ (P + totSlots) * recW := Nat.mul_le_mul_right recW (by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
    let keyA (i : Fin P) : ℕ :=
      bitsToNat fun b : Fin (B_b + B_p) =>
        input ⟨i.1 * recW + 1 + b.1, by
          have h1 : (i.1 + 1) * recW ≤ (P + totSlots) * recW := Nat.mul_le_mul_right recW (by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
    let valA (i : Fin P) (b : Fin (B_p + B_c)) : Bool :=
      input ⟨i.1 * recW + 1 + (B_b + B_p) + b.1, by
        have h1 : (i.1 + 1) * recW ≤ (P + totSlots) * recW := Nat.mul_le_mul_right recW (by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
    let actB (j : Fin totSlots) : Bool :=
      input ⟨(P + j.1) * recW, by
        have h1 : (P + j.1 + 1) * recW ≤ (P + totSlots) * recW := Nat.mul_le_mul_right recW (by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
    let keyB (j : Fin totSlots) : ℕ :=
      bitsToNat fun b : Fin (B_b + B_p) =>
        input ⟨(P + j.1) * recW + 1 + b.1, by
          have h1 : (P + j.1 + 1) * recW ≤ (P + totSlots) * recW := Nat.mul_le_mul_right recW (by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
    let valB (j : Fin totSlots) (b : Fin (B_p + B_c)) : Bool :=
      input ⟨(P + j.1) * recW + 1 + (B_b + B_p) + b.1, by
        have h1 : (P + j.1 + 1) * recW ≤ (P + totSlots) * recW := Nat.mul_le_mul_right recW (by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
    if (∀ i₁ i₂ : Fin P, actA i₁ = true → actA i₂ = true → keyA i₁ = keyA i₂ → i₁ = i₂) ∧
       (∀ j₁ j₂ : Fin totSlots, actB j₁ = true → actB j₂ = true → keyB j₁ = keyB j₂ → j₁ = j₂) ∧
       (∀ i : Fin P, actA i = true →
         ∃ j : Fin totSlots, actB j = true ∧ keyB j = keyA i ∧ valB j = valA i) ∧
       (∀ j : Fin totSlots, actB j = true →
         ∃ i : Fin P, actA i = true ∧ keyA i = keyB j ∧ valA i = valB j)
    then 1 else 0
  obtain ⟨N_mt, hMtT, hMtE, hMtSz⟩ := netVol_exists_optimal matchFun
  have hMtVol := hMatchB P totSlots (B_b + B_p) (B_p + B_c)
  let arity : DyMod P SlotIdx → ℕ
    | .mFalse => 1
    | .mTrue => 1
    | .mBucket _ => B_c + B_b
    | .mZeroP _ => 1 + B_p
    | .mZeroC _ => 1 + B_c
    | .mLeNext _ => 2 * B_p + 1
    | .mMonoChk _ => 3
    | .mMatch => (P + totSlots) * recW
  let net : ∀ m : DyMod P SlotIdx, TensorNet K (arity m)
    | .mFalse => singleVertNet 1 (fun a => if a 0 = false then 1 else 0)
    | .mTrue => singleVertNet 1 (fun a => if a 0 = true then 1 else 0)
    | .mBucket _ => N_bkt
    | .mZeroP _ => N_zp
    | .mZeroC _ => N_zc
    | .mLeNext _ => N_le
    | .mMonoChk _ => singleVertNet 3 (fun a => if a 0 = true → a 1 = true ∧ a 2 = false then 1 else 0)
    | .mMatch => N_mt
  let wire : ∀ m : DyMod P SlotIdx, Fin (arity m) → DyVar SlotIdx ⊕ Fin totIn
    | .mFalse => fun _ => Sum.inl .vFalse
    | .mTrue => fun _ => Sum.inl .vTrue
    | .mBucket y => fun p =>
        Sum.inr ⟨y.1 * procRecW + p.1, by
          have hp : p.1 < B_c + B_b := p.2
          have h1 : (y.1 + 1) * procRecW ≤ P * procRecW := Nat.mul_le_mul_right procRecW (by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, procRecW] at h1 ⊢; omega⟩
    | .mZeroP q => fun p =>
        let j := eSlot q
        Sum.inr ⟨P * procRecW + j.1 * slotRecW + p.1, by
          have hp : p.1 < 1 + B_p := p.2
          have h1 : (j.1 + 1) * slotRecW ≤ totSlots * slotRecW := Nat.mul_le_mul_right slotRecW (by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, slotRecW] at h1 ⊢; omega⟩
    | .mZeroC q => fun p =>
        let j := eSlot q
        if hp0 : p.1 = 0 then
          Sum.inr ⟨P * procRecW + j.1 * slotRecW, by
            have h1 : (j.1 + 1) * slotRecW ≤ totSlots * slotRecW := Nat.mul_le_mul_right slotRecW (by omega)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, slotRecW] at h1 ⊢; omega⟩
        else
          Sum.inr ⟨P * procRecW + j.1 * slotRecW + 1 + B_p + (p.1 - 1), by
            have hp : p.1 < 1 + B_c := p.2
            have h1 : (j.1 + 1) * slotRecW ≤ totSlots * slotRecW := Nat.mul_le_mul_right slotRecW (by omega)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, slotRecW] at h1 ⊢; omega⟩
    | .mLeNext q => fun p =>
        if hs : q.2.1 + 1 < N_b q.1 then
          let j := eSlot q
          let j' := eSlot ⟨q.1, ⟨q.2.1 + 1, hs⟩⟩
          if hp1 : p.1 < B_p then
            Sum.inr ⟨P * procRecW + j'.1 * slotRecW + 1 + p.1, by
              have h1 : (j'.1 + 1) * slotRecW ≤ totSlots * slotRecW := Nat.mul_le_mul_right slotRecW (by omega)
              rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, slotRecW] at h1 ⊢; omega⟩
          else if hp2 : p.1 < 2 * B_p then
            Sum.inr ⟨P * procRecW + j.1 * slotRecW + 1 + (p.1 - B_p), by
              have h1 : (j.1 + 1) * slotRecW ≤ totSlots * slotRecW := Nat.mul_le_mul_right slotRecW (by omega)
              rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, slotRecW] at h1 ⊢; omega⟩
          else Sum.inl (.vLeNext q)
        else
          if p.1 < 2 * B_p then Sum.inl .vFalse else Sum.inl (.vLeNext q)
    | .mMonoChk q => fun p =>
        if hs : q.2.1 + 1 < N_b q.1 then
          let j := eSlot q
          let j' := eSlot ⟨q.1, ⟨q.2.1 + 1, hs⟩⟩
          if p.1 = 0 then
            Sum.inr ⟨P * procRecW + j'.1 * slotRecW, by
              have h1 : (j'.1 + 1) * slotRecW ≤ totSlots * slotRecW := Nat.mul_le_mul_right slotRecW (by omega)
              rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, slotRecW] at h1 ⊢; omega⟩
          else if p.1 = 1 then
            Sum.inr ⟨P * procRecW + j.1 * slotRecW, by
              have h1 : (j.1 + 1) * slotRecW ≤ totSlots * slotRecW := Nat.mul_le_mul_right slotRecW (by omega)
              rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, slotRecW] at h1 ⊢; omega⟩
          else Sum.inl (.vLeNext q)
        else Sum.inl .vFalse
    | .mMatch => dyMatchWire P L_dy C_tot B_c B_b B_p
  have hTriv : ∀ m : DyMod P SlotIdx, (net m).isTrivalent := fun m => by
    cases m <;> dsimp only [arity, net] <;>
      first | exact singleVertNet_triv (by omega) _ | exact hBktT | exact hZPT | exact hZCT | exact hLeT | exact hMtT
  obtain ⟨N, hNT, hNE, hNSz⟩ := compileTrivModNet (DyVar SlotIdx) (DyMod P SlotIdx) arity net hTriv wire
  have hEq : N.eval = dyadicSlotFun := by
    funext x
    rw [hNE x]
    let charge (y : Fin P) : ℕ :=
      bitsToNat fun i : Fin B_c => x ⟨y.1 * procRecW + i.1, by
        have h1 : (y.1 + 1) * procRecW ≤ P * procRecW := Nat.mul_le_mul_right procRecW (by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, procRecW] at h1 ⊢; omega⟩
    let b_y (y : Fin P) : ℕ :=
      bitsToNat fun i : Fin B_b => x ⟨y.1 * procRecW + B_c + i.1, by
        have h1 : (y.1 + 1) * procRecW ≤ P * procRecW := Nat.mul_le_mul_right procRecW (by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, procRecW] at h1 ⊢; omega⟩
    let s_y (y : Fin P) : ℕ :=
      bitsToNat fun i : Fin B_p => x ⟨y.1 * procRecW + B_c + B_b + i.1, by
        have h1 : (y.1 + 1) * procRecW ≤ P * procRecW := Nat.mul_le_mul_right procRecW (by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, procRecW] at h1 ⊢; omega⟩
    let occ (b : Fin (L_dy + 1)) (s : Fin (N_b b)) : Bool :=
      x ⟨P * procRecW + (slotOff b + s.1) * slotRecW, by
        have hlt : slotOff b + s.1 < totSlots := slotOffFn_lt P L_dy C_tot b s
        have h1 : (slotOff b + s.1 + 1) * slotRecW ≤ totSlots * slotRecW :=
          Nat.mul_le_mul_right slotRecW (by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, slotRecW] at h1 ⊢; omega⟩
    let proc (b : Fin (L_dy + 1)) (s : Fin (N_b b)) : ℕ :=
      bitsToNat fun i : Fin B_p => x ⟨P * procRecW + (slotOff b + s.1) * slotRecW + 1 + i.1, by
        have hlt : slotOff b + s.1 < totSlots := slotOffFn_lt P L_dy C_tot b s
        have h1 : (slotOff b + s.1 + 1) * slotRecW ≤ totSlots * slotRecW :=
          Nat.mul_le_mul_right slotRecW (by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, slotRecW] at h1 ⊢; omega⟩
    let chg (b : Fin (L_dy + 1)) (s : Fin (N_b b)) : ℕ :=
      bitsToNat fun i : Fin B_c => x ⟨P * procRecW + (slotOff b + s.1) * slotRecW + 1 + B_p + i.1, by
        have hlt : slotOff b + s.1 < totSlots := slotOffFn_lt P L_dy C_tot b s
        have h1 : (slotOff b + s.1 + 1) * slotRecW ≤ totSlots * slotRecW :=
          Nat.mul_le_mul_right slotRecW (by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, slotRecW] at h1 ⊢; omega⟩
    let good : DyVar SlotIdx → Bool
      | .vFalse => false
      | .vTrue => true
      | .vLeNext q =>
          if hs : q.2.1 + 1 < N_b q.1 then
            decide (proc q.1 ⟨q.2.1 + 1, hs⟩ ≤ proc q.1 q.2)
          else true
    let targetCond : Prop :=
      (∀ y : Fin P, charge y ≤ 2 ^ L_dy ∧ b_y y = (dyBucket (charge y)).1 ∧
        s_y y < N_b (dyBucket (charge y))) ∧
      (∀ y₁ y₂ : Fin P, b_y y₁ = b_y y₂ → s_y y₁ = s_y y₂ → y₁ = y₂) ∧
      (∀ y : Fin P,
        ∃ (b : Fin (L_dy + 1)) (s : Fin (N_b b)),
          occ b s = true ∧ b.1 = b_y y ∧ s.1 = s_y y ∧
          proc b s = y.1 ∧ chg b s = charge y) ∧
      (∀ (b : Fin (L_dy + 1)) (s : Fin (N_b b)),
        occ b s = true →
          ∃ y : Fin P, b_y y = b.1 ∧ s_y y = s.1 ∧
            proc b s = y.1 ∧ chg b s = charge y) ∧
      (∀ (b : Fin (L_dy + 1)) (s : Fin (N_b b)),
        occ b s = false → proc b s = 0 ∧ chg b s = 0) ∧
      (∀ (b : Fin (L_dy + 1)) (s : Fin (N_b b)) (hs : s.1 + 1 < N_b b),
        occ b ⟨s.1 + 1, hs⟩ = true →
          occ b s = true ∧ proc b s < proc b ⟨s.1 + 1, hs⟩)
    have hite1 : ∀ (P' : Prop) [Decidable P'], ((if P' then (1 : K) else 0) = 1) ↔ P' := fun P' _ => by
      by_cases hP' : P' <;> simp [hP']
    have hSlotVal : ∀ q : SlotIdx, (eSlot q).1 = slotOff q.1 + q.2.1 := fun _ => rfl
    have hOccSymm : ∀ j : Fin totSlots,
        x ⟨P * procRecW + j.1 * slotRecW, by
          have h1 := Nat.mul_le_mul_right slotRecW (show j.1 + 1 ≤ totSlots by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, slotRecW] at h1 ⊢; omega⟩ =
        occ (eSlot.symm j).1 (eSlot.symm j).2 := by
      intro j; dsimp only [occ]; congr 1; exact Fin.ext (by
        have he := congrArg Fin.val (eSlot.apply_symm_apply j)
        rw [hSlotVal] at he; dsimp only; rw [he])
    have hProcSymm : ∀ j : Fin totSlots,
        (bitsToNat fun i : Fin B_p => x ⟨P * procRecW + j.1 * slotRecW + 1 + i.1, by
          have h1 := Nat.mul_le_mul_right slotRecW (show j.1 + 1 ≤ totSlots by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, slotRecW] at h1 ⊢; omega⟩) =
        proc (eSlot.symm j).1 (eSlot.symm j).2 := by
      intro j; dsimp only [proc]; congr 1; funext i; congr 1; exact Fin.ext (by
        have he := congrArg Fin.val (eSlot.apply_symm_apply j)
        rw [hSlotVal] at he; dsimp only; rw [he])
    have hChgSymm : ∀ j : Fin totSlots,
        (bitsToNat fun i : Fin B_c => x ⟨P * procRecW + j.1 * slotRecW + 1 + B_p + i.1, by
          have h1 := Nat.mul_le_mul_right slotRecW (show j.1 + 1 ≤ totSlots by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, slotRecW] at h1 ⊢; omega⟩) =
        chg (eSlot.symm j).1 (eSlot.symm j).2 := by
      intro j; dsimp only [chg]; congr 1; funext i; congr 1; exact Fin.ext (by
        have he := congrArg Fin.val (eSlot.apply_symm_apply j)
        rw [hSlotVal] at he; dsimp only; rw [he])
    have hprod : ∀ assign : DyVar SlotIdx → Bool,
        (∏ m : DyMod P SlotIdx, (net m).eval (fun p => Sum.elim assign x (wire m p))) =
        if assign = good then dyadicSlotFun x else 0 := by
      intro assign
      have h01 : ∀ m : DyMod P SlotIdx,
          (net m).eval (fun p => Sum.elim assign x (wire m p)) = 0 ∨
          (net m).eval (fun p => Sum.elim assign x (wire m p)) = 1 := fun m => by
        cases m
        · dsimp only [net]; rw [singleVertNet_eval]; split_ifs <;> simp
        · dsimp only [net]; rw [singleVertNet_eval]; split_ifs <;> simp
        · change N_bkt.eval _ = 0 ∨ _; rw [hBktE]; split_ifs <;> simp
        · change N_zp.eval _ = 0 ∨ _; rw [hZPE]; split_ifs <;> simp
        · change N_zc.eval _ = 0 ∨ _; rw [hZCE]; split_ifs <;> simp
        · change N_le.eval _ = 0 ∨ _; rw [hLeE]; dsimp only [leFunBp]; split_ifs <;> simp
        · dsimp only [net]; rw [singleVertNet_eval]; split_ifs <;> simp
        · change N_mt.eval _ = 0 ∨ _; rw [hMtE]; dsimp only [matchFun]; split_ifs <;> simp
      rw [prod_eq_ite_of_zero_or_one _ h01]
      have hAllIff : (∀ m : DyMod P SlotIdx,
          (net m).eval (fun p => Sum.elim assign x (wire m p)) = 1) ↔
          (assign = good ∧ targetCond) := by
        constructor
        · intro hall
          have hF : assign .vFalse = false := by
            have h1 := hall .mFalse; dsimp only [net, wire] at h1; rw [singleVertNet_eval, hite1] at h1; exact h1
          have hT : assign .vTrue = true := by
            have h1 := hall .mTrue; dsimp only [net, wire] at h1; rw [singleVertNet_eval, hite1] at h1; exact h1
          have hBktOk : ∀ y : Fin P, charge y ≤ 2 ^ L_dy ∧ b_y y = (dyBucket (charge y)).1 := by
            intro y; have h1 := hall (.mBucket y); change N_bkt.eval _ = 1 at h1
            rw [hBktE] at h1; rw [hite1] at h1
            have hcEq : bitsToNat (fun i : Fin B_c =>
                Sum.elim assign x (wire (.mBucket y) ⟨i.1, by dsimp only [arity]; omega⟩)) = charge y := by
              dsimp only [charge, wire]; congr 1
            have hbEq : bitsToNat (fun i : Fin B_b =>
                Sum.elim assign x (wire (.mBucket y) ⟨B_c + i.1, by dsimp only [arity]; omega⟩)) = b_y y :=
              congrArg bitsToNat (funext fun i => congrArg x (Fin.ext (Nat.add_assoc _ _ _).symm))
            rw [hcEq, hbEq] at h1; exact h1
          have hZeroOk : ∀ (b : Fin (L_dy + 1)) (s : Fin (N_b b)),
              occ b s = false → proc b s = 0 ∧ chg b s = 0 := by
            intro b s hocc
            have hP1 := hall (.mZeroP ⟨b, s⟩); change N_zp.eval _ = 1 at hP1; rw [hZPE, hite1] at hP1
            have hP0 : Sum.elim assign x (wire (.mZeroP ⟨b, s⟩) ⟨0, by dsimp only [arity]; omega⟩) = false := by
              dsimp only [wire]; exact hocc
            have hPbits := hP1 hP0
            have hProc0 : proc b s = 0 := (bitsToNat_eq_zero_iff _).mpr fun i => by
              have hi := hPbits i; dsimp only [wire] at hi
              exact (congrArg x (Fin.ext (Nat.add_assoc _ _ _))).trans hi
            have hC1 := hall (.mZeroC ⟨b, s⟩); change N_zc.eval _ = 1 at hC1; rw [hZCE, hite1] at hC1
            have hC0 : Sum.elim assign x (wire (.mZeroC ⟨b, s⟩) ⟨0, by dsimp only [arity]; omega⟩) = false := by
              dsimp only [wire]; simp only [↓reduceDIte, Sum.elim_inr]; exact hocc
            have hCbits := hC1 hC0
            have hChg0 : chg b s = 0 := (bitsToNat_eq_zero_iff _).mpr fun i => by
              have hi := hCbits i; dsimp only [wire] at hi
              have hne : 1 + i.1 ≠ 0 := by omega
              simp only [hne, ↓reduceDIte, Sum.elim_inr, Nat.add_sub_cancel_left] at hi
              exact hi
            exact ⟨hProc0, hChg0⟩
          have hLeN : ∀ q : SlotIdx, assign (.vLeNext q) = good (.vLeNext q) := by
            intro q; have h1 := hall (.mLeNext q); change N_le.eval _ = 1 at h1
            rw [hLeE] at h1; dsimp only [leFunBp] at h1; rw [hite1] at h1
            by_cases hs : q.2.1 + 1 < N_b q.1
            · have ha : bitsToNat (fun i : Fin B_p =>
                  Sum.elim assign x (wire (.mLeNext q) ⟨i.1, by dsimp only [arity]; omega⟩)) =
                  proc q.1 ⟨q.2.1 + 1, hs⟩ := by
                dsimp only [proc]; congr 1; funext i; dsimp only [wire]
                simp only [hs, ↓reduceDIte, i.2, Sum.elim_inr]; rfl
              have hb : bitsToNat (fun i : Fin B_p =>
                  Sum.elim assign x (wire (.mLeNext q) ⟨B_p + i.1, by dsimp only [arity]; omega⟩)) =
                  proc q.1 q.2 := by
                dsimp only [proc]; congr 1; funext i; dsimp only [wire]
                have h1' : ¬ (B_p + i.1 < B_p) := by omega
                have h2' : B_p + i.1 < 2 * B_p := by omega
                simp only [hs, ↓reduceDIte, h1', h2', Nat.add_sub_cancel_left, Sum.elim_inr]; rfl
              have hc : Sum.elim assign x (wire (.mLeNext q) ⟨2 * B_p, by dsimp only [arity]; omega⟩) =
                  assign (.vLeNext q) := by
                dsimp only [wire]
                have h1' : ¬ (2 * B_p < B_p) := by omega
                simp [hs, h1']
              rw [ha, hb, hc] at h1; simpa [good, hs] using h1
            · have ha : bitsToNat (fun i : Fin B_p =>
                  Sum.elim assign x (wire (.mLeNext q) ⟨i.1, by dsimp only [arity]; omega⟩)) = 0 := by
                refine (bitsToNat_eq_zero_iff _).mpr fun i => ?_
                dsimp only [wire]; have h1' : i.1 < 2 * B_p := by omega
                simp [hs, h1', hF]
              have hb : bitsToNat (fun i : Fin B_p =>
                  Sum.elim assign x (wire (.mLeNext q) ⟨B_p + i.1, by dsimp only [arity]; omega⟩)) = 0 := by
                refine (bitsToNat_eq_zero_iff _).mpr fun i => ?_
                dsimp only [wire]; have h1' : B_p + i.1 < 2 * B_p := by omega
                simp [hs, h1', hF]
              have hc : Sum.elim assign x (wire (.mLeNext q) ⟨2 * B_p, by dsimp only [arity]; omega⟩) =
                  assign (.vLeNext q) := by
                dsimp only [wire]; simp [hs]
              rw [ha, hb, hc] at h1; simpa [good, hs] using h1
          have hMonoOk : ∀ (b : Fin (L_dy + 1)) (s : Fin (N_b b)) (hs : s.1 + 1 < N_b b),
              occ b ⟨s.1 + 1, hs⟩ = true → occ b s = true ∧ proc b s < proc b ⟨s.1 + 1, hs⟩ := by
            intro b s hs hocc'
            have h1 := hall (.mMonoChk ⟨b, s⟩); dsimp only [net, wire] at h1
            rw [singleVertNet_eval, hite1] at h1
            simp only [hs, ↓reduceDIte, Fin.val_zero, ↓reduceIte, Sum.elim_inr, Fin.val_one,
              Nat.one_ne_zero, Fin.val_two, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Sum.elim_inl,
              hLeN ⟨b, s⟩, good] at h1
            obtain ⟨ho, hleF⟩ := h1 hocc'
            have hnotle := of_decide_eq_false hleF
            exact ⟨ho, by omega⟩
          have hAss : assign = good := by
            funext u; cases u with
            | vFalse => exact hF
            | vTrue => exact hT
            | vLeNext q => exact hLeN q
          -- Extract matching clauses from `.mMatch`
          obtain ⟨hA_act, hA_key, hA_val, hB_act, hB_key, hB_val⟩ :=
            dyMatchWire_eval P L_dy C_tot B_c B_b B_p hBb hBp x assign hF hT
          have hMt := hall .mMatch
          change N_mt.eval (fun p => Sum.elim assign x (dyMatchWire P L_dy C_tot B_c B_b B_p p)) = 1 at hMt
          rw [hMtE] at hMt; dsimp only [matchFun, recW, procRecW, slotRecW] at hMt; rw [hite1] at hMt
          obtain ⟨hInjA_raw, _, hAB_raw, hBA_raw⟩ := hMt
          have hInjA : ∀ y₁ y₂ : Fin P, b_y y₁ = b_y y₂ → s_y y₁ = s_y y₂ → y₁ = y₂ := by
            intro y₁ y₂ hb hs
            exact hInjA_raw y₁ y₂ (hA_act y₁) (hA_act y₂)
              (by rw [hA_key y₁, hA_key y₂]; change b_y y₁ + 2 ^ B_b * s_y y₁ = b_y y₂ + 2 ^ B_b * s_y y₂
                  rw [hb, hs])
          have hFwd : ∀ y : Fin P,
              ∃ (b : Fin (L_dy + 1)) (s : Fin (N_b b)),
                occ b s = true ∧ b.1 = b_y y ∧ s.1 = s_y y ∧
                proc b s = y.1 ∧ chg b s = charge y := by
            intro y
            obtain ⟨j, hbj, hkj, hvj⟩ := hAB_raw y (hA_act y)
            rw [hB_act j] at hbj; rw [hOccSymm j] at hbj
            rw [hB_key j, hA_key y] at hkj
            have hkeyP := div_mod_pair_eq (by have := (eSlot.symm j).1.2; omega) (bitsToNat_lt _) hkj
            have hvalEq : bitsToNat (fun i : Fin (B_p + B_c) =>
                Sum.elim assign x (dyMatchWire P L_dy C_tot B_c B_b B_p
                  ⟨(P + j.1) * (1 + (B_b + B_p) + (B_p + B_c)) + 1 + (B_b + B_p) + i.1, by
                    have h1 := Nat.mul_le_mul_right (1 + (B_b + B_p) + (B_p + B_c))
                      (show P + j.1 + 1 ≤ P + totSlots by omega)
                    rw [Nat.add_mul, one_mul] at h1; dsimp only [totSlots, N_b] at h1 ⊢; omega⟩)) =
                bitsToNat (fun i : Fin (B_p + B_c) =>
                Sum.elim assign x (dyMatchWire P L_dy C_tot B_c B_b B_p
                  ⟨y.1 * (1 + (B_b + B_p) + (B_p + B_c)) + 1 + (B_b + B_p) + i.1, by
                    have h1 := Nat.mul_le_mul_right (1 + (B_b + B_p) + (B_p + B_c))
                      (show y.1 + 1 ≤ P + totSlots by omega)
                    rw [Nat.add_mul, one_mul] at h1; dsimp only [totSlots, N_b] at h1 ⊢; omega⟩)) := congrArg bitsToNat hvj
            rw [hB_val j, hA_val y] at hvalEq
            have hvalP := div_mod_pair_eq (bitsToNat_lt _) (lt_of_lt_of_le y.2 hBp) hvalEq
            refine ⟨(eSlot.symm j).1, (eSlot.symm j).2, hbj, hkeyP.1, hkeyP.2, ?_, ?_⟩
            · rw [← hProcSymm j]; exact hvalP.1
            · rw [← hChgSymm j]; exact hvalP.2
          have hBwd : ∀ (b : Fin (L_dy + 1)) (s : Fin (N_b b)),
              occ b s = true →
                ∃ y : Fin P, b_y y = b.1 ∧ s_y y = s.1 ∧
                  proc b s = y.1 ∧ chg b s = charge y := by
            intro b s hocc
            let j := eSlot ⟨b, s⟩
            have hj : eSlot.symm j = ⟨b, s⟩ := eSlot.symm_apply_apply _
            have hbj : Sum.elim assign x (dyMatchWire P L_dy C_tot B_c B_b B_p
                ⟨(P + j.1) * (1 + (B_b + B_p) + (B_p + B_c)), by
                  have h1 := Nat.mul_le_mul_right (1 + (B_b + B_p) + (B_p + B_c))
                    (show P + j.1 + 1 ≤ P + totSlots by omega)
                  rw [Nat.add_mul, one_mul] at h1; dsimp only [totSlots, N_b] at h1 ⊢; omega⟩) = true := by
              rw [hB_act j]; exact hocc
            obtain ⟨y, _, hky, hvy⟩ := hBA_raw j hbj
            rw [hA_key y, hB_key j] at hky
            have hkeyRHS : (eSlot.symm j).1.1 + 2 ^ B_b * (eSlot.symm j).2.1 = b.1 + 2 ^ B_b * s.1 := by rw [hj]
            rw [hkeyRHS] at hky
            have hkeyP := div_mod_pair_eq (bitsToNat_lt _) (by have := b.2; omega) hky
            have hvalEq : bitsToNat (fun i : Fin (B_p + B_c) =>
                Sum.elim assign x (dyMatchWire P L_dy C_tot B_c B_b B_p
                  ⟨y.1 * (1 + (B_b + B_p) + (B_p + B_c)) + 1 + (B_b + B_p) + i.1, by
                    have h1 := Nat.mul_le_mul_right (1 + (B_b + B_p) + (B_p + B_c))
                      (show y.1 + 1 ≤ P + totSlots by omega)
                    rw [Nat.add_mul, one_mul] at h1; dsimp only [totSlots, N_b] at h1 ⊢; omega⟩)) =
                bitsToNat (fun i : Fin (B_p + B_c) =>
                Sum.elim assign x (dyMatchWire P L_dy C_tot B_c B_b B_p
                  ⟨(P + j.1) * (1 + (B_b + B_p) + (B_p + B_c)) + 1 + (B_b + B_p) + i.1, by
                    have h1 := Nat.mul_le_mul_right (1 + (B_b + B_p) + (B_p + B_c))
                      (show P + j.1 + 1 ≤ P + totSlots by omega)
                    rw [Nat.add_mul, one_mul] at h1; dsimp only [totSlots, N_b] at h1 ⊢; omega⟩)) := congrArg bitsToNat hvy
            rw [hA_val y, hB_val j] at hvalEq
            have hvalP := div_mod_pair_eq (lt_of_lt_of_le y.2 hBp) (bitsToNat_lt _) hvalEq
            exact ⟨y, hkeyP.1, hkeyP.2, hvalP.1.symm, hvalP.2.symm⟩
          refine ⟨hAss, fun y => ?_, hInjA, hFwd, hBwd, hZeroOk, hMonoOk⟩
          obtain ⟨hcL, hby⟩ := hBktOk y
          obtain ⟨b, s, _, hb', hs', _, _⟩ := hFwd y
          have hbe : b = dyBucket (charge y) := Fin.ext (hb'.trans hby)
          subst hbe
          exact ⟨hcL, hby, hs' ▸ s.2⟩
        · rintro ⟨rfl, hBS, hInjA, hFwd, hBwd, hZeroOk, hMonoOk⟩ m
          cases m with
          | mFalse => dsimp only [net, wire]; rw [singleVertNet_eval, hite1]; rfl
          | mTrue => dsimp only [net, wire]; rw [singleVertNet_eval, hite1]; rfl
          | mBucket y =>
            change N_bkt.eval _ = 1; rw [hBktE, hite1]
            have hcEq : bitsToNat (fun i : Fin B_c =>
                Sum.elim good x (wire (.mBucket y) ⟨i.1, by dsimp only [arity]; omega⟩)) = charge y := by
              dsimp only [charge, wire]; congr 1
            have hbEq : bitsToNat (fun i : Fin B_b =>
                Sum.elim good x (wire (.mBucket y) ⟨B_c + i.1, by dsimp only [arity]; omega⟩)) = b_y y :=
              congrArg bitsToNat (funext fun i => congrArg x (Fin.ext (Nat.add_assoc _ _ _).symm))
            rw [hcEq, hbEq]; exact ⟨(hBS y).1, (hBS y).2.1⟩
          | mZeroP q =>
            change N_zp.eval _ = 1; rw [hZPE, hite1]; intro h0 i
            have hocc : occ q.1 q.2 = false := h0
            have hp0 := (hZeroOk q.1 q.2 hocc).1
            have hbi := (bitsToNat_eq_zero_iff _).mp hp0 i
            dsimp only [wire]
            exact (congrArg x (Fin.ext (Nat.add_assoc _ _ _).symm)).trans hbi
          | mZeroC q =>
            change N_zc.eval _ = 1; rw [hZCE, hite1]; intro h0 i
            have hocc : occ q.1 q.2 = false := by
              dsimp only [wire] at h0; simp only [↓reduceDIte, Sum.elim_inr] at h0; exact h0
            have hc0 := (hZeroOk q.1 q.2 hocc).2
            have hbi := (bitsToNat_eq_zero_iff _).mp hc0 i
            dsimp only [wire]
            have hne : 1 + i.1 ≠ 0 := by omega
            simp only [hne, ↓reduceDIte, Sum.elim_inr, Nat.add_sub_cancel_left]
            exact hbi
          | mLeNext q =>
            change N_le.eval _ = 1; rw [hLeE]; dsimp only [leFunBp]; rw [hite1]
            by_cases hs : q.2.1 + 1 < N_b q.1
            · have ha : bitsToNat (fun i : Fin B_p =>
                  Sum.elim good x (wire (.mLeNext q) ⟨i.1, by dsimp only [arity]; omega⟩)) =
                  proc q.1 ⟨q.2.1 + 1, hs⟩ := by
                dsimp only [proc]; congr 1; funext i; dsimp only [wire]
                simp only [hs, ↓reduceDIte, i.2, Sum.elim_inr]; rfl
              have hb : bitsToNat (fun i : Fin B_p =>
                  Sum.elim good x (wire (.mLeNext q) ⟨B_p + i.1, by dsimp only [arity]; omega⟩)) =
                  proc q.1 q.2 := by
                dsimp only [proc]; congr 1; funext i; dsimp only [wire]
                have h1' : ¬ (B_p + i.1 < B_p) := by omega
                have h2' : B_p + i.1 < 2 * B_p := by omega
                simp only [hs, ↓reduceDIte, h1', h2', Nat.add_sub_cancel_left, Sum.elim_inr]; rfl
              have hc : Sum.elim good x (wire (.mLeNext q) ⟨2 * B_p, by dsimp only [arity]; omega⟩) =
                  good (.vLeNext q) := by
                dsimp only [wire]
                have h1' : ¬ (2 * B_p < B_p) := by omega
                simp [hs, h1']
              rw [ha, hb, hc]; simp [good, hs]
            · have ha : bitsToNat (fun i : Fin B_p =>
                  Sum.elim good x (wire (.mLeNext q) ⟨i.1, by dsimp only [arity]; omega⟩)) = 0 := by
                refine (bitsToNat_eq_zero_iff _).mpr fun i => ?_
                dsimp only [wire]
                have h1' : i.1 < 2 * B_p := by omega
                simp [hs, h1', good]
              have hb : bitsToNat (fun i : Fin B_p =>
                  Sum.elim good x (wire (.mLeNext q) ⟨B_p + i.1, by dsimp only [arity]; omega⟩)) = 0 := by
                refine (bitsToNat_eq_zero_iff _).mpr fun i => ?_
                dsimp only [wire]
                have h1' : B_p + i.1 < 2 * B_p := by omega
                simp [hs, h1', good]
              have hc : Sum.elim good x (wire (.mLeNext q) ⟨2 * B_p, by dsimp only [arity]; omega⟩) =
                  good (.vLeNext q) := by dsimp only [wire]; simp [hs]
              rw [ha, hb, hc]; simp [good, hs]
          | mMonoChk q =>
            dsimp only [net, wire]; rw [singleVertNet_eval, hite1]
            by_cases hs : q.2.1 + 1 < N_b q.1
            · simp only [hs, ↓reduceDIte, Fin.val_zero, ↓reduceIte, Sum.elim_inr, Fin.val_one,
                Nat.one_ne_zero, Fin.val_two, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Sum.elim_inl, good]
              intro hocc'
              obtain ⟨ho, hlt⟩ := hMonoOk q.1 q.2 hs hocc'
              exact ⟨ho, decide_eq_false (by omega)⟩
            · simp only [hs, ↓reduceDIte, Sum.elim_inl, good, Bool.false_eq_true, false_implies]
          | mMatch =>
            obtain ⟨hA_act, hA_key, hA_val, hB_act, hB_key, hB_val⟩ :=
              dyMatchWire_eval P L_dy C_tot B_c B_b B_p hBb hBp x good rfl rfl
            change N_mt.eval (fun p => Sum.elim good x (dyMatchWire P L_dy C_tot B_c B_b B_p p)) = 1
            rw [hMtE]; dsimp only [matchFun, recW, procRecW, slotRecW]; rw [hite1]
            refine ⟨?_, ?_, ?_, ?_⟩
            · intro y₁ y₂ _ _ hk
              rw [hA_key y₁, hA_key y₂] at hk
              have hp := div_mod_pair_eq (bitsToNat_lt _) (bitsToNat_lt _) hk
              exact hInjA y₁ y₂ hp.1 hp.2
            · intro j₁ j₂ _ _ hk
              rw [hB_key j₁, hB_key j₂] at hk
              have hp := div_mod_pair_eq (by have := (eSlot.symm j₁).1.2; omega)
                (by have := (eSlot.symm j₂).1.2; omega) hk
              have hq : eSlot.symm j₁ = eSlot.symm j₂ := by
                cases hq1 : eSlot.symm j₁ with | mk b₁ s₁ =>
                cases hq2 : eSlot.symm j₂ with | mk b₂ s₂ =>
                rw [hq1, hq2] at hp
                have hbe : b₁ = b₂ := Fin.ext hp.1
                subst hbe
                exact Sigma.ext rfl (heq_of_eq (Fin.ext hp.2))
              exact eSlot.symm.injective hq
            · intro y _
              obtain ⟨b, s, hocc, hb', hs', hpr, hch⟩ := hFwd y
              let j := eSlot ⟨b, s⟩
              have hj : eSlot.symm j = ⟨b, s⟩ := eSlot.symm_apply_apply _
              have hkeyLHS : (eSlot.symm j).1.1 + 2 ^ B_b * (eSlot.symm j).2.1 = b.1 + 2 ^ B_b * s.1 := by rw [hj]
              refine ⟨j, by rw [hB_act j]; exact hocc, ?_, ?_⟩
              · rw [hB_key j, hA_key y, hkeyLHS, hb', hs']
              · apply bitsToNat_injective
                rw [hB_val j, hA_val y]
                change proc b s + 2 ^ B_p * chg b s = y.1 + 2 ^ B_p * charge y
                rw [hpr, hch]
            · intro j hbj
              rw [hB_act j, hOccSymm j] at hbj
              obtain ⟨y, hby, hsy, hpr, hch⟩ := hBwd (eSlot.symm j).1 (eSlot.symm j).2 hbj
              refine ⟨y, hA_act y, ?_, ?_⟩
              · rw [hA_key y, hB_key j]; change b_y y + 2 ^ B_b * s_y y = _; rw [hby, hsy]
              · apply bitsToNat_injective
                rw [hA_val y, hB_val j, hProcSymm j, hChgSymm j, hpr, hch]
      by_cases hg : assign = good
      · rw [if_pos hg]
        dsimp only [dyadicSlotFun]
        by_cases hc : targetCond
        · rw [if_pos (hAllIff.mpr ⟨hg, hc⟩), if_pos hc]
        · rw [if_neg (fun h => hc (hAllIff.mp h).2), if_neg hc]
      · rw [if_neg hg, if_neg (fun h => hg (hAllIff.mp h).1)]
    refine Eq.trans (Finset.sum_congr rfl fun assign _ => hprod assign) (sum_ite_eq_val good _)
  -- Size bound
  have hS1 := le_trans (netVol_le_of_exists N hNT hEq) hNSz
  have hModSum : (∑ m : DyMod P SlotIdx, 3 * (net m).size) =
      6 + 6 + 3 * N_mt.size + P * (3 * N_bkt.size) +
      totSlots * (3 * N_zp.size) + totSlots * (3 * N_zc.size) +
      totSlots * (3 * N_le.size) + 12 * totSlots := by
    rw [sum_dyMod (fun m => 3 * (net m).size)]
    have sF : 3 * (net .mFalse).size = 6 := rfl
    have sT : 3 * (net .mTrue).size = 6 := rfl
    have sM : 3 * (net .mMatch).size = 3 * N_mt.size := rfl
    have sB : (∑ y : Fin P, 3 * (net (.mBucket y)).size) = P * (3 * N_bkt.size) := by
      have : ∀ y : Fin P, 3 * (net (.mBucket y)).size = 3 * N_bkt.size := fun _ => rfl
      simp_rw [this]; simp
    have sZP : (∑ q : SlotIdx, 3 * (net (.mZeroP q)).size) = totSlots * (3 * N_zp.size) := by
      have : ∀ q : SlotIdx, 3 * (net (.mZeroP q)).size = 3 * N_zp.size := fun _ => rfl
      simp_rw [this]; simp [hCardSlot]
    have sZC : (∑ q : SlotIdx, 3 * (net (.mZeroC q)).size) = totSlots * (3 * N_zc.size) := by
      have : ∀ q : SlotIdx, 3 * (net (.mZeroC q)).size = 3 * N_zc.size := fun _ => rfl
      simp_rw [this]; simp [hCardSlot]
    have sLe : (∑ q : SlotIdx, 3 * (net (.mLeNext q)).size) = totSlots * (3 * N_le.size) := by
      have : ∀ q : SlotIdx, 3 * (net (.mLeNext q)).size = 3 * N_le.size := fun _ => rfl
      simp_rw [this]; simp [hCardSlot]
    have sMn : (∑ q : SlotIdx, 3 * (net (.mMonoChk q)).size) = 12 * totSlots := by
      have : ∀ q : SlotIdx, 3 * (net (.mMonoChk q)).size = 12 := fun _ => rfl
      simp_rw [this]; simp [hCardSlot, Nat.mul_comm]
    rw [sF, sT, sM, sB, sZP, sZC, sLe, sMn]
  have hCardInt : Fintype.card (DyVar SlotIdx) = 2 + totSlots := by
    rw [Fintype.card_congr (dyVarEquiv SlotIdx)]
    simp only [Fintype.card_sum, Fintype.card_unit, hCardSlot]; omega
  exact dySlot_size_arith C_arith C_bs P totSlots L_dy B_c B_b B_p
    N_bkt.size N_zp.size N_zc.size N_le.size N_mt.size (netVol K dyadicSlotFun)
    hBktSz hZPSz hZCSz (by rw [hLeSz]; exact hLe B_p) (by rw [hMtSz]; exact hMtVol)
    (by rw [hModSum, hCardInt] at hS1; dsimp only [totIn, procRecW, slotRecW] at hS1; exact hS1)

/-! ## Section 4: Part 2 — Dyadic-Slot Universal Seat-Pool Compiler -/

private lemma two_pow_clog_le_two_mul {n : ℕ} (hn : 1 ≤ n) : 2 ^ Nat.clog 2 n ≤ 2 * n := by
  by_cases h1 : n = 1
  · subst h1; simp
  · have hpos : 1 ≤ Nat.clog 2 n := by
      have : 0 < Nat.clog 2 n := Nat.clog_pos (by omega) (by omega)
      omega
    have hlt : 2 ^ (Nat.clog 2 n - 1) < n := by
      by_contra hge
      have := (Nat.clog_le_iff_le_pow (by omega)).mpr (not_lt.mp hge)
      omega
    have hpow : 2 ^ Nat.clog 2 n = 2 * 2 ^ (Nat.clog 2 n - 1) := by
      have : Nat.clog 2 n = (Nat.clog 2 n - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ, mul_comm]
    omega

private lemma dyadicSeatPoolNet_exists {K : Type} [Field K] (C_bs : ℕ)
    (hSeatPool : ∀ (K_seat : ℕ) (u_seat : Fin K_seat → ℕ)
      (W_seat : ∀ r : Fin K_seat, (Fin (u_seat r) → Bool) → K)
      (_hPos : ∀ r : Fin K_seat, 1 ≤ u_seat r)
      (S : ℕ) (seatKind : Fin S → Fin K_seat) (T_in B_v B_p : ℕ)
      (_hBp : ∀ r : Fin K_seat, u_seat r < 2 ^ B_p),
      let totPorts : ℕ := ∑ s : Fin S, u_seat (seatKind s)
      let k : ℕ := max 1 (Nat.clog 2 (T_in + totPorts))
      let inRecW : ℕ := 1 + (B_v + B_p) + 1
      let seatMetaW : ℕ := 1 + B_v + B_p
      let totIn : ℕ := T_in * inRecW + S * seatMetaW
      ∃ N : TensorNet K totIn,
        (∀ v : Fin N.numVerts,
          N.deg v ≤ 3 ∨
          ∃ (r : Fin K_seat) (hdeg : N.deg v = u_seat r),
            ∀ y : Fin (N.deg v) → Bool,
              N.table v y = W_seat r (fun q => y (Fin.cast hdeg.symm q))) ∧
        (∀ x : Fin totIn → Bool,
          let actIn (i : Fin T_in) : Bool :=
            x ⟨i.1 * inRecW, by
              have h1 : (i.1 + 1) * inRecW ≤ T_in * inRecW := Nat.mul_le_mul_right inRecW (by omega)
              rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, inRecW] at h1 ⊢; omega⟩
          let keyIn (i : Fin T_in) : ℕ :=
            bitsToNat fun b : Fin (B_v + B_p) =>
              x ⟨i.1 * inRecW + 1 + b.1, by
                have h1 : (i.1 + 1) * inRecW ≤ T_in * inRecW := Nat.mul_le_mul_right inRecW (by omega)
                rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, inRecW] at h1 ⊢; omega⟩
          let bitIn (i : Fin T_in) : Bool :=
            x ⟨i.1 * inRecW + 1 + (B_v + B_p), by
              have h1 : (i.1 + 1) * inRecW ≤ T_in * inRecW := Nat.mul_le_mul_right inRecW (by omega)
              rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, inRecW] at h1 ⊢; omega⟩
          let actSeat (s : Fin S) : Bool :=
            x ⟨T_in * inRecW + s.1 * seatMetaW, by
              have h1 : (s.1 + 1) * seatMetaW ≤ S * seatMetaW := Nat.mul_le_mul_right seatMetaW (by omega)
              rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, seatMetaW] at h1 ⊢; omega⟩
          let vIdSeat (s : Fin S) : ℕ :=
            bitsToNat fun b : Fin B_v =>
              x ⟨T_in * inRecW + s.1 * seatMetaW + 1 + b.1, by
                have h1 : (s.1 + 1) * seatMetaW ≤ S * seatMetaW := Nat.mul_le_mul_right seatMetaW (by omega)
                rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, seatMetaW] at h1 ⊢; omega⟩
          let degSeat (s : Fin S) : ℕ :=
            bitsToNat fun b : Fin B_p =>
              x ⟨T_in * inRecW + s.1 * seatMetaW + 1 + B_v + b.1, by
                have h1 : (s.1 + 1) * seatMetaW ≤ S * seatMetaW := Nat.mul_le_mul_right seatMetaW (by omega)
                rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, seatMetaW] at h1 ⊢; omega⟩
          let portAct (s : Fin S) (p : Fin (u_seat (seatKind s))) : Bool :=
            actSeat s && decide (p.1 < degSeat s)
          let portKey (s : Fin S) (p : Fin (u_seat (seatKind s))) : ℕ :=
            vIdSeat s + 2 ^ B_v * p.1
          let validMatch : Prop :=
            (∀ s : Fin S, actSeat s = true → degSeat s ≤ u_seat (seatKind s)) ∧
            (∀ i₁ i₂ : Fin T_in, actIn i₁ = true → actIn i₂ = true → keyIn i₁ = keyIn i₂ → i₁ = i₂) ∧
            (∀ s₁ s₂ : Fin S, ∀ (p₁ : Fin (u_seat (seatKind s₁))) (p₂ : Fin (u_seat (seatKind s₂))),
              portAct s₁ p₁ = true → portAct s₂ p₂ = true →
              portKey s₁ p₁ = portKey s₂ p₂ → (⟨s₁, p₁⟩ : Σ s, Fin (u_seat (seatKind s))) = ⟨s₂, p₂⟩) ∧
            (∀ i : Fin T_in, actIn i = true →
              ∃ (s : Fin S) (p : Fin (u_seat (seatKind s))),
                portAct s p = true ∧ portKey s p = keyIn i) ∧
            (∀ (s : Fin S) (p : Fin (u_seat (seatKind s))), portAct s p = true →
              ∃ i : Fin T_in, actIn i = true ∧ keyIn i = portKey s p)
          let seatBits (s : Fin S) (p : Fin (u_seat (seatKind s))) : Bool :=
            if h : portAct s p = true ∧ ∃ i : Fin T_in, actIn i = true ∧ keyIn i = portKey s p then
              bitIn (Classical.choose h.2)
            else false
          N.eval x =
            if validMatch then ∏ s : Fin S, W_seat (seatKind s) (seatBits s) else 0) ∧
        N.size ≤ C_bs * 2 ^ k * (k + 1) ^ 2 * (B_v + B_p + k + 2))
    (K_seat : ℕ) (u_seat : Fin K_seat → ℕ)
    (W_seat : ∀ r : Fin K_seat, (Fin (u_seat r) → Bool) → K)
    (hPos : ∀ r : Fin K_seat, 1 ≤ u_seat r)
    (P L_dy C_tot B_v B_p M_mul : ℕ)
    (hBp : ∀ r : Fin K_seat, u_seat r < 2 ^ B_p)
    (S_b : Fin (L_dy + 1) → ℕ)
    (seatKind_b : ∀ b : Fin (L_dy + 1), Fin (S_b b) → Fin K_seat)
    (hPortCap : ∀ b : Fin (L_dy + 1),
      (∑ s : Fin (S_b b), u_seat (seatKind_b b s)) ≤ M_mul * 2 ^ b.1) :
    let N_b (b : Fin (L_dy + 1)) : ℕ := if b.1 = 0 then P else min P ((2 * C_tot) / 2 ^ b.1)
    let inRecW : ℕ := 1 + (B_v + B_p) + 1
    let seatMetaW : ℕ := 1 + B_v + B_p
    let slotInW (b : Fin (L_dy + 1)) : ℕ := 2 ^ b.1 * inRecW + S_b b * seatMetaW
    let totIn : ℕ := ∑ b : Fin (L_dy + 1), N_b b * slotInW b
    let bOff (b : Fin (L_dy + 1)) : ℕ :=
      ∑ b' : Fin (L_dy + 1), if b'.1 < b.1 then N_b b' * slotInW b' else 0
    let K_max : ℕ := L_dy + Nat.clog 2 (M_mul + 1) + 2
    ∃ N : TensorNet K totIn,
      (∀ v : Fin N.numVerts,
        N.deg v ≤ 3 ∨
        ∃ (r : Fin K_seat) (hdeg : N.deg v = u_seat r),
          ∀ y : Fin (N.deg v) → Bool,
            N.table v y = W_seat r (fun q => y (Fin.cast hdeg.symm q))) ∧
      (∀ x : Fin totIn → Bool,
        let slotSlice (b : Fin (L_dy + 1)) (sl : Fin (N_b b)) (p : Fin (slotInW b)) : Bool :=
          x ⟨bOff b + sl.1 * slotInW b + p.1, by
            have hsplit : totIn =
                (∑ b' : Fin (L_dy + 1), if b'.1 < b.1 then N_b b' * slotInW b' else 0) +
                (∑ b' : Fin (L_dy + 1), if ¬ (b'.1 < b.1) then N_b b' * slotInW b' else 0) := by
              dsimp only [totIn]; rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun b' _ => ?_; split_ifs <;> omega
            have hge : N_b b * slotInW b ≤
                ∑ b' : Fin (L_dy + 1), if ¬ (b'.1 < b.1) then N_b b' * slotInW b' else 0 := by
              have h1 := Finset.single_le_sum
                (f := fun b' : Fin (L_dy + 1) => if ¬ (b'.1 < b.1) then N_b b' * slotInW b' else 0)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
              simpa using h1
            have hmul : (sl.1 + 1) * slotInW b ≤ N_b b * slotInW b :=
              Nat.mul_le_mul_right (slotInW b) (by omega)
            rw [Nat.add_mul, one_mul] at hmul
            dsimp only [bOff]; omega⟩
        let slotEval (b : Fin (L_dy + 1)) (sl : Fin (N_b b)) : K :=
          let xs := slotSlice b sl
          let actIn (i : Fin (2 ^ b.1)) : Bool :=
            xs ⟨i.1 * inRecW, by
              have h1 : (i.1 + 1) * inRecW ≤ 2 ^ b.1 * inRecW := Nat.mul_le_mul_right inRecW (by omega)
              rw [Nat.add_mul, one_mul] at h1; dsimp only [slotInW, inRecW] at h1 ⊢; omega⟩
          let keyIn (i : Fin (2 ^ b.1)) : ℕ :=
            bitsToNat fun q : Fin (B_v + B_p) =>
              xs ⟨i.1 * inRecW + 1 + q.1, by
                have h1 : (i.1 + 1) * inRecW ≤ 2 ^ b.1 * inRecW := Nat.mul_le_mul_right inRecW (by omega)
                rw [Nat.add_mul, one_mul] at h1; dsimp only [slotInW, inRecW] at h1 ⊢; omega⟩
          let bitIn (i : Fin (2 ^ b.1)) : Bool :=
            xs ⟨i.1 * inRecW + 1 + (B_v + B_p), by
              have h1 : (i.1 + 1) * inRecW ≤ 2 ^ b.1 * inRecW := Nat.mul_le_mul_right inRecW (by omega)
              rw [Nat.add_mul, one_mul] at h1; dsimp only [slotInW, inRecW] at h1 ⊢; omega⟩
          let actSeat (s : Fin (S_b b)) : Bool :=
            xs ⟨2 ^ b.1 * inRecW + s.1 * seatMetaW, by
              have h1 : (s.1 + 1) * seatMetaW ≤ S_b b * seatMetaW := Nat.mul_le_mul_right seatMetaW (by omega)
              rw [Nat.add_mul, one_mul] at h1; dsimp only [slotInW, seatMetaW] at h1 ⊢; omega⟩
          let vIdSeat (s : Fin (S_b b)) : ℕ :=
            bitsToNat fun q : Fin B_v =>
              xs ⟨2 ^ b.1 * inRecW + s.1 * seatMetaW + 1 + q.1, by
                have h1 : (s.1 + 1) * seatMetaW ≤ S_b b * seatMetaW := Nat.mul_le_mul_right seatMetaW (by omega)
                rw [Nat.add_mul, one_mul] at h1; dsimp only [slotInW, seatMetaW] at h1 ⊢; omega⟩
          let degSeat (s : Fin (S_b b)) : ℕ :=
            bitsToNat fun q : Fin B_p =>
              xs ⟨2 ^ b.1 * inRecW + s.1 * seatMetaW + 1 + B_v + q.1, by
                have h1 : (s.1 + 1) * seatMetaW ≤ S_b b * seatMetaW := Nat.mul_le_mul_right seatMetaW (by omega)
                rw [Nat.add_mul, one_mul] at h1; dsimp only [slotInW, seatMetaW] at h1 ⊢; omega⟩
          let portAct (s : Fin (S_b b)) (p : Fin (u_seat (seatKind_b b s))) : Bool :=
            actSeat s && decide (p.1 < degSeat s)
          let portKey (s : Fin (S_b b)) (p : Fin (u_seat (seatKind_b b s))) : ℕ :=
            vIdSeat s + 2 ^ B_v * p.1
          let validMatch : Prop :=
            (∀ s : Fin (S_b b), actSeat s = true → degSeat s ≤ u_seat (seatKind_b b s)) ∧
            (∀ i₁ i₂ : Fin (2 ^ b.1), actIn i₁ = true → actIn i₂ = true →
              keyIn i₁ = keyIn i₂ → i₁ = i₂) ∧
            (∀ s₁ s₂ : Fin (S_b b),
              ∀ (p₁ : Fin (u_seat (seatKind_b b s₁))) (p₂ : Fin (u_seat (seatKind_b b s₂))),
              portAct s₁ p₁ = true → portAct s₂ p₂ = true →
              portKey s₁ p₁ = portKey s₂ p₂ →
              (⟨s₁, p₁⟩ : Σ s : Fin (S_b b), Fin (u_seat (seatKind_b b s))) = ⟨s₂, p₂⟩) ∧
            (∀ i : Fin (2 ^ b.1), actIn i = true →
              ∃ (s : Fin (S_b b)) (p : Fin (u_seat (seatKind_b b s))),
                portAct s p = true ∧ portKey s p = keyIn i) ∧
            (∀ (s : Fin (S_b b)) (p : Fin (u_seat (seatKind_b b s))), portAct s p = true →
              ∃ i : Fin (2 ^ b.1), actIn i = true ∧ keyIn i = portKey s p)
          let seatBits (s : Fin (S_b b)) (p : Fin (u_seat (seatKind_b b s))) : Bool :=
            if h : portAct s p = true ∧
                ∃ i : Fin (2 ^ b.1), actIn i = true ∧ keyIn i = portKey s p then
              bitIn (Classical.choose h.2)
            else false
          if validMatch then ∏ s : Fin (S_b b), W_seat (seatKind_b b s) (seatBits s) else 0
        N.eval x = ∏ b : Fin (L_dy + 1), ∏ sl : Fin (N_b b), slotEval b sl) ∧
      N.size ≤
        (2 * C_bs) * (M_mul + 1) * (K_max + 1) ^ 2 * (B_v + B_p + K_max + 2) *
          (P + 2 * L_dy * C_tot) := by
  intro N_b inRecW seatMetaW slotInW totIn bOff K_max
  have hEach : ∀ b : Fin (L_dy + 1),
      ∃ N_bnet : TensorNet K (slotInW b),
        (∀ v : Fin N_bnet.numVerts,
          N_bnet.deg v ≤ 3 ∨
          ∃ (r : Fin K_seat) (hdeg : N_bnet.deg v = u_seat r),
            ∀ y : Fin (N_bnet.deg v) → Bool,
              N_bnet.table v y = W_seat r (fun q => y (Fin.cast hdeg.symm q))) ∧
        (∀ xs : Fin (slotInW b) → Bool,
          let actIn (i : Fin (2 ^ b.1)) : Bool :=
            xs ⟨i.1 * inRecW, by
              have h1 : (i.1 + 1) * inRecW ≤ 2 ^ b.1 * inRecW := Nat.mul_le_mul_right inRecW (by omega)
              rw [Nat.add_mul, one_mul] at h1; dsimp only [slotInW, inRecW] at h1 ⊢; omega⟩
          let keyIn (i : Fin (2 ^ b.1)) : ℕ :=
            bitsToNat fun q : Fin (B_v + B_p) =>
              xs ⟨i.1 * inRecW + 1 + q.1, by
                have h1 : (i.1 + 1) * inRecW ≤ 2 ^ b.1 * inRecW := Nat.mul_le_mul_right inRecW (by omega)
                rw [Nat.add_mul, one_mul] at h1; dsimp only [slotInW, inRecW] at h1 ⊢; omega⟩
          let bitIn (i : Fin (2 ^ b.1)) : Bool :=
            xs ⟨i.1 * inRecW + 1 + (B_v + B_p), by
              have h1 : (i.1 + 1) * inRecW ≤ 2 ^ b.1 * inRecW := Nat.mul_le_mul_right inRecW (by omega)
              rw [Nat.add_mul, one_mul] at h1; dsimp only [slotInW, inRecW] at h1 ⊢; omega⟩
          let actSeat (s : Fin (S_b b)) : Bool :=
            xs ⟨2 ^ b.1 * inRecW + s.1 * seatMetaW, by
              have h1 : (s.1 + 1) * seatMetaW ≤ S_b b * seatMetaW := Nat.mul_le_mul_right seatMetaW (by omega)
              rw [Nat.add_mul, one_mul] at h1; dsimp only [slotInW, seatMetaW] at h1 ⊢; omega⟩
          let vIdSeat (s : Fin (S_b b)) : ℕ :=
            bitsToNat fun q : Fin B_v =>
              xs ⟨2 ^ b.1 * inRecW + s.1 * seatMetaW + 1 + q.1, by
                have h1 : (s.1 + 1) * seatMetaW ≤ S_b b * seatMetaW := Nat.mul_le_mul_right seatMetaW (by omega)
                rw [Nat.add_mul, one_mul] at h1; dsimp only [slotInW, seatMetaW] at h1 ⊢; omega⟩
          let degSeat (s : Fin (S_b b)) : ℕ :=
            bitsToNat fun q : Fin B_p =>
              xs ⟨2 ^ b.1 * inRecW + s.1 * seatMetaW + 1 + B_v + q.1, by
                have h1 : (s.1 + 1) * seatMetaW ≤ S_b b * seatMetaW := Nat.mul_le_mul_right seatMetaW (by omega)
                rw [Nat.add_mul, one_mul] at h1; dsimp only [slotInW, seatMetaW] at h1 ⊢; omega⟩
          let portAct (s : Fin (S_b b)) (p : Fin (u_seat (seatKind_b b s))) : Bool :=
            actSeat s && decide (p.1 < degSeat s)
          let portKey (s : Fin (S_b b)) (p : Fin (u_seat (seatKind_b b s))) : ℕ :=
            vIdSeat s + 2 ^ B_v * p.1
          let validMatch : Prop :=
            (∀ s : Fin (S_b b), actSeat s = true → degSeat s ≤ u_seat (seatKind_b b s)) ∧
            (∀ i₁ i₂ : Fin (2 ^ b.1), actIn i₁ = true → actIn i₂ = true →
              keyIn i₁ = keyIn i₂ → i₁ = i₂) ∧
            (∀ s₁ s₂ : Fin (S_b b),
              ∀ (p₁ : Fin (u_seat (seatKind_b b s₁))) (p₂ : Fin (u_seat (seatKind_b b s₂))),
              portAct s₁ p₁ = true → portAct s₂ p₂ = true →
              portKey s₁ p₁ = portKey s₂ p₂ →
              (⟨s₁, p₁⟩ : Σ s : Fin (S_b b), Fin (u_seat (seatKind_b b s))) = ⟨s₂, p₂⟩) ∧
            (∀ i : Fin (2 ^ b.1), actIn i = true →
              ∃ (s : Fin (S_b b)) (p : Fin (u_seat (seatKind_b b s))),
                portAct s p = true ∧ portKey s p = keyIn i) ∧
            (∀ (s : Fin (S_b b)) (p : Fin (u_seat (seatKind_b b s))), portAct s p = true →
              ∃ i : Fin (2 ^ b.1), actIn i = true ∧ keyIn i = portKey s p)
          let seatBits (s : Fin (S_b b)) (p : Fin (u_seat (seatKind_b b s))) : Bool :=
            if h : portAct s p = true ∧
                ∃ i : Fin (2 ^ b.1), actIn i = true ∧ keyIn i = portKey s p then
              bitIn (Classical.choose h.2)
            else false
          N_bnet.eval xs =
            if validMatch then ∏ s : Fin (S_b b), W_seat (seatKind_b b s) (seatBits s) else 0) ∧
        N_bnet.size ≤ (2 * C_bs) * (M_mul + 1) * (K_max + 1) ^ 2 * (B_v + B_p + K_max + 2) * 2 ^ b.1 := by
    intro b
    obtain ⟨Nb, hDeg, hEv, hSz⟩ := hSeatPool K_seat u_seat W_seat hPos (S_b b) (seatKind_b b) (2 ^ b.1) B_v B_p hBp
    refine ⟨Nb, hDeg, hEv, ?_⟩
    let totP := ∑ s : Fin (S_b b), u_seat (seatKind_b b s)
    let kb := max 1 (Nat.clog 2 (2 ^ b.1 + totP))
    have hSumLe : 2 ^ b.1 + totP ≤ (M_mul + 1) * 2 ^ b.1 := by
      have := hPortCap b; dsimp only [totP]; linarith
    have hKbLe : kb ≤ K_max := by
      have h1 : 2 ^ b.1 + totP ≤ 2 ^ (b.1 + Nat.clog 2 (M_mul + 1)) := by
        calc 2 ^ b.1 + totP ≤ (M_mul + 1) * 2 ^ b.1 := hSumLe
          _ ≤ 2 ^ Nat.clog 2 (M_mul + 1) * 2 ^ b.1 := Nat.mul_le_mul_right _ (Nat.le_pow_clog (by omega) _)
          _ = 2 ^ (b.1 + Nat.clog 2 (M_mul + 1)) := by rw [pow_add, mul_comm]
      have hclog : Nat.clog 2 (2 ^ b.1 + totP) ≤ b.1 + Nat.clog 2 (M_mul + 1) :=
        (Nat.clog_le_iff_le_pow (by omega)).mpr h1
      dsimp only [kb, K_max]; omega
    have h2kb : 2 ^ kb ≤ 2 * (M_mul + 1) * 2 ^ b.1 := by
      have hpos : 1 ≤ 2 ^ b.1 + totP := by have := Nat.two_pow_pos b.1; omega
      dsimp only [kb]
      by_cases h1 : Nat.clog 2 (2 ^ b.1 + totP) ≤ 1
      · have hmax : max 1 (Nat.clog 2 (2 ^ b.1 + totP)) = 1 := max_eq_left h1
        rw [hmax]; have := Nat.two_pow_pos b.1
        calc 2 ^ 1 = 2 * 1 * 1 := by norm_num
          _ ≤ 2 * (M_mul + 1) * 2 ^ b.1 := Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by omega)) (by omega)
      · have hmax : max 1 (Nat.clog 2 (2 ^ b.1 + totP)) = Nat.clog 2 (2 ^ b.1 + totP) := max_eq_right (by omega)
        rw [hmax]
        calc 2 ^ Nat.clog 2 (2 ^ b.1 + totP) ≤ 2 * (2 ^ b.1 + totP) := two_pow_clog_le_two_mul hpos
          _ ≤ 2 * ((M_mul + 1) * 2 ^ b.1) := Nat.mul_le_mul_left 2 hSumLe
          _ = 2 * (M_mul + 1) * 2 ^ b.1 := by ring
    have hSq : (kb + 1) ^ 2 ≤ (K_max + 1) ^ 2 := by
      calc (kb + 1) ^ 2 = (kb + 1) * (kb + 1) := by ring
        _ ≤ (K_max + 1) * (K_max + 1) := Nat.mul_le_mul (by omega) (by omega)
        _ = (K_max + 1) ^ 2 := by ring
    calc Nb.size ≤ C_bs * 2 ^ kb * (kb + 1) ^ 2 * (B_v + B_p + kb + 2) := hSz
      _ ≤ C_bs * (2 * (M_mul + 1) * 2 ^ b.1) * (K_max + 1) ^ 2 * (B_v + B_p + K_max + 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left C_bs h2kb) hSq) (by omega)
      _ = (2 * C_bs) * (M_mul + 1) * (K_max + 1) ^ 2 * (B_v + B_p + K_max + 2) * 2 ^ b.1 := by ring
  let slotNet (b : Fin (L_dy + 1)) : TensorNet K (slotInW b) := (hEach b).choose
  have hSlotSpec (b : Fin (L_dy + 1)) := (hEach b).choose_spec
  let Idx := Σ b : Fin (L_dy + 1), Fin (N_b b)
  have hBoffLt : ∀ (bs : Idx) (p : Fin (slotInW bs.1)),
      bOff bs.1 + bs.2.1 * slotInW bs.1 + p.1 < totIn := by
    intro ⟨b, sl⟩ p
    dsimp only
    have hsplit : totIn =
        (∑ b' : Fin (L_dy + 1), if b'.1 < b.1 then N_b b' * slotInW b' else 0) +
        (∑ b' : Fin (L_dy + 1), if ¬ (b'.1 < b.1) then N_b b' * slotInW b' else 0) := by
      dsimp only [totIn]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b' _ => ?_; split_ifs <;> omega
    have hge : N_b b * slotInW b ≤
        ∑ b' : Fin (L_dy + 1), if ¬ (b'.1 < b.1) then N_b b' * slotInW b' else 0 := by
      have h1 := Finset.single_le_sum
        (f := fun b' : Fin (L_dy + 1) => if ¬ (b'.1 < b.1) then N_b b' * slotInW b' else 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
      simpa using h1
    have hmul : (sl.1 + 1) * slotInW b ≤ N_b b * slotInW b :=
      Nat.mul_le_mul_right (slotInW b) (by omega)
    rw [Nat.add_mul, one_mul] at hmul
    dsimp only [bOff]; omega
  have hBoffMono : ∀ b₁ b₂ : Fin (L_dy + 1), b₁.1 < b₂.1 →
      bOff b₁ + N_b b₁ * slotInW b₁ ≤ bOff b₂ := by
    intro b₁ b₂ hlt
    dsimp only [bOff]
    have h1 : (∑ b' : Fin (L_dy + 1), if b'.1 < b₁.1 then N_b b' * slotInW b' else 0) +
        N_b b₁ * slotInW b₁ =
        ∑ b' : Fin (L_dy + 1), if b'.1 ≤ b₁.1 then N_b b' * slotInW b' else 0 := by
      have hsingle : N_b b₁ * slotInW b₁ =
          ∑ b' : Fin (L_dy + 1), if b'.1 = b₁.1 then N_b b' * slotInW b' else 0 := by
        rw [Finset.sum_eq_single b₁]
        · simp
        · intro b' _ hne; have : b'.1 ≠ b₁.1 := fun h => hne (Fin.ext h); simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsingle, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b' _ => ?_
      by_cases h1' : b'.1 < b₁.1
      · have h2' : b'.1 ≠ b₁.1 := by omega
        have h3' : b'.1 ≤ b₁.1 := by omega
        simp [h1', h2', h3']
      · by_cases h2' : b'.1 = b₁.1
        · simp [h2']
        · have h3' : ¬ (b'.1 ≤ b₁.1) := by omega
          simp [h1', h2', h3']
    rw [h1]
    refine Finset.sum_le_sum fun b' _ => ?_
    split_ifs with hle hlt2
    · exact le_rfl
    · omega
    · exact Nat.zero_le _
    · exact le_rfl
  let eExt : (Σ bs : Idx, Fin (slotInW bs.1)) ≃ Fin totIn :=
    Equiv.ofBijective
      (fun ⟨bs, p⟩ => ⟨bOff bs.1 + bs.2.1 * slotInW bs.1 + p.1, hBoffLt bs p⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
        intro ⟨⟨b₁, sl₁⟩, p₁⟩ ⟨⟨b₂, sl₂⟩, p₂⟩ heq
        have hv : bOff b₁ + sl₁.1 * slotInW b₁ + p₁.1 = bOff b₂ + sl₂.1 * slotInW b₂ + p₂.1 :=
          congrArg Fin.val heq
        have hp1 : p₁.1 < slotInW b₁ := p₁.2
        have hp2 : p₂.1 < slotInW b₂ := p₂.2
        have hbe : b₁ = b₂ := by
          rcases lt_trichotomy b₁.1 b₂.1 with hlt | heq' | hgt
          · have hm := hBoffMono b₁ b₂ hlt
            have h1 : (sl₁.1 + 1) * slotInW b₁ ≤ N_b b₁ * slotInW b₁ :=
              Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, one_mul] at h1; omega
          · exact Fin.ext heq'
          · have hm := hBoffMono b₂ b₁ hgt
            have h1 : (sl₂.1 + 1) * slotInW b₂ ≤ N_b b₂ * slotInW b₂ :=
              Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, one_mul] at h1; omega
        subst hbe
        have hpair := div_mod_pair_eq hp1 hp2 (by
          have : p₁.1 + slotInW b₁ * sl₁.1 = p₂.1 + slotInW b₁ * sl₂.1 := by
            have := Nat.add_left_cancel (show bOff b₁ + (sl₁.1 * slotInW b₁ + p₁.1) =
              bOff b₁ + (sl₂.1 * slotInW b₁ + p₂.1) by omega)
            linarith
          exact this)
        have hsl : sl₁ = sl₂ := Fin.ext hpair.2
        have hp : p₁ = p₂ := Fin.ext hpair.1
        subst hsl; subst hp; rfl,
        by
          simp only [Fintype.card_sigma, Fintype.card_fin, Idx, totIn, Fintype.sum_sigma,
            Finset.sum_const, Finset.card_univ, smul_eq_mul]⟩)
  obtain ⟨N, hNVert, hNEval, hNSize⟩ :=
    tensorNetProd_exists (fun bs : Idx => slotInW bs.1) (fun bs : Idx => slotNet bs.1) totIn eExt
  refine ⟨N, ?_, ?_, ?_⟩
  · intro v
    obtain ⟨bs, v₀, hdeg, htab⟩ := hNVert v
    rcases (hSlotSpec bs.1).1 v₀ with hle3 | ⟨r, hd0, ht0⟩
    · exact Or.inl (hdeg.symm ▸ hle3)
    · refine Or.inr ⟨r, hdeg.trans hd0, fun y => ?_⟩
      rw [htab y, ht0]
      exact congrArg (W_seat r) (funext fun q => congrArg y (Fin.ext rfl))
  · intro x slotSlice slotEval
    rw [hNEval x, Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun b _ => Finset.prod_congr rfl fun sl _ => ?_
    exact (hSlotSpec b).2.1 (slotSlice b sl)
  · rw [hNSize, Fintype.sum_sigma]
    let mult := (2 * C_bs) * (M_mul + 1) * (K_max + 1) ^ 2 * (B_v + B_p + K_max + 2)
    calc (∑ b : Fin (L_dy + 1), ∑ _sl : Fin (N_b b), (slotNet b).size)
        = ∑ b : Fin (L_dy + 1), N_b b * (slotNet b).size := by simp
      _ ≤ ∑ b : Fin (L_dy + 1), N_b b * (mult * 2 ^ b.1) :=
          Finset.sum_le_sum fun b _ => Nat.mul_le_mul_left _ (hSlotSpec b).2.2
      _ = mult * (∑ b : Fin (L_dy + 1), 2 ^ b.1 * N_b b) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
      _ ≤ mult * (P + 2 * L_dy * C_tot) :=
          Nat.mul_le_mul_left mult (dyadic_capacity_le P L_dy C_tot)

private lemma canonicalSeatPool_exists (K_seat : ℕ) (u_seat : Fin K_seat → ℕ)
    (hPos : ∀ r, 1 ≤ u_seat r) (cap : ℕ) :
    ∃ (S_cap : ℕ) (seatKind_cap : Fin S_cap → Fin K_seat),
      (∑ s : Fin S_cap, u_seat (seatKind_cap s)) ≤ K_seat * cap ∧
      (∀ r : Fin K_seat,
        (Finset.univ.filter fun s : Fin S_cap => seatKind_cap s = r).card = cap / u_seat r) ∧
      (∀ mult : Fin K_seat → ℕ,
        (∑ r : Fin K_seat, mult r * u_seat r) ≤ cap →
        ∀ r : Fin K_seat, mult r ≤ cap / u_seat r) := by
  let S_cap : ℕ := ∑ r : Fin K_seat, cap / u_seat r
  have hCard : Fintype.card (Σ r : Fin K_seat, Fin (cap / u_seat r)) = S_cap := by simp [S_cap]
  let e : (Σ r : Fin K_seat, Fin (cap / u_seat r)) ≃ Fin S_cap := Fintype.equivFinOfCardEq hCard
  let seatKind_cap : Fin S_cap → Fin K_seat := fun s => (e.symm s).1
  refine ⟨S_cap, seatKind_cap, ?_, ?_, ?_⟩
  · rw [Fintype.sum_equiv e.symm (fun s => u_seat (seatKind_cap s)) (fun q => u_seat q.1) (fun _ => rfl),
        Fintype.sum_sigma]
    calc (∑ r : Fin K_seat, ∑ _i : Fin (cap / u_seat r), u_seat r)
        = ∑ r : Fin K_seat, (cap / u_seat r) * u_seat r := by simp
      _ ≤ ∑ _r : Fin K_seat, cap := Finset.sum_le_sum fun r _ => Nat.div_mul_le_self cap (u_seat r)
      _ = K_seat * cap := by simp
  · intro r
    symm
    rw [← Fintype.card_fin (cap / u_seat r), ← Finset.card_univ]
    refine Finset.card_bij (fun (i : Fin (cap / u_seat r)) _ => e ⟨r, i⟩) ?_ ?_ ?_
    · intro i _; simp [seatKind_cap]
    · intro i₁ _ i₂ _ h
      have hs := e.injective h
      exact eq_of_heq (Sigma.mk.inj hs).2
    · intro s hs
      have hr : (e.symm s).1 = r := (Finset.mem_filter.mp hs).2
      refine ⟨hr ▸ (e.symm s).2, Finset.mem_univ _, ?_⟩
      have hsig : (⟨r, hr ▸ (e.symm s).2⟩ : Σ r, Fin (cap / u_seat r)) = e.symm s := by
        have hgen : ∀ (q : Σ r, Fin (cap / u_seat r)) (hq : q.1 = r),
            (⟨r, hq ▸ q.2⟩ : Σ r, Fin (cap / u_seat r)) = q := by
          rintro ⟨_, _⟩ rfl; rfl
        exact hgen (e.symm s) hr
      rw [hsig, e.apply_symm_apply]
  · intro mult hsum r
    rw [Nat.le_div_iff_mul_le (hPos r)]
    exact le_trans (Finset.single_le_sum (f := fun r' => mult r' * u_seat r')
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)) hsum

/-! ## Section 5: Part 3 — Global Keyed Active-Chunk Stream Equivalence -/

private lemma keyed_activeBij_iff (N_src N_dst B_k w_pay : ℕ)
    (act_out : Fin N_src → Bool)
    (key_out : Fin N_src → Fin B_k → Bool)
    (pay_out : Fin N_src → Fin w_pay → Bool)
    (act_in : Fin N_dst → Bool)
    (key_in : Fin N_dst → Fin B_k → Bool)
    (pay_in : Fin N_dst → Fin w_pay → Bool)
    (hDistinctOut : ∀ i₁ i₂ : Fin N_src, act_out i₁ = true → act_out i₂ = true →
      bitsToNat (key_out i₁) = bitsToNat (key_out i₂) → i₁ = i₂) :
    let fullOut (i : Fin N_src) (q : Fin (B_k + w_pay)) : Bool :=
      if hq : q.1 < B_k then key_out i ⟨q.1, hq⟩ else pay_out i ⟨q.1 - B_k, by omega⟩
    let fullIn (j : Fin N_dst) (q : Fin (B_k + w_pay)) : Bool :=
      if hq : q.1 < B_k then key_in j ⟨q.1, hq⟩ else pay_in j ⟨q.1 - B_k, by omega⟩
    (∃ (π : { i : Fin N_src // act_out i = true } ≃ { j : Fin N_dst // act_in j = true }),
        ∀ i, fullIn (π i).1 = fullOut i.1) ↔
    ((∀ j₁ j₂ : Fin N_dst, act_in j₁ = true → act_in j₂ = true →
        bitsToNat (key_in j₁) = bitsToNat (key_in j₂) → j₁ = j₂) ∧
      (∀ i : Fin N_src, act_out i = true →
        ∃ j : Fin N_dst, act_in j = true ∧
          bitsToNat (key_in j) = bitsToNat (key_out i) ∧ pay_in j = pay_out i) ∧
      (∀ j : Fin N_dst, act_in j = true →
        ∃ i : Fin N_src, act_out i = true ∧
          bitsToNat (key_out i) = bitsToNat (key_in j) ∧ pay_out i = pay_in j)) := by
  intro fullOut fullIn
  have hFullEq : ∀ (i : Fin N_src) (j : Fin N_dst),
      fullIn j = fullOut i ↔ bitsToNat (key_in j) = bitsToNat (key_out i) ∧ pay_in j = pay_out i := by
    intro i j
    constructor
    · intro h
      refine ⟨congrArg bitsToNat (funext fun b => ?_), funext fun b => ?_⟩
      · have hb := congrFun h ⟨b.1, by omega⟩
        dsimp only [fullIn, fullOut] at hb; simp only [b.2, ↓reduceDIte] at hb; exact hb
      · have hb := congrFun h ⟨B_k + b.1, by omega⟩
        dsimp only [fullIn, fullOut] at hb
        have hnot : ¬ (B_k + b.1 < B_k) := by omega
        simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left] at hb; exact hb
    · rintro ⟨hk, hp⟩
      have hke : key_in j = key_out i := bitsToNat_injective hk
      funext q; dsimp only [fullIn, fullOut]; split_ifs
      · exact congrFun hke _
      · exact congrFun hp _
  constructor
  · rintro ⟨π, hπ⟩
    refine ⟨?_, ?_, ?_⟩
    · intro j₁ j₂ h1 h2 hk
      let i₁ := π.symm ⟨j₁, h1⟩
      let i₂ := π.symm ⟨j₂, h2⟩
      have he1 := (hFullEq i₁.1 j₁).mp (by have := hπ i₁; rwa [π.apply_symm_apply] at this)
      have he2 := (hFullEq i₂.1 j₂).mp (by have := hπ i₂; rwa [π.apply_symm_apply] at this)
      have hiEq : i₁ = i₂ := Subtype.ext (hDistinctOut i₁.1 i₂.1 i₁.2 i₂.2 (he1.1.symm.trans (hk.trans he2.1)))
      have hjEq : (⟨j₁, h1⟩ : { j : Fin N_dst // act_in j = true }) = ⟨j₂, h2⟩ := by
        simpa [i₁, i₂] using congrArg π hiEq
      exact congrArg Subtype.val hjEq
    · intro i hi
      obtain ⟨hk, hp⟩ := (hFullEq i (π ⟨i, hi⟩).1).mp (hπ ⟨i, hi⟩)
      exact ⟨(π ⟨i, hi⟩).1, (π ⟨i, hi⟩).2, hk, hp⟩
    · intro j hj
      let i := π.symm ⟨j, hj⟩
      have he := (hFullEq i.1 j).mp (by have := hπ i; rwa [π.apply_symm_apply] at this)
      exact ⟨i.1, i.2, he.1.symm, he.2.symm⟩
  · rintro ⟨hDistinctIn, hFwd, hBwd⟩
    let f : { i : Fin N_src // act_out i = true } → { j : Fin N_dst // act_in j = true } :=
      fun i => ⟨(hFwd i.1 i.2).choose, (hFwd i.1 i.2).choose_spec.1⟩
    let g : { j : Fin N_dst // act_in j = true } → { i : Fin N_src // act_out i = true } :=
      fun j => ⟨(hBwd j.1 j.2).choose, (hBwd j.1 j.2).choose_spec.1⟩
    let π : { i : Fin N_src // act_out i = true } ≃ { j : Fin N_dst // act_in j = true } :=
      { toFun := f
        invFun := g
        left_inv := fun i => Subtype.ext (by
          have h1 := (hFwd i.1 i.2).choose_spec
          have h2 := (hBwd (f i).1 (f i).2).choose_spec
          exact hDistinctOut (g (f i)).1 i.1 h2.1 i.2 (h2.2.1.trans h1.2.1))
        right_inv := fun j => Subtype.ext (by
          have h1 := (hBwd j.1 j.2).choose_spec
          have h2 := (hFwd (g j).1 (g j).2).choose_spec
          exact hDistinctIn (f (g j)).1 j.1 h2.1 j.2 (h2.2.1.trans h1.2.1)) }
    refine ⟨π, fun i => (hFullEq i.1 (f i).1).mpr ?_⟩
    exact (hFwd i.1 i.2).choose_spec.2

end SimpleOmega94.DyadicRouter

open SimpleOmega94

theorem solution :
    ∃ C_dy : ℕ, 1 ≤ C_dy ∧
      -- =======================================================================
      -- PART 1: Dyadic bucket slot allocation (capacity, uniqueness, network)
      -- =======================================================================
      (∀ (P L_dy C_tot B_c B_b B_p : ℕ),
        2 ^ L_dy < 2 ^ B_c → L_dy < 2 ^ B_b → P ≤ 2 ^ B_p →
        let N_b (b : Fin (L_dy + 1)) : ℕ :=
          if b.1 = 0 then P else min P ((2 * C_tot) / 2 ^ b.1)
        let dyBucket (c : ℕ) : Fin (L_dy + 1) :=
          ⟨min L_dy (if c ≤ 1 then 0 else Nat.clog 2 c), by omega⟩
        let totSlots : ℕ := ∑ b : Fin (L_dy + 1), N_b b
        let slotOff (b : Fin (L_dy + 1)) : ℕ :=
          ∑ b' : Fin (L_dy + 1), if b'.1 < b.1 then N_b b' else 0
        -- (1a) Capacity and chunk-count bounds
        (∑ b : Fin (L_dy + 1), 2 ^ b.1 * N_b b) ≤ P + 2 * L_dy * C_tot ∧
        (∀ w : ℕ, 1 ≤ w →
          (∑ b : Fin (L_dy + 1), N_b b * ((2 ^ b.1 + w - 1) / w)) * w ≤
            P + 2 * L_dy * C_tot + (L_dy + 1) * P * w) ∧
        -- (1b) Unique canonical slot assignment for every feasible `charge : Fin P → ℕ`
        (∀ charge : Fin P → ℕ,
          (∀ y : Fin P, charge y ≤ 2 ^ L_dy) →
          (∑ y : Fin P, charge y) ≤ C_tot →
          ∃! data :
              (Fin P → ℕ) × (Fin P → ℕ) ×
              (∀ b : Fin (L_dy + 1), Fin (N_b b) → Bool) ×
              (∀ b : Fin (L_dy + 1), Fin (N_b b) → ℕ) ×
              (∀ b : Fin (L_dy + 1), Fin (N_b b) → ℕ),
            let b_y := data.1
            let s_y := data.2.1
            let occ := data.2.2.1
            let proc := data.2.2.2.1
            let chg := data.2.2.2.2
            (∀ y : Fin P, b_y y = (dyBucket (charge y)).1 ∧ s_y y < N_b (dyBucket (charge y))) ∧
            (∀ y₁ y₂ : Fin P, b_y y₁ = b_y y₂ → s_y y₁ = s_y y₂ → y₁ = y₂) ∧
            (∀ y : Fin P,
              ∃ (b : Fin (L_dy + 1)) (s : Fin (N_b b)),
                occ b s = true ∧ b.1 = b_y y ∧ s.1 = s_y y ∧
                proc b s = y.1 ∧ chg b s = charge y) ∧
            (∀ (b : Fin (L_dy + 1)) (s : Fin (N_b b)),
              occ b s = true →
                ∃ y : Fin P, b_y y = b.1 ∧ s_y y = s.1 ∧
                  proc b s = y.1 ∧ chg b s = charge y) ∧
            (∀ (b : Fin (L_dy + 1)) (s : Fin (N_b b)),
              occ b s = false → proc b s = 0 ∧ chg b s = 0) ∧
            (∀ (b : Fin (L_dy + 1)) (s : Fin (N_b b)) (hs : s.1 + 1 < N_b b),
              occ b ⟨s.1 + 1, hs⟩ = true →
                occ b s = true ∧ proc b s < proc b ⟨s.1 + 1, hs⟩)) ∧
        -- (1c) Trivalent indicator network for `dyadicSlotFun` over every field `K`
        (∀ (K : Type) [Field K],
          let procRecW : ℕ := B_c + B_b + B_p
          let slotRecW : ℕ := 1 + B_p + B_c
          let totIn : ℕ := P * procRecW + totSlots * slotRecW
          let k_dy : ℕ := max 1 (Nat.clog 2 (P + totSlots))
          let dyadicSlotFun : (Fin totIn → Bool) → K := fun x =>
            let charge (y : Fin P) : ℕ :=
              bitsToNat fun i : Fin B_c =>
                x ⟨y.1 * procRecW + i.1, by
                  have h1 : (y.1 + 1) * procRecW ≤ P * procRecW :=
                    Nat.mul_le_mul_right procRecW (by omega)
                  rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, procRecW] at h1 ⊢; omega⟩
            let b_y (y : Fin P) : ℕ :=
              bitsToNat fun i : Fin B_b =>
                x ⟨y.1 * procRecW + B_c + i.1, by
                  have h1 : (y.1 + 1) * procRecW ≤ P * procRecW :=
                    Nat.mul_le_mul_right procRecW (by omega)
                  rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, procRecW] at h1 ⊢; omega⟩
            let s_y (y : Fin P) : ℕ :=
              bitsToNat fun i : Fin B_p =>
                x ⟨y.1 * procRecW + B_c + B_b + i.1, by
                  have h1 : (y.1 + 1) * procRecW ≤ P * procRecW :=
                    Nat.mul_le_mul_right procRecW (by omega)
                  rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, procRecW] at h1 ⊢; omega⟩
            let hOffLt : ∀ (b : Fin (L_dy + 1)) (s : Fin (N_b b)),
                slotOff b + s.1 < totSlots := fun b s => by
              have hsplit : totSlots =
                  (∑ b' : Fin (L_dy + 1), if b'.1 < b.1 then N_b b' else 0) +
                  (∑ b' : Fin (L_dy + 1), if ¬ (b'.1 < b.1) then N_b b' else 0) := by
                dsimp only [totSlots]
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun b' _ => ?_
                split_ifs <;> omega
              have hge : N_b b ≤ ∑ b' : Fin (L_dy + 1), if ¬ (b'.1 < b.1) then N_b b' else 0 := by
                have hmem : b ∈ (Finset.univ : Finset (Fin (L_dy + 1))) := Finset.mem_univ b
                have h1 := Finset.single_le_sum
                  (f := fun b' : Fin (L_dy + 1) => if ¬ (b'.1 < b.1) then N_b b' else 0)
                  (fun _ _ => Nat.zero_le _) hmem
                simpa using h1
              dsimp only [slotOff]; omega
            let occ (b : Fin (L_dy + 1)) (s : Fin (N_b b)) : Bool :=
              x ⟨P * procRecW + (slotOff b + s.1) * slotRecW, by
                have hlt := hOffLt b s
                have h1 : (slotOff b + s.1 + 1) * slotRecW ≤ totSlots * slotRecW :=
                  Nat.mul_le_mul_right slotRecW (by omega)
                rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, slotRecW] at h1 ⊢; omega⟩
            let proc (b : Fin (L_dy + 1)) (s : Fin (N_b b)) : ℕ :=
              bitsToNat fun i : Fin B_p =>
                x ⟨P * procRecW + (slotOff b + s.1) * slotRecW + 1 + i.1, by
                  have hlt := hOffLt b s
                  have h1 : (slotOff b + s.1 + 1) * slotRecW ≤ totSlots * slotRecW :=
                    Nat.mul_le_mul_right slotRecW (by omega)
                  rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, slotRecW] at h1 ⊢; omega⟩
            let chg (b : Fin (L_dy + 1)) (s : Fin (N_b b)) : ℕ :=
              bitsToNat fun i : Fin B_c =>
                x ⟨P * procRecW + (slotOff b + s.1) * slotRecW + 1 + B_p + i.1, by
                  have hlt := hOffLt b s
                  have h1 : (slotOff b + s.1 + 1) * slotRecW ≤ totSlots * slotRecW :=
                    Nat.mul_le_mul_right slotRecW (by omega)
                  rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, slotRecW] at h1 ⊢; omega⟩
            if (∀ y : Fin P, charge y ≤ 2 ^ L_dy ∧ b_y y = (dyBucket (charge y)).1 ∧
                  s_y y < N_b (dyBucket (charge y))) ∧
               (∀ y₁ y₂ : Fin P, b_y y₁ = b_y y₂ → s_y y₁ = s_y y₂ → y₁ = y₂) ∧
               (∀ y : Fin P,
                 ∃ (b : Fin (L_dy + 1)) (s : Fin (N_b b)),
                   occ b s = true ∧ b.1 = b_y y ∧ s.1 = s_y y ∧
                   proc b s = y.1 ∧ chg b s = charge y) ∧
               (∀ (b : Fin (L_dy + 1)) (s : Fin (N_b b)),
                 occ b s = true →
                   ∃ y : Fin P, b_y y = b.1 ∧ s_y y = s.1 ∧
                     proc b s = y.1 ∧ chg b s = charge y) ∧
               (∀ (b : Fin (L_dy + 1)) (s : Fin (N_b b)),
                 occ b s = false → proc b s = 0 ∧ chg b s = 0) ∧
               (∀ (b : Fin (L_dy + 1)) (s : Fin (N_b b)) (hs : s.1 + 1 < N_b b),
                 occ b ⟨s.1 + 1, hs⟩ = true →
                   occ b s = true ∧ proc b s < proc b ⟨s.1 + 1, hs⟩)
            then 1 else 0
          netVol K dyadicSlotFun ≤
            C_dy * 2 ^ k_dy * (k_dy + 1) ^ 2 *
              (B_c + B_p + (L_dy + 1) * (B_b + 1) + k_dy + 2))) ∧
      -- =======================================================================
      -- PART 2: Dyadic-slot universal seat-pool compiler
      -- =======================================================================
      (∀ (K : Type) [Field K] (K_seat : ℕ)
        (u_seat : Fin K_seat → ℕ)
        (W_seat : ∀ r : Fin K_seat, (Fin (u_seat r) → Bool) → K)
        (_hPos : ∀ r : Fin K_seat, 1 ≤ u_seat r)
        (P L_dy C_tot B_v B_p M_mul : ℕ)
        (_hBp : ∀ r : Fin K_seat, u_seat r < 2 ^ B_p)
        (S_b : Fin (L_dy + 1) → ℕ)
        (seatKind_b : ∀ b : Fin (L_dy + 1), Fin (S_b b) → Fin K_seat)
        (_hPortCap : ∀ b : Fin (L_dy + 1),
          (∑ s : Fin (S_b b), u_seat (seatKind_b b s)) ≤ M_mul * 2 ^ b.1),
        let N_b (b : Fin (L_dy + 1)) : ℕ :=
          if b.1 = 0 then P else min P ((2 * C_tot) / 2 ^ b.1)
        let inRecW : ℕ := 1 + (B_v + B_p) + 1
        let seatMetaW : ℕ := 1 + B_v + B_p
        let slotInW (b : Fin (L_dy + 1)) : ℕ := 2 ^ b.1 * inRecW + S_b b * seatMetaW
        let totIn : ℕ := ∑ b : Fin (L_dy + 1), N_b b * slotInW b
        let bOff (b : Fin (L_dy + 1)) : ℕ :=
          ∑ b' : Fin (L_dy + 1), if b'.1 < b.1 then N_b b' * slotInW b' else 0
        let K_max : ℕ := L_dy + Nat.clog 2 (M_mul + 1) + 2
        ∃ N : TensorNet K totIn,
          (∀ v : Fin N.numVerts,
            N.deg v ≤ 3 ∨
            ∃ (r : Fin K_seat) (hdeg : N.deg v = u_seat r),
              ∀ y : Fin (N.deg v) → Bool,
                N.table v y = W_seat r (fun q => y (Fin.cast hdeg.symm q))) ∧
          (∀ x : Fin totIn → Bool,
            let slotSlice (b : Fin (L_dy + 1)) (sl : Fin (N_b b)) (p : Fin (slotInW b)) : Bool :=
              x ⟨bOff b + sl.1 * slotInW b + p.1, by
                have hsplit : totIn =
                    (∑ b' : Fin (L_dy + 1), if b'.1 < b.1 then N_b b' * slotInW b' else 0) +
                    (∑ b' : Fin (L_dy + 1), if ¬ (b'.1 < b.1) then N_b b' * slotInW b' else 0) := by
                  dsimp only [totIn]; rw [← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun b' _ => ?_; split_ifs <;> omega
                have hge : N_b b * slotInW b ≤
                    ∑ b' : Fin (L_dy + 1), if ¬ (b'.1 < b.1) then N_b b' * slotInW b' else 0 := by
                  have h1 := Finset.single_le_sum
                    (f := fun b' : Fin (L_dy + 1) => if ¬ (b'.1 < b.1) then N_b b' * slotInW b' else 0)
                    (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
                  simpa using h1
                have hmul : (sl.1 + 1) * slotInW b ≤ N_b b * slotInW b :=
                  Nat.mul_le_mul_right (slotInW b) (by omega)
                rw [Nat.add_mul, one_mul] at hmul
                dsimp only [bOff]; omega⟩
            let slotEval (b : Fin (L_dy + 1)) (sl : Fin (N_b b)) : K :=
              let xs := slotSlice b sl
              let actIn (i : Fin (2 ^ b.1)) : Bool :=
                xs ⟨i.1 * inRecW, by
                  have h1 : (i.1 + 1) * inRecW ≤ 2 ^ b.1 * inRecW :=
                    Nat.mul_le_mul_right inRecW (by omega)
                  rw [Nat.add_mul, one_mul] at h1; dsimp only [slotInW, inRecW] at h1 ⊢; omega⟩
              let keyIn (i : Fin (2 ^ b.1)) : ℕ :=
                bitsToNat fun q : Fin (B_v + B_p) =>
                  xs ⟨i.1 * inRecW + 1 + q.1, by
                    have h1 : (i.1 + 1) * inRecW ≤ 2 ^ b.1 * inRecW :=
                      Nat.mul_le_mul_right inRecW (by omega)
                    rw [Nat.add_mul, one_mul] at h1; dsimp only [slotInW, inRecW] at h1 ⊢; omega⟩
              let bitIn (i : Fin (2 ^ b.1)) : Bool :=
                xs ⟨i.1 * inRecW + 1 + (B_v + B_p), by
                  have h1 : (i.1 + 1) * inRecW ≤ 2 ^ b.1 * inRecW :=
                    Nat.mul_le_mul_right inRecW (by omega)
                  rw [Nat.add_mul, one_mul] at h1; dsimp only [slotInW, inRecW] at h1 ⊢; omega⟩
              let actSeat (s : Fin (S_b b)) : Bool :=
                xs ⟨2 ^ b.1 * inRecW + s.1 * seatMetaW, by
                  have h1 : (s.1 + 1) * seatMetaW ≤ S_b b * seatMetaW :=
                    Nat.mul_le_mul_right seatMetaW (by omega)
                  rw [Nat.add_mul, one_mul] at h1; dsimp only [slotInW, seatMetaW] at h1 ⊢; omega⟩
              let vIdSeat (s : Fin (S_b b)) : ℕ :=
                bitsToNat fun q : Fin B_v =>
                  xs ⟨2 ^ b.1 * inRecW + s.1 * seatMetaW + 1 + q.1, by
                    have h1 : (s.1 + 1) * seatMetaW ≤ S_b b * seatMetaW :=
                      Nat.mul_le_mul_right seatMetaW (by omega)
                    rw [Nat.add_mul, one_mul] at h1; dsimp only [slotInW, seatMetaW] at h1 ⊢; omega⟩
              let degSeat (s : Fin (S_b b)) : ℕ :=
                bitsToNat fun q : Fin B_p =>
                  xs ⟨2 ^ b.1 * inRecW + s.1 * seatMetaW + 1 + B_v + q.1, by
                    have h1 : (s.1 + 1) * seatMetaW ≤ S_b b * seatMetaW :=
                      Nat.mul_le_mul_right seatMetaW (by omega)
                    rw [Nat.add_mul, one_mul] at h1; dsimp only [slotInW, seatMetaW] at h1 ⊢; omega⟩
              let portAct (s : Fin (S_b b)) (p : Fin (u_seat (seatKind_b b s))) : Bool :=
                actSeat s && decide (p.1 < degSeat s)
              let portKey (s : Fin (S_b b)) (p : Fin (u_seat (seatKind_b b s))) : ℕ :=
                vIdSeat s + 2 ^ B_v * p.1
              let validMatch : Prop :=
                (∀ s : Fin (S_b b), actSeat s = true → degSeat s ≤ u_seat (seatKind_b b s)) ∧
                (∀ i₁ i₂ : Fin (2 ^ b.1), actIn i₁ = true → actIn i₂ = true →
                  keyIn i₁ = keyIn i₂ → i₁ = i₂) ∧
                (∀ s₁ s₂ : Fin (S_b b),
                  ∀ (p₁ : Fin (u_seat (seatKind_b b s₁))) (p₂ : Fin (u_seat (seatKind_b b s₂))),
                  portAct s₁ p₁ = true → portAct s₂ p₂ = true →
                  portKey s₁ p₁ = portKey s₂ p₂ →
                  (⟨s₁, p₁⟩ : Σ s : Fin (S_b b), Fin (u_seat (seatKind_b b s))) = ⟨s₂, p₂⟩) ∧
                (∀ i : Fin (2 ^ b.1), actIn i = true →
                  ∃ (s : Fin (S_b b)) (p : Fin (u_seat (seatKind_b b s))),
                    portAct s p = true ∧ portKey s p = keyIn i) ∧
                (∀ (s : Fin (S_b b)) (p : Fin (u_seat (seatKind_b b s))), portAct s p = true →
                  ∃ i : Fin (2 ^ b.1), actIn i = true ∧ keyIn i = portKey s p)
              let seatBits (s : Fin (S_b b)) (p : Fin (u_seat (seatKind_b b s))) : Bool :=
                if h : portAct s p = true ∧
                    ∃ i : Fin (2 ^ b.1), actIn i = true ∧ keyIn i = portKey s p then
                  bitIn (Classical.choose h.2)
                else false
              if validMatch then
                ∏ s : Fin (S_b b), W_seat (seatKind_b b s) (seatBits s)
              else 0
            N.eval x = ∏ b : Fin (L_dy + 1), ∏ sl : Fin (N_b b), slotEval b sl) ∧
          N.size ≤
            C_dy * (M_mul + 1) * (K_max + 1) ^ 2 * (B_v + B_p + K_max + 2) *
              (P + 2 * L_dy * C_tot)) ∧
      -- Canonical per-bucket universal seat pool helper (`2^b / u_seat r` copies of each kind `r`)
      (∀ (K_seat : ℕ) (u_seat : Fin K_seat → ℕ) (_hPos : ∀ r, 1 ≤ u_seat r) (cap : ℕ),
        ∃ (S_cap : ℕ) (seatKind_cap : Fin S_cap → Fin K_seat),
          (∑ s : Fin S_cap, u_seat (seatKind_cap s)) ≤ K_seat * cap ∧
          (∀ r : Fin K_seat,
            (Finset.univ.filter fun s : Fin S_cap => seatKind_cap s = r).card = cap / u_seat r) ∧
          (∀ mult : Fin K_seat → ℕ,
            (∑ r : Fin K_seat, mult r * u_seat r) ≤ cap →
            ∀ r : Fin K_seat, mult r ≤ cap / u_seat r)) ∧
      -- =======================================================================
      -- PART 3: Global keyed active-chunk stream equivalence
      -- =======================================================================
      (∀ (N_src N_dst B_k w_pay : ℕ)
        (act_out : Fin N_src → Bool)
        (key_out : Fin N_src → Fin B_k → Bool)
        (pay_out : Fin N_src → Fin w_pay → Bool)
        (act_in : Fin N_dst → Bool)
        (key_in : Fin N_dst → Fin B_k → Bool)
        (pay_in : Fin N_dst → Fin w_pay → Bool),
        (∀ i₁ i₂ : Fin N_src, act_out i₁ = true → act_out i₂ = true →
          bitsToNat (key_out i₁) = bitsToNat (key_out i₂) → i₁ = i₂) →
        let fullOut (i : Fin N_src) (q : Fin (B_k + w_pay)) : Bool :=
          if hq : q.1 < B_k then key_out i ⟨q.1, hq⟩ else pay_out i ⟨q.1 - B_k, by omega⟩
        let fullIn (j : Fin N_dst) (q : Fin (B_k + w_pay)) : Bool :=
          if hq : q.1 < B_k then key_in j ⟨q.1, hq⟩ else pay_in j ⟨q.1 - B_k, by omega⟩
        (∃ (π : { i : Fin N_src // act_out i = true } ≃ { j : Fin N_dst // act_in j = true }),
            ∀ i, fullIn (π i).1 = fullOut i.1) ↔
        ((∀ j₁ j₂ : Fin N_dst, act_in j₁ = true → act_in j₂ = true →
            bitsToNat (key_in j₁) = bitsToNat (key_in j₂) → j₁ = j₂) ∧
          (∀ i : Fin N_src, act_out i = true →
            ∃ j : Fin N_dst, act_in j = true ∧
              bitsToNat (key_in j) = bitsToNat (key_out i) ∧ pay_in j = pay_out i) ∧
          (∀ j : Fin N_dst, act_in j = true →
            ∃ i : Fin N_src, act_out i = true ∧
              bitsToNat (key_out i) = bitsToNat (key_in j) ∧ pay_out i = pay_in j))) := by
  obtain ⟨C_arith, _, hArith⟩ := (SimpleOmega94.compression_prep).2.2.2.1
  obtain ⟨C_bs, _, _, hMatchB, hSeatB⟩ := SimpleOmega94.compression_batcher
  refine ⟨6 * C_bs + 25 * C_arith + 400, by omega, ?_, ?_, ?_, ?_⟩
  · intro P L_dy C_tot B_c B_b B_p hBc hBb hBp
    refine ⟨SimpleOmega94.DyadicRouter.dyadic_capacity_le P L_dy C_tot,
      fun w hw => SimpleOmega94.DyadicRouter.dyadic_chunks_le P L_dy C_tot w hw,
      fun charge hChg hSum => SimpleOmega94.DyadicRouter.dyadic_canonical_exists_unique P L_dy C_tot charge hChg hSum,
      fun K _ => SimpleOmega94.DyadicRouter.dyadicSlotFun_bound (K := K) C_arith C_bs
        (hArith K).2.1 (hArith K).2.2.2 (hMatchB K) P L_dy C_tot B_c B_b B_p hBc hBb hBp⟩
  · intro K _ K_seat u_seat W_seat hPos P L_dy C_tot B_v B_p M_mul hBp S_b seatKind_b hPortCap
    obtain ⟨N, hD, hE, hS⟩ := SimpleOmega94.DyadicRouter.dyadicSeatPoolNet_exists (K := K) C_bs
      (hSeatB K) K_seat u_seat W_seat hPos P L_dy C_tot B_v B_p M_mul hBp S_b seatKind_b hPortCap
    refine ⟨N, hD, hE, le_trans hS ?_⟩
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (by omega))))
  · intro K_seat u_seat hPos cap
    exact SimpleOmega94.DyadicRouter.canonicalSeatPool_exists K_seat u_seat hPos cap
  · intro N_src N_dst B_k w_pay act_out key_out pay_out act_in key_in pay_in hDist
    exact SimpleOmega94.DyadicRouter.keyed_activeBij_iff N_src N_dst B_k w_pay
      act_out key_out pay_out act_in key_in pay_in hDist


