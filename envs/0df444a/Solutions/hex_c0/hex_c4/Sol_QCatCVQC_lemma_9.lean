-- Prove2me | solution 1 for QCatCVQC.lemma_9
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:28:38.483509+00:00
-- url     : https://prove2.me/submissions/d05c1186-a52d-441e-a7da-d1a90eed7853

import Mathlib
import Definitions.hex_1d.hex_ad.Def_QCatCVQC_RealEnc_Defs

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

open QCatCVQC

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace L9Aux

variable {m : ℕ}

/-- The real `I/X/Z` span with Pauli support inside `S`. -/
def SpanOn (S : Finset (Fin m)) (M : Matrix (Bits m) (Bits m) ℂ) : Prop :=
  ∃ d : (Fin m → Pauli1) → ℝ, (∀ P, (∃ k, P k = .Y) → d P = 0) ∧
    (∀ P, (∃ k, k ∉ S ∧ P k ≠ .I) → d P = 0) ∧ M = ∑ P, ((d P : ℝ) : ℂ) • pauliMat P

lemma SpanOn.toSpan {S : Finset (Fin m)} {M : Matrix (Bits m) (Bits m) ℂ} (h : SpanOn S M) :
    InRealIXZSpan M := by
  obtain ⟨d, h1, -, h3⟩ := h
  exact ⟨d, h1, h3⟩

lemma spanOn_zero (S : Finset (Fin m)) : SpanOn S (0 : Matrix (Bits m) (Bits m) ℂ) :=
  ⟨0, fun _ _ => rfl, fun _ _ => rfl, by simp⟩

lemma spanOn_add {S : Finset (Fin m)} {A B : Matrix (Bits m) (Bits m) ℂ} (hA : SpanOn S A)
    (hB : SpanOn S B) : SpanOn S (A + B) := by
  obtain ⟨d, d1, d2, rfl⟩ := hA
  obtain ⟨e, e1, e2, rfl⟩ := hB
  refine ⟨d + e, fun P hP => by simp [d1 P hP, e1 P hP], fun P hP => by simp [d2 P hP, e2 P hP], ?_⟩
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro P _
  simp [add_smul]

lemma spanOn_smul {S : Finset (Fin m)} {A : Matrix (Bits m) (Bits m) ℂ} (c : ℝ) (hA : SpanOn S A) :
    SpanOn S ((c : ℂ) • A) := by
  obtain ⟨d, d1, d2, rfl⟩ := hA
  refine ⟨fun P => c * d P, fun P hP => by simp [d1 P hP], fun P hP => by simp [d2 P hP], ?_⟩
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro P _
  rw [smul_smul]
  push_cast
  rfl

lemma spanOn_sub {S : Finset (Fin m)} {A B : Matrix (Bits m) (Bits m) ℂ} (hA : SpanOn S A)
    (hB : SpanOn S B) : SpanOn S (A - B) := by
  have := spanOn_add hA (spanOn_smul (-1) hB)
  convert this using 1
  push_cast
  rw [neg_one_smul, sub_eq_add_neg]

lemma spanOn_mono {S S' : Finset (Fin m)} (h : S ⊆ S') {A : Matrix (Bits m) (Bits m) ℂ}
    (hA : SpanOn S A) : SpanOn S' A := by
  obtain ⟨d, d1, d2, rfl⟩ := hA
  exact ⟨d, d1, fun P ⟨k, hk, hP⟩ => d2 P ⟨k, fun hk' => hk (h hk'), hP⟩, rfl⟩

lemma spanOn_sum {S : Finset (Fin m)} {α : Type*} (s : Finset α)
    (f : α → Matrix (Bits m) (Bits m) ℂ) (hf : ∀ a ∈ s, SpanOn S (f a)) :
    SpanOn S (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using spanOn_zero S
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact spanOn_add (hf a (Finset.mem_insert_self a s))
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

lemma spanOn_pauli (S : Finset (Fin m)) (P : Fin m → Pauli1) (hY : ∀ k, P k ≠ .Y)
    (hS : ∀ k, k ∉ S → P k = .I) : SpanOn S (pauliMat P) := by
  classical
  refine ⟨fun Q => if Q = P then 1 else 0, ?_, ?_, ?_⟩
  · rintro Q ⟨k, hk⟩
    dsimp only
    rw [if_neg]
    rintro rfl
    exact hY k hk
  · rintro Q ⟨k, hkS, hk⟩
    dsimp only
    rw [if_neg]
    rintro rfl
    exact hk (hS k hkS)
  · simp

lemma pauliMat_I : pauliMat (fun _ : Fin m => Pauli1.I) = 1 := by
  ext y y'
  simp only [pauliMat, Pauli1.mat, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.prod_boole]
  simp only [Finset.mem_univ, true_implies]
  by_cases h : y = y'
  · subst h; simp
  · rw [if_neg h, if_neg]
    intro hh
    exact h (funext hh)

lemma spanOn_one (S : Finset (Fin m)) : SpanOn S (1 : Matrix (Bits m) (Bits m) ℂ) := by
  rw [← pauliMat_I]
  exact spanOn_pauli S _ (fun _ => by decide) (fun _ _ => rfl)

/-! ### Products of Pauli strings with disjoint supports -/

/-- Wire-wise merge of two Pauli strings. -/
def merge (P Q : Fin m → Pauli1) : Fin m → Pauli1 := fun k => if P k = .I then Q k else P k

lemma sum_prod_bits (f : Fin m → Bool → ℂ) :
    ∑ z : Bits m, ∏ k, f k (z k) = ∏ k, ∑ b, f k b := by
  have := Finset.prod_univ_sum (fun _ : Fin m => (Finset.univ : Finset Bool)) f
  rw [Fintype.piFinset_univ] at this
  exact this.symm

lemma pauliMat_mul_disj (P Q : Fin m → Pauli1) (h : ∀ k, P k = .I ∨ Q k = .I) :
    pauliMat P * pauliMat Q = pauliMat (merge P Q) := by
  ext y y'
  simp only [Matrix.mul_apply, pauliMat, Matrix.of_apply, merge]
  simp_rw [← Finset.prod_mul_distrib]
  rw [sum_prod_bits (fun k b => (P k).mat (y k) b * (Q k).mat b (y' k))]
  apply Finset.prod_congr rfl
  intro k _
  rcases h k with hP | hQ
  · rw [hP, if_pos rfl]
    simp [Pauli1.mat, Matrix.one_apply]
  · by_cases hP : P k = .I
    · rw [hP, if_pos rfl]
      simp [Pauli1.mat, Matrix.one_apply]
    · rw [hQ, if_neg hP]
      simp [Pauli1.mat, Matrix.one_apply]

lemma spanOn_mul {S S' : Finset (Fin m)} (hd : Disjoint S S') {A B : Matrix (Bits m) (Bits m) ℂ}
    (hA : SpanOn S A) (hB : SpanOn S' B) : SpanOn (S ∪ S') (A * B) := by
  classical
  obtain ⟨d, d1, d2, rfl⟩ := hA
  obtain ⟨e, e1, e2, rfl⟩ := hB
  have hprod : (∑ P, ((d P : ℝ) : ℂ) • pauliMat P) * (∑ Q, ((e Q : ℝ) : ℂ) • pauliMat Q) =
      ∑ PQ : (Fin m → Pauli1) × (Fin m → Pauli1),
        ((d PQ.1 * e PQ.2 : ℝ) : ℂ) • pauliMat (merge PQ.1 PQ.2) := by
    rw [Finset.sum_mul, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro P _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro Q _
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    by_cases hz : d P * e Q = 0
    · have : ((d P : ℝ) : ℂ) * ((e Q : ℝ) : ℂ) = 0 := by exact_mod_cast hz
      rw [this, hz]
      simp
    · have hdis : ∀ k, P k = .I ∨ Q k = .I := by
        intro k
        by_contra hk
        push Not at hk
        by_cases hkS : k ∈ S
        · have hk' : k ∉ S' := Finset.disjoint_left.mp hd hkS
          exact hz (by rw [e2 Q ⟨k, hk', hk.2⟩, mul_zero])
        · exact hz (by rw [d2 P ⟨k, hkS, hk.1⟩, zero_mul])
      rw [pauliMat_mul_disj P Q hdis]
      push_cast
      rfl
  refine ⟨fun R => ∑ PQ ∈ Finset.univ.filter (fun PQ : (Fin m → Pauli1) × (Fin m → Pauli1) =>
      merge PQ.1 PQ.2 = R), d PQ.1 * e PQ.2, ?_, ?_, ?_⟩
  · rintro R ⟨k, hk⟩
    apply Finset.sum_eq_zero
    intro PQ hPQ
    rw [Finset.mem_filter] at hPQ
    have := congrFun hPQ.2 k
    simp only [merge] at this
    split_ifs at this with hPI
    · rw [e1 PQ.2 ⟨k, by rw [this, hk]⟩, mul_zero]
    · rw [d1 PQ.1 ⟨k, by rw [this, hk]⟩, zero_mul]
  · rintro R ⟨k, hkS, hk⟩
    apply Finset.sum_eq_zero
    intro PQ hPQ
    rw [Finset.mem_filter] at hPQ
    have := congrFun hPQ.2 k
    simp only [merge] at this
    rw [Finset.mem_union, not_or] at hkS
    split_ifs at this with hPI
    · rw [e2 PQ.2 ⟨k, hkS.2, by rw [this]; exact hk⟩, mul_zero]
    · rw [d2 PQ.1 ⟨k, hkS.1, hPI⟩, zero_mul]
  · rw [hprod, ← Finset.sum_fiberwise Finset.univ (fun PQ : (Fin m → Pauli1) × (Fin m → Pauli1) =>
      merge PQ.1 PQ.2)]
    apply Finset.sum_congr rfl
    intro R _
    push_cast
    rw [Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro PQ hPQ
    rw [(Finset.mem_filter.mp hPQ).2]

/-! ### Hermiticity -/

lemma pauli1_herm (p : Pauli1) (a b : Bool) : star (p.mat b a) = p.mat a b := by
  cases p <;> cases a <;> cases b <;> simp [Pauli1.mat, matX, matY, matZ, Matrix.one_apply]

lemma pauliMat_herm (P : Fin m → Pauli1) : (pauliMat P)ᴴ = pauliMat P := by
  ext y y'
  simp only [Matrix.conjTranspose_apply, pauliMat, Matrix.of_apply]
  rw [Complex.star_def, map_prod]
  apply Finset.prod_congr rfl
  intro k _
  rw [← Complex.star_def, pauli1_herm]

lemma SpanOn.herm {S : Finset (Fin m)} {M : Matrix (Bits m) (Bits m) ℂ} (h : SpanOn S M) :
    Mᴴ = M := by
  obtain ⟨d, -, -, rfl⟩ := h
  rw [Matrix.conjTranspose_sum]
  apply Finset.sum_congr rfl
  intro P _
  rw [Matrix.conjTranspose_smul, pauliMat_herm]
  simp [Complex.conj_ofReal]

/-! ### Single-wire operators -/

/-- The Pauli string with `p` on wire `i` and `I` elsewhere. -/
def single (i : Fin m) (p : Pauli1) : Fin m → Pauli1 := fun k => if k = i then p else .I

lemma on1_pauli (i : Fin m) (p : Pauli1) : on1 i p.mat = pauliMat (single i p) := by
  classical
  ext y y'
  simp only [on1, pauliMat, Matrix.of_apply, single]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), if_pos rfl]
  have : ∏ k ∈ Finset.univ.erase i, (if k = i then p else Pauli1.I).mat (y k) (y' k) =
      if ∀ k, k ≠ i → y k = y' k then 1 else 0 := by
    rw [Finset.prod_congr rfl (fun k hk => by rw [if_neg (Finset.ne_of_mem_erase hk)])]
    simp only [Pauli1.mat, Matrix.one_apply]
    rw [Finset.prod_boole]
    simp [Finset.mem_erase]
  rw [this]
  split_ifs <;> simp

lemma on1_add (i : Fin m) (A B : Matrix Bool Bool ℂ) : on1 i (A + B) = on1 i A + on1 i B := by
  ext y y'
  simp only [on1, Matrix.of_apply, Matrix.add_apply]
  split_ifs <;> simp

lemma on1_smul (i : Fin m) (c : ℂ) (A : Matrix Bool Bool ℂ) : on1 i (c • A) = c • on1 i A := by
  ext y y'
  simp only [on1, Matrix.of_apply, Matrix.smul_apply]
  split_ifs <;> simp

lemma on1_herm (i : Fin m) (A : Matrix Bool Bool ℂ) : (on1 i A)ᴴ = on1 i Aᴴ := by
  ext y y'
  simp only [on1, Matrix.conjTranspose_apply, Matrix.of_apply]
  by_cases h : ∀ k, k ≠ i → y k = y' k
  · rw [if_pos h, if_pos (fun k hk => (h k hk).symm)]
  · rw [if_neg h, if_neg (fun hh => h (fun k hk => (hh k hk).symm)), star_zero]

lemma spanOn_on1 (i : Fin m) (a b c : ℝ) :
    SpanOn {i} (on1 i ((a : ℂ) • (1 : Matrix Bool Bool ℂ) + (b : ℂ) • matX + (c : ℂ) • matZ)) := by
  rw [on1_add, on1_add, on1_smul, on1_smul, on1_smul]
  have hI : on1 i (1 : Matrix Bool Bool ℂ) = pauliMat (single i .I) := on1_pauli i .I
  have hX : on1 i matX = pauliMat (single i .X) := on1_pauli i .X
  have hZ : on1 i matZ = pauliMat (single i .Z) := on1_pauli i .Z
  rw [hI, hX, hZ]
  have hs : ∀ p : Pauli1, p ≠ .Y → SpanOn {i} (pauliMat (single i p)) := by
    intro p hp
    apply spanOn_pauli
    · intro k
      unfold single
      split_ifs
      · exact hp
      · decide
    · intro k hk
      unfold single
      rw [if_neg (fun h => hk (by rw [h]; exact Finset.mem_singleton_self i))]
  exact spanOn_add (spanOn_add (spanOn_smul a (hs _ (by decide))) (spanOn_smul b (hs _ (by decide))))
    (spanOn_smul c (hs _ (by decide)))

lemma proj0_eq : proj (ket false) = ((1 / 2 : ℝ) : ℂ) • (1 : Matrix Bool Bool ℂ) +
    ((0 : ℝ) : ℂ) • matX + ((1 / 2 : ℝ) : ℂ) • matZ := by
  ext a b
  cases a <;> cases b <;> simp [proj, ket, Matrix.vecMulVec_apply, matX, matZ] <;> norm_num

lemma proj1_eq : proj (ket true) = ((1 / 2 : ℝ) : ℂ) • (1 : Matrix Bool Bool ℂ) +
    ((0 : ℝ) : ℂ) • matX + ((-1 / 2 : ℝ) : ℂ) • matZ := by
  ext a b
  cases a <;> cases b <;> simp [proj, ket, Matrix.vecMulVec_apply, matX, matZ] <;> norm_num

lemma projb_span (i : Fin m) (b : Bool) : SpanOn {i} (on1 i (proj (ket b))) := by
  cases b
  · rw [proj0_eq]; exact spanOn_on1 i _ _ _
  · rw [proj1_eq]; exact spanOn_on1 i _ _ _

lemma matX_eq : matX = ((0 : ℝ) : ℂ) • (1 : Matrix Bool Bool ℂ) + ((1 : ℝ) : ℂ) • matX +
    ((0 : ℝ) : ℂ) • matZ := by
  simp

lemma matZ_eq : matZ = ((0 : ℝ) : ℂ) • (1 : Matrix Bool Bool ℂ) + ((0 : ℝ) : ℂ) • matX +
    ((1 : ℝ) : ℂ) • matZ := by
  simp

lemma matH_eq : matH = ((0 : ℝ) : ℂ) • (1 : Matrix Bool Bool ℂ) +
    ((1 / Real.sqrt 2 : ℝ) : ℂ) • matX + ((1 / Real.sqrt 2 : ℝ) : ℂ) • matZ := by
  ext a b
  cases a <;> cases b <;> simp [matH, matX, matZ] <;> ring

lemma flip_on1 (i : Fin m) : on1 i (fun a b => if a = true ∧ b = false then 1 else 0) +
    (on1 i (fun a b => if a = true ∧ b = false then 1 else 0))ᴴ = on1 i matX := by
  ext y y'
  simp only [Matrix.add_apply, Matrix.conjTranspose_apply, on1, Matrix.of_apply]
  by_cases h : ∀ k, k ≠ i → y k = y' k
  · rw [if_pos h, if_pos (fun k hk => (h k hk).symm), if_pos h]
    generalize y i = a
    generalize y' i = b
    cases a <;> cases b <;> simp [matX]
  · rw [if_neg h, if_neg (fun hh => h (fun k hk => (hh k hk).symm)), if_neg h]
    simp

/-! ### Gates -/

lemma ctrl_span (c t : Fin m) (hct : c ≠ t) (M : Matrix Bool Bool ℂ)
    (hM : SpanOn {t} (on1 t M)) : SpanOn ({c} ∪ {t}) (ctrl c t M) := by
  unfold ctrl
  apply spanOn_add
  · exact spanOn_mono Finset.subset_union_left (projb_span c false)
  · exact spanOn_mul (Finset.disjoint_singleton.mpr hct) (projb_span c true) hM

/-! ### The Kitaev Hamiltonian -/

section Kitaev

variable (w T' : ℕ)

/-- The work wires and `anc`. -/
def Wset : Finset (Fin (w + 1 + T')) := Finset.univ.filter fun k => k.val < w + 1

/-- The clock wire `c_t` (empty when `t` is out of range). -/
def clk (t : ℕ) : Finset (Fin (w + 1 + T')) :=
  Finset.univ.filter fun k => 1 ≤ t ∧ t ≤ T' ∧ k.val = w + t

lemma clk_disj {t t' : ℕ} (h : t ≠ t') : Disjoint (clk w T' t) (clk w T' t') := by
  rw [clk, clk, Finset.disjoint_filter]
  intro k _ h1 h2
  omega

lemma clk_W_disj (t : ℕ) : Disjoint (clk w T' t) (Wset w T') := by
  rw [clk, Wset, Finset.disjoint_filter]
  intro k _ h1 h2
  omega

lemma pr_span' (t : ℕ) (b : Bool) (X : Matrix (Bits (w + 1 + T')) (Bits (w + 1 + T')) ℂ)
    (hX : X = if h : 1 ≤ t ∧ t ≤ T' then projW (clockW w T' t h) b else 1) :
    SpanOn (clk w T' t) X := by
  subst hX
  by_cases h : 1 ≤ t ∧ t ≤ T'
  · rw [dif_pos h]
    unfold projW
    apply spanOn_mono _ (projb_span _ b)
    intro k hk
    rw [Finset.mem_singleton] at hk
    subst hk
    simp [clk, clockW, h.1, h.2]
  · rw [dif_neg h]
    exact spanOn_one _

lemma bracket_span' (t : ℕ) (ht : 1 ≤ t ∧ t ≤ T')
    (G : Matrix (Bits (w + 1 + T')) (Bits (w + 1 + T')) ℂ) (hG : SpanOn (Wset w T') G)
    (X : Matrix (Bits (w + 1 + T')) (Bits (w + 1 + T')) ℂ)
    (hX : X = on1 (clockW w T' t ht) fun a b => if a = true ∧ b = false then 1 else 0) :
    SpanOn (clk w T' t ∪ Wset w T') (1 - X * G - Xᴴ * Gᴴ) := by
  subst hX
  rw [hG.herm, sub_sub, ← add_mul, flip_on1]
  apply spanOn_sub (spanOn_one _)
  apply spanOn_mul (clk_W_disj w T' t)
  · apply spanOn_mono _ (by rw [matX_eq]; exact spanOn_on1 _ _ _ _)
    intro k hk
    rw [Finset.mem_singleton] at hk
    subst hk
    simp [clk, clockW, ht.1, ht.2]
  · exact hG

lemma wire_W (j : ℕ) (hj : j < w + 1) (h : j < w + 1 + T') :
    ({⟨j, h⟩} : Finset (Fin (w + 1 + T'))) ⊆ Wset w T' := by
  intro k hk
  rw [Finset.mem_singleton] at hk
  subst hk
  simp [Wset]
  omega

end Kitaev

/-! ### The compiled gates -/

lemma gate_span (w T' : ℕ) (hm : w + 1 ≤ w + 1 + T') (g : RGate w)
    (hT : ∀ i, g ≠ .real (.T i)) (hC : ∀ c t, g = .real (.CNOT c t) → c ≠ t) :
    SpanOn (Wset w T') (g.mat hm) := by
  have hw : ∀ i : Fin w, (wireUp (Nat.le_of_succ_le hm) i).val < w + 1 := by
    intro i; simp [wireUp] <;> omega
  have hsing : ∀ (j : Fin (w + 1 + T')), j.val < w + 1 → ({j} : Finset _) ⊆ Wset w T' := by
    intro j hj k hk
    rw [Finset.mem_singleton] at hk
    subst hk
    simp [Wset]
    omega
  cases g with
  | real g =>
    cases g with
    | H i =>
      simp only [RGate.mat, CGate.mat]
      rw [matH_eq]
      exact spanOn_mono (hsing _ (hw i)) (spanOn_on1 _ _ _ _)
    | T i => exact absurd rfl (hT i)
    | X i =>
      simp only [RGate.mat, CGate.mat]
      rw [matX_eq]
      exact spanOn_mono (hsing _ (hw i)) (spanOn_on1 _ _ _ _)
    | Z i =>
      simp only [RGate.mat, CGate.mat]
      rw [matZ_eq]
      exact spanOn_mono (hsing _ (hw i)) (spanOn_on1 _ _ _ _)
    | CNOT c t =>
      simp only [RGate.mat, CGate.mat]
      have hct : c ≠ t := hC c t rfl
      have hct' : wireUp (Nat.le_of_succ_le hm) c ≠ wireUp (Nat.le_of_succ_le hm) t := by
        intro hh
        apply hct
        have := congrArg Fin.val hh
        simp [wireUp] at this
        exact Fin.ext this
      apply spanOn_mono _ (ctrl_span _ _ hct' matX (by rw [matX_eq]; exact spanOn_on1 _ _ _ _))
      exact Finset.union_subset (hsing _ (hw c)) (hsing _ (hw t))
  | cz i =>
    simp only [RGate.mat]
    have hne : wireUp (Nat.le_of_succ_le hm) i ≠ (⟨w, hm⟩ : Fin (w + 1 + T')) := by
      intro hh
      have := congrArg Fin.val hh
      simp [wireUp] at this
      omega
    apply spanOn_mono _ (ctrl_span _ _ hne matZ (by rw [matZ_eq]; exact spanOn_on1 _ _ _ _))
    exact Finset.union_subset (hsing _ (hw i)) (hsing _ (by simp))
  | ch i =>
    simp only [RGate.mat]
    have hne : wireUp (Nat.le_of_succ_le hm) i ≠ (⟨w, hm⟩ : Fin (w + 1 + T')) := by
      intro hh
      have := congrArg Fin.val hh
      simp [wireUp] at this
      omega
    apply spanOn_mono _ (ctrl_span _ _ hne matH (by rw [matH_eq]; exact spanOn_on1 _ _ _ _))
    exact Finset.union_subset (hsing _ (hw i)) (hsing _ (by simp))

lemma compileC_good {w : ℕ} (gs : List (CGate w)) (hgs : ∀ g ∈ gs, g.Valid) (g : RGate w)
    (hg : g ∈ compileC gs) :
    (∀ i, g ≠ .real (.T i)) ∧ (∀ c t, g = .real (.CNOT c t) → c ≠ t) := by
  unfold compileC at hg
  rw [List.mem_flatMap] at hg
  obtain ⟨g₀, hg₀, hmem⟩ := hg
  have hv := hgs g₀ hg₀
  cases g₀ with
  | T i =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;> exact ⟨fun _ h => (by cases h), fun _ _ h => (by cases h)⟩
  | H i =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    subst hmem
    exact ⟨fun _ h => (by cases h), fun _ _ h => (by cases h)⟩
  | X i =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    subst hmem
    exact ⟨fun _ h => (by cases h), fun _ _ h => (by cases h)⟩
  | Z i =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    subst hmem
    exact ⟨fun _ h => (by cases h), fun _ _ h => (by cases h)⟩
  | CNOT c t =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    subst hmem
    refine ⟨fun _ h => (by cases h), fun c' t' h => ?_⟩
    cases h
    exact hv

end L9Aux

open L9Aux in
/-- **Lemma 9 (X/Z-only Kitaev Hamiltonian)** (arXiv:2602.09282v2, p. 72, PDF 75). The unary-clock
Kitaev Hamiltonian `H_{\tilde V}` of the compiled circuit is a real linear combination of tensor products
of Pauli `I`, `X` and `Z` operators. -/
theorem solution (n k : ℕ) (gs : List (CGate (n + k))) (hgs : ∀ g ∈ gs, g.Valid) (h0 : 0 < n + k) :
    InRealIXZSpan (kitaevH n (n + k) (compileC gs) (Nat.le_add_right n k) h0) := by
  have hgood : ∀ (hm : n + k + 1 ≤ n + k + 1 + (compileC gs).length) (t : ℕ),
      SpanOn (Wset (n + k) (compileC gs).length)
        (RGate.mat hm ((compileC gs).getD (t - 1) (RGate.real (CGate.X ⟨0, h0⟩)))) := by
    intro hm t
    rcases lt_or_ge (t - 1) (compileC gs).length with hlt | hge
    · rw [List.getD_eq_getElem _ _ hlt]
      obtain ⟨hT, hC⟩ := compileC_good gs hgs _ (List.getElem_mem hlt)
      exact gate_span _ _ hm _ hT hC
    · rw [List.getD_eq_default _ _ hge]
      apply gate_span _ _ hm
      · intro i h; cases h
      · intro c t h; cases h
  apply SpanOn.toSpan (S := Finset.univ)
  unfold kitaevH
  dsimp only
  refine spanOn_add (spanOn_add (spanOn_add ?_ ?_) ?_) ?_
  · -- `H_clock`
    apply spanOn_sum
    intro t _
    exact spanOn_mono (Finset.subset_univ _)
      (spanOn_mul (clk_disj (n + k) (compileC gs).length (t := t) (t' := t + 1) (by omega))
        (pr_span' _ _ t false _ (by split_ifs <;> rfl))
        (pr_span' _ _ (t + 1) true _ (by split_ifs <;> rfl)))
  · -- `H_in`
    apply spanOn_sum
    intro j hj
    rw [Finset.mem_Ico] at hj
    apply spanOn_mono (Finset.subset_univ _)
    apply spanOn_mul (clk_W_disj (n + k) (compileC gs).length 1).symm
    · split_ifs with h
      · unfold projW
        exact spanOn_mono (wire_W _ _ j (by omega) h) (projb_span _ true)
      · exact spanOn_zero _
    · exact pr_span' _ _ 1 false _ (by split_ifs <;> rfl)
  · -- `H_out`
    apply spanOn_mono (Finset.subset_univ _)
    apply spanOn_mul (clk_W_disj (n + k) (compileC gs).length (compileC gs).length).symm
    · unfold projW
      exact spanOn_mono (wire_W _ _ 0 (by omega) _) (projb_span _ false)
    · exact pr_span' _ _ (compileC gs).length true _ (by split_ifs <;> rfl)
  · -- `H_prop`
    apply spanOn_sum
    intro t ht
    rw [Finset.mem_Icc] at ht
    have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hhalf]
    apply spanOn_mono (Finset.subset_univ
      ((clk (n + k) (compileC gs).length (t - 1) ∪ clk (n + k) (compileC gs).length (t + 1)) ∪
        (clk (n + k) (compileC gs).length t ∪ Wset (n + k) (compileC gs).length)))
    apply spanOn_smul
    have hdisj : Disjoint (clk (n + k) (compileC gs).length (t - 1) ∪
        clk (n + k) (compileC gs).length (t + 1))
        (clk (n + k) (compileC gs).length t ∪ Wset (n + k) (compileC gs).length) :=
      Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_right.mpr ⟨clk_disj _ _ (by omega), clk_W_disj _ _ _⟩,
          Finset.disjoint_union_right.mpr ⟨clk_disj _ _ (by omega), clk_W_disj _ _ _⟩⟩
    apply spanOn_mul hdisj
    · apply spanOn_mul (clk_disj (n + k) (compileC gs).length (t := t - 1) (t' := t + 1) (by omega))
      · by_cases h2 : t ≥ 2
        · rw [if_pos h2]
          exact pr_span' _ _ (t - 1) true _ (by split_ifs <;> rfl)
        · rw [if_neg h2]
          exact spanOn_one _
      · by_cases h3 : t < (compileC gs).length
        · rw [if_pos h3]
          exact pr_span' _ _ (t + 1) false _ (by split_ifs <;> rfl)
        · rw [if_neg h3]
          exact spanOn_one _
    · exact bracket_span' _ _ t ⟨ht.1, ht.2⟩ _ (hgood _ t) _
        (by split_ifs with h <;> first | rfl | exact absurd ⟨ht.1, ht.2⟩ h)
