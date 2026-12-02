-- Prove2me | solution 1 for QuantumKtSoI.lemma_4_6
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-01T15:05:11.652472+00:00
-- url     : https://prove2.me/submissions/ac546290-6f62-4dc0-9cce-48d25e1de9f4

import Mathlib
import Definitions.hex_1f.hex_f1.Def_QuantumKtSoI_qKt

open Classical
open QuantumKtSoI

namespace QuantumKtSoI_Lemma46_Aux

/-! ### Part 1: Uniqueness of high-probability output (requires only `GateInj`) -/

def GateInj (M : Machine) : Prop :=
  ∀ p, M.IsGateState p → Function.Injective (M.gtapes p)

section NormPreservation

variable {M : Machine}

noncomputable def inner (u v : M.Config →₀ ℂ) : ℂ :=
  u.sum fun C a => star a * v C

lemma inner_single_left (C : M.Config) (a : ℂ) (v : M.Config →₀ ℂ) :
    inner (Finsupp.single C a) v = star a * v C := by
  unfold inner
  exact Finsupp.sum_single_index (by simp)

lemma inner_single_single (C₁ C₂ : M.Config) (a b : ℂ) :
    inner (Finsupp.single C₁ a) (Finsupp.single C₂ b) =
      if C₁ = C₂ then star a * b else 0 := by
  by_cases h : C₁ = C₂
  · subst h; simp [inner_single_left]
  · simp [inner_single_left, h]

lemma inner_zero_left (v : M.Config →₀ ℂ) : inner (0 : M.Config →₀ ℂ) v = 0 := by
  simp [inner]

lemma inner_zero_right (u : M.Config →₀ ℂ) : inner u (0 : M.Config →₀ ℂ) = 0 := by
  simp [inner]

lemma inner_add_left (u₁ u₂ v : M.Config →₀ ℂ) :
    inner (u₁ + u₂) v = inner u₁ v + inner u₂ v := by
  unfold inner
  exact Finsupp.sum_add_index' (by simp) (by intros; simp [add_mul])

lemma inner_add_right (u v₁ v₂ : M.Config →₀ ℂ) :
    inner u (v₁ + v₂) = inner u v₁ + inner u v₂ := by
  unfold inner Finsupp.sum
  simp [mul_add, Finset.sum_add_distrib]

lemma inner_smul_left (a : ℂ) (u v : M.Config →₀ ℂ) :
    inner (a • u) v = star a * inner u v := by
  unfold inner
  rw [Finsupp.sum_of_support_subset (a • u) Finsupp.support_smul _ (by simp)]
  simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, star_mul', mul_assoc, ← Finset.mul_sum]
  rfl

lemma inner_smul_right (b : ℂ) (u v : M.Config →₀ ℂ) :
    inner u (b • v) = b * inner u v := by
  unfold inner Finsupp.sum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun C _ => ?_
  simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

lemma inner_sum_left {ι : Type*} (s : Finset ι) (f : ι → M.Config →₀ ℂ) (v : M.Config →₀ ℂ) :
    inner (∑ i ∈ s, f i) v = ∑ i ∈ s, inner (f i) v := by
  induction s using Finset.induction_on with
  | empty => simp [inner_zero_left]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, inner_add_left, ih, Finset.sum_insert ha]

lemma inner_sum_right {ι : Type*} (u : M.Config →₀ ℂ) (s : Finset ι) (f : ι → M.Config →₀ ℂ) :
    inner u (∑ i ∈ s, f i) = ∑ i ∈ s, inner u (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [inner_zero_right]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, inner_add_right, ih, Finset.sum_insert ha]

lemma inner_self_eq_sqNorm (v : M.Config →₀ ℂ) :
    inner v v = (M.sqNorm v : ℂ) := by
  unfold inner Machine.sqNorm Finsupp.sum
  push_cast
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [show star (v C) * v C = (Complex.normSq (v C) : ℂ) by
    simpa [RCLike.star_def, mul_comm] using (Complex.mul_conj (v C))]
  rw [Complex.normSq_eq_norm_sq]
  push_cast
  rfl

lemma sqNorm_step_of_orthonormal (v : M.Config →₀ ℂ)
    (horth : ∀ C₁ ∈ v.support, ∀ C₂ ∈ v.support,
      inner C₁.stepBasis C₂.stepBasis = if C₁ = C₂ then 1 else 0) :
    M.sqNorm (M.step v) = M.sqNorm v := by
  apply Complex.ofReal_injective
  rw [← inner_self_eq_sqNorm, ← inner_self_eq_sqNorm]
  have hstep : M.step v = ∑ C ∈ v.support, v C • C.stepBasis := by
    simp [Machine.step, Finsupp.linearCombination_apply, Finsupp.sum]
  rw [hstep, inner_sum_left]
  calc
    ∑ C₁ ∈ v.support, inner (v C₁ • C₁.stepBasis) (∑ C₂ ∈ v.support, v C₂ • C₂.stepBasis)
        = ∑ C₁ ∈ v.support, ∑ C₂ ∈ v.support,
            star (v C₁) * (v C₂ * inner C₁.stepBasis C₂.stepBasis) := by
          refine Finset.sum_congr rfl fun C₁ _ => ?_
          rw [inner_smul_left, inner_sum_right, Finset.mul_sum]
          refine Finset.sum_congr rfl fun C₂ _ => ?_
          rw [inner_smul_right]
    _ = ∑ C₁ ∈ v.support, ∑ C₂ ∈ v.support,
          if C₁ = C₂ then star (v C₁) * v C₂ else 0 := by
          refine Finset.sum_congr rfl fun C₁ h₁ => Finset.sum_congr rfl fun C₂ h₂ => ?_
          rw [horth C₁ h₁ C₂ h₂]
          split_ifs <;> simp
    _ = ∑ C₁ ∈ v.support, star (v C₁) * v C₁ := by
          refine Finset.sum_congr rfl fun C₁ h₁ => ?_
          rw [Finset.sum_ite_eq v.support C₁]
          simp [h₁]
    _ = inner v v := rfl

private lemma sum_perm_orthonormal {α : Type*} [Fintype α] [DecidableEq α]
    (perm : α → α) (hperm : Function.Injective perm)
    (amp : α → α → ℂ) (hamp : ∀ o i, amp o i = if o = perm i then 1 else 0)
    (b₁ b₂ : α) :
    ∑ o : α, star (amp o b₁) * amp o b₂ = if b₁ = b₂ then 1 else 0 := by
  have h1 : ∀ o : α, star (amp o b₁) * amp o b₂ =
      if o = perm b₁ then (if perm b₁ = perm b₂ then 1 else 0) else 0 := by
    intro o
    rw [hamp o b₁, hamp o b₂]
    split_ifs <;> simp_all
  simp_rw [h1]
  simp [hperm.eq_iff]

lemma gate_amp_orthonormal (g : Gate) (b₁ b₂ : Fin g.arity → Bool) :
    ∑ ζ' : Fin g.arity → Bool, star (g.amp ζ' b₁) * g.amp ζ' b₂ =
      if b₁ = b₂ then 1 else 0 := by
  cases g with
  | H =>
      have hsq : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by
        rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      have hmul : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (1 / 2 : ℂ) := by
        rw [← sq, hsq]
      have huniv : (Finset.univ : Finset (Fin Gate.H.arity → Bool)) =
          {fun _ => false, fun _ => true} := by
        ext f
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        cases hf : f ⟨0, by decide⟩
        · left; ext i; fin_cases i; exact hf
        · right; ext i; fin_cases i; exact hf
      have hne_ft : (fun _ : Fin Gate.H.arity => false) ≠ (fun _ => true) := by
        intro h; have := congr_fun h ⟨0, by decide⟩; simp at this
      rw [Finset.sum_congr huniv (fun _ _ => rfl), Finset.sum_pair hne_ft]
      have heq : (b₁ = b₂) ↔ (b₁ ⟨0, by decide⟩ = b₂ ⟨0, by decide⟩) := by
        constructor
        · intro h; rw [h]
        · intro h; ext i; fin_cases i; exact h
      rw [show (if b₁ = b₂ then (1 : ℂ) else 0) =
          (if b₁ ⟨0, by decide⟩ = b₂ ⟨0, by decide⟩ then 1 else 0) by simp [heq]]
      cases hb1 : b₁ ⟨0, by decide⟩ <;> cases hb2 : b₂ ⟨0, by decide⟩ <;>
        simp [Gate.amp, hb1, hb2, hmul] <;> norm_num
  | X =>
      let perm : (Fin Gate.X.arity → Bool) → (Fin Gate.X.arity → Bool) :=
        fun i _ => !(i ⟨0, by decide⟩)
      have hperm : Function.Injective perm := by
        intro i₁ i₂ h; ext k; fin_cases k
        simpa [perm] using congr_fun h ⟨0, by decide⟩
      have hamp : ∀ o i, Gate.X.amp o i = if o = perm i then 1 else 0 := by
        intro o i
        have hiff : o ⟨0, by decide⟩ = !(i ⟨0, by decide⟩) ↔ o = perm i := by
          constructor
          · intro h; ext k; fin_cases k; exact h
          · intro h; exact congr_fun h ⟨0, by decide⟩
        simp [Gate.amp, hiff]
      simpa using sum_perm_orthonormal perm hperm Gate.X.amp hamp b₁ b₂
  | CNOT =>
      let perm : (Fin Gate.CNOT.arity → Bool) → (Fin Gate.CNOT.arity → Bool) :=
        fun i k => if k.val = 0 then i ⟨0, by decide⟩ else xor (i ⟨0, by decide⟩) (i ⟨1, by decide⟩)
      have hperm : Function.Injective perm := by
        intro i₁ i₂ h
        have h0 : i₁ ⟨0, by decide⟩ = i₂ ⟨0, by decide⟩ := congr_fun h ⟨0, by decide⟩
        have h1 : xor (i₁ ⟨0, by decide⟩) (i₁ ⟨1, by decide⟩) =
            xor (i₂ ⟨0, by decide⟩) (i₂ ⟨1, by decide⟩) := congr_fun h ⟨1, by decide⟩
        rw [h0] at h1
        have h1' : i₁ ⟨1, by decide⟩ = i₂ ⟨1, by decide⟩ := by
          cases a : i₂ ⟨0, by decide⟩ <;> cases b : i₁ ⟨1, by decide⟩ <;>
            cases c : i₂ ⟨1, by decide⟩ <;> simp_all
        ext k; fin_cases k <;> assumption
      have hamp : ∀ o i, Gate.CNOT.amp o i = if o = perm i then 1 else 0 := by
        intro o i
        have hiff : (o ⟨0, by decide⟩ = i ⟨0, by decide⟩ ∧
            o ⟨1, by decide⟩ = xor (i ⟨0, by decide⟩) (i ⟨1, by decide⟩)) ↔ o = perm i := by
          constructor
          · rintro ⟨h0, h1⟩; ext k; fin_cases k <;> simpa [perm]
          · intro h; exact ⟨congr_fun h ⟨0, by decide⟩, congr_fun h ⟨1, by decide⟩⟩
        simp [Gate.amp, hiff]
      simpa using sum_perm_orthonormal perm hperm Gate.CNOT.amp hamp b₁ b₂
  | SWAP =>
      let perm : (Fin Gate.SWAP.arity → Bool) → (Fin Gate.SWAP.arity → Bool) :=
        fun i k => if k.val = 0 then i ⟨1, by decide⟩ else i ⟨0, by decide⟩
      have hperm : Function.Injective perm := by
        intro i₁ i₂ h
        have h0 : i₁ ⟨1, by decide⟩ = i₂ ⟨1, by decide⟩ := congr_fun h ⟨0, by decide⟩
        have h1 : i₁ ⟨0, by decide⟩ = i₂ ⟨0, by decide⟩ := congr_fun h ⟨1, by decide⟩
        ext k; fin_cases k <;> assumption
      have hamp : ∀ o i, Gate.SWAP.amp o i = if o = perm i then 1 else 0 := by
        intro o i
        have hiff : (o ⟨0, by decide⟩ = i ⟨1, by decide⟩ ∧
            o ⟨1, by decide⟩ = i ⟨0, by decide⟩) ↔ o = perm i := by
          constructor
          · rintro ⟨h0, h1⟩; ext k; fin_cases k <;> simpa [perm]
          · intro h; exact ⟨congr_fun h ⟨0, by decide⟩, congr_fun h ⟨1, by decide⟩⟩
        simp [Gate.amp, hiff]
      simpa using sum_perm_orthonormal perm hperm Gate.SWAP.amp hamp b₁ b₂
  | Toff =>
      let perm : (Fin Gate.Toff.arity → Bool) → (Fin Gate.Toff.arity → Bool) :=
        fun i k =>
          if k.val = 0 then i ⟨0, by decide⟩
          else if k.val = 1 then i ⟨1, by decide⟩
          else xor (i ⟨2, by decide⟩) (i ⟨0, by decide⟩ && i ⟨1, by decide⟩)
      have hperm : Function.Injective perm := by
        intro i₁ i₂ h
        have h0 : i₁ ⟨0, by decide⟩ = i₂ ⟨0, by decide⟩ := congr_fun h ⟨0, by decide⟩
        have h1 : i₁ ⟨1, by decide⟩ = i₂ ⟨1, by decide⟩ := congr_fun h ⟨1, by decide⟩
        have h2 : xor (i₁ ⟨2, by decide⟩) (i₁ ⟨0, by decide⟩ && i₁ ⟨1, by decide⟩) =
            xor (i₂ ⟨2, by decide⟩) (i₂ ⟨0, by decide⟩ && i₂ ⟨1, by decide⟩) := congr_fun h ⟨2, by decide⟩
        rw [h0, h1] at h2
        have h2' : i₁ ⟨2, by decide⟩ = i₂ ⟨2, by decide⟩ := by
          cases a : (i₂ ⟨0, by decide⟩ && i₂ ⟨1, by decide⟩) <;>
            cases b : i₁ ⟨2, by decide⟩ <;> cases c : i₂ ⟨2, by decide⟩ <;> simp_all
        ext k; fin_cases k <;> assumption
      have hamp : ∀ o i, Gate.Toff.amp o i = if o = perm i then 1 else 0 := by
        intro o i
        have hiff : (o ⟨0, by decide⟩ = i ⟨0, by decide⟩ ∧
            o ⟨1, by decide⟩ = i ⟨1, by decide⟩ ∧
            o ⟨2, by decide⟩ = xor (i ⟨2, by decide⟩) (i ⟨0, by decide⟩ && i ⟨1, by decide⟩)) ↔
            o = perm i := by
          constructor
          · rintro ⟨h0, h1, h2⟩; ext k; fin_cases k <;> simpa [perm]
          · intro h
            exact ⟨congr_fun h ⟨0, by decide⟩, congr_fun h ⟨1, by decide⟩,
              congr_fun h ⟨2, by decide⟩⟩
        simp [Gate.amp, hiff]
      simpa using sum_perm_orthonormal perm hperm Gate.Toff.amp hamp b₁ b₂

private lemma foldl_writeBits_ne_tape (C : M.Config) {a : ℕ} (tp : Fin a → M.T)
    (ζ' : Fin a → Bool) (l : List (Fin a)) (acc : M.T → ℤ → Sym) (t : M.T) (z : ℤ)
    (ht : ∀ i ∈ l, tp i ≠ t) :
    (l.foldl
      (fun acc i => Function.update acc (tp i) (Function.update (acc (tp i)) (C.head (tp i))
        (Sym.ofBit (ζ' i)))) acc) t z = acc t z := by
  induction l generalizing acc with
  | nil => rfl
  | cons j l' ih =>
      simp only [List.foldl_cons]
      rw [ih _ (fun i hi => ht i (List.mem_cons_of_mem j hi))]
      have hne : t ≠ tp j := (ht j (List.mem_cons_self ..)).symm
      simp [Function.update, hne]

private lemma foldl_writeBits_at (C : M.Config) {a : ℕ} (tp : Fin a → M.T)
    (htp : Function.Injective tp) (ζ' : Fin a → Bool) (l : List (Fin a)) (hl : l.Nodup)
    (acc : M.T → ℤ → Sym) (i : Fin a) (hi : i ∈ l) :
    (l.foldl
      (fun acc i => Function.update acc (tp i) (Function.update (acc (tp i)) (C.head (tp i))
        (Sym.ofBit (ζ' i)))) acc) (tp i) (C.head (tp i)) = Sym.ofBit (ζ' i) := by
  induction l generalizing acc with
  | nil => cases hi
  | cons j l' ih =>
      rw [List.nodup_cons] at hl
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hi with rfl | hi'
      · rw [foldl_writeBits_ne_tape C tp ζ' l' _ (tp i) (C.head (tp i))
            (fun k hk h => hl.1 (htp h ▸ hk))]
        simp [Function.update]
      · exact ih hl.2 _ hi'

private lemma foldl_writeBits_ne_head (C : M.Config) {a : ℕ} (tp : Fin a → M.T)
    (ζ' : Fin a → Bool) (l : List (Fin a)) (acc : M.T → ℤ → Sym) (t : M.T) (z : ℤ)
    (hz : ∀ i ∈ l, tp i = t → z ≠ C.head (tp i)) :
    (l.foldl
      (fun acc i => Function.update acc (tp i) (Function.update (acc (tp i)) (C.head (tp i))
        (Sym.ofBit (ζ' i)))) acc) t z = acc t z := by
  induction l generalizing acc with
  | nil => rfl
  | cons j l' ih =>
      simp only [List.foldl_cons]
      rw [ih _ (fun i hi => hz i (List.mem_cons_of_mem j hi))]
      by_cases hjt : tp j = t
      · subst hjt
        have hne : z ≠ C.head (tp j) := hz j (List.mem_cons_self ..) rfl
        simp [Function.update, hne]
      · have hne : t ≠ tp j := Ne.symm hjt
        simp [Function.update, hne]

lemma writeBits_at (C : M.Config) {a : ℕ} (tp : Fin a → M.T) (htp : Function.Injective tp)
    (ζ' : Fin a → Bool) (i : Fin a) :
    C.writeBits tp ζ' (tp i) (C.head (tp i)) = Sym.ofBit (ζ' i) :=
  foldl_writeBits_at C tp htp ζ' (List.finRange a) (List.nodup_finRange a) C.cont i
    (List.mem_finRange i)

lemma writeBits_ne_cell (C : M.Config) {a : ℕ} (tp : Fin a → M.T) (ζ' : Fin a → Bool)
    (t : M.T) (z : ℤ) (h : ∀ i, tp i = t → z ≠ C.head (tp i)) :
    C.writeBits tp ζ' t z = C.cont t z :=
  foldl_writeBits_ne_head C tp ζ' (List.finRange a) C.cont t z (fun i _ => h i)

lemma sym_ofBit_inj : Function.Injective Sym.ofBit := by
  intro b₁ b₂ h; cases b₁ <;> cases b₂ <;> simp [Sym.ofBit] at h ⊢

lemma writeBits_inj (C : M.Config) {a : ℕ} (tp : Fin a → M.T) (htp : Function.Injective tp) :
    Function.Injective (C.writeBits tp) := by
  intro ζ₁ ζ₂ h; funext i
  have hi := congr_fun (congr_fun h (tp i)) (C.head (tp i))
  rw [writeBits_at C tp htp ζ₁ i, writeBits_at C tp htp ζ₂ i] at hi
  exact sym_ofBit_inj hi

lemma record_fn_iff (C : M.Config) (p : M.Q) :
    C.record = Machine.Record.fn p ↔ M.isFinal C.state = true ∧ C.state = p := by
  unfold Machine.Config.record; split_ifs with h1 <;> simp [h1]

lemma record_gt_iff (C : M.Config) (p : M.Q) :
    C.record = Machine.Record.gt p ↔
      M.isFinal C.state = false ∧ M.isGate C.state = true ∧ C.state = p := by
  unfold Machine.Config.record; split_ifs <;> simp_all

lemma record_cl_iff (C : M.Config) (p : M.Q) (σ : M.T → Sym) :
    C.record = Machine.Record.cl p σ ↔
      M.isFinal C.state = false ∧ M.isGate C.state = false ∧
        C.state = p ∧ M.mask p C.scanned = σ := by
  unfold Machine.Config.record
  split_ifs with h1 h2
  · simp [h1]
  · simp [h1, h2]
  · constructor
    · intro h; injection h with hp hσ; subst hp; exact ⟨by simp [h1], by simp [h2], rfl, hσ⟩
    · rintro ⟨_, _, rfl, hσ⟩; exact congrArg (Machine.Record.cl C.state) hσ

lemma classicalNext_inj_on_record (p : M.Q) (σ : M.T → Sym) (C₁ C₂ : M.Config)
    (h₁ : C₁.record = Machine.Record.cl p σ) (h₂ : C₂.record = Machine.Record.cl p σ)
    (heq : C₁.classicalNext = C₂.classicalNext) : C₁ = C₂ := by
  rcases (record_cl_iff C₁ p σ).mp h₁ with ⟨_, _, hs₁, hm₁⟩
  rcases (record_cl_iff C₂ p σ).mp h₂ with ⟨_, _, hs₂, hm₂⟩
  have hhead : C₁.head = C₂.head := by
    funext t
    have ht := congr_fun (congrArg Machine.Config.head heq) t
    simp only [Machine.Config.classicalNext, hs₁, hs₂, hm₁, hm₂] at ht
    omega
  have hcont : C₁.cont = C₂.cont := by
    funext t z
    have htz := congr_fun (congr_fun (congrArg Machine.Config.cont heq) t) z
    simp only [Machine.Config.classicalNext, hs₁, hs₂, hm₁, hm₂] at htz
    by_cases hact : t ∈ M.act p
    · simp only [hact, ↓reduceIte, hhead] at htz
      by_cases hz : z = C₂.head t
      · subst hz
        have hsc₁ : C₁.scanned t = σ t := by
          simpa [Machine.mask, hact] using congr_fun hm₁ t
        have hsc₂ : C₂.scanned t = σ t := by
          simpa [Machine.mask, hact] using congr_fun hm₂ t
        calc
          C₁.cont t (C₂.head t) = C₁.cont t (C₁.head t) := by rw [hhead]
          _ = C₁.scanned t := rfl
          _ = σ t := hsc₁
          _ = C₂.scanned t := hsc₂.symm
          _ = C₂.cont t (C₂.head t) := rfl
      · simpa [Function.update, hz] using htz
    · simpa [hact] using htz
  cases C₁; cases C₂
  simp only at hs₁ hs₂ hhead hcont
  subst hs₁; subst hs₂; subst hhead; subst hcont; rfl

lemma stepBasis_orthonormal_on_record (hM : GateInj M) (r : M.Record)
    (C₁ C₂ : M.Config) (h₁ : C₁.record = r) (h₂ : C₂.record = r) :
    inner C₁.stepBasis C₂.stepBasis = if C₁ = C₂ then 1 else 0 := by
  cases r with
  | fn p =>
      rcases (record_fn_iff C₁ p).mp h₁ with ⟨hf₁, _⟩
      rcases (record_fn_iff C₂ p).mp h₂ with ⟨hf₂, _⟩
      simp [Machine.Config.stepBasis, hf₁, hf₂, inner_single_single]
  | cl p σ =>
      rcases (record_cl_iff C₁ p σ).mp h₁ with ⟨hf₁, hg₁, _, _⟩
      rcases (record_cl_iff C₂ p σ).mp h₂ with ⟨hf₂, hg₂, _, _⟩
      simp only [Machine.Config.stepBasis, hf₁, hg₁, hf₂, hg₂, Bool.false_eq_true, ↓reduceIte,
        inner_single_single]
      have hiff : C₁.classicalNext = C₂.classicalNext ↔ C₁ = C₂ :=
        ⟨classicalNext_inj_on_record p σ C₁ C₂ h₁ h₂, fun h => by rw [h]⟩
      simp [hiff]
  | gt p =>
      rcases (record_gt_iff C₁ p).mp h₁ with ⟨hf₁, hg₁, hs₁⟩
      rcases (record_gt_iff C₂ p).mp h₂ with ⟨hf₂, hg₂, hs₂⟩
      have htp : Function.Injective (M.gtapes p) := hM p ⟨hs₁ ▸ hf₁, hs₁ ▸ hg₁⟩
      simp only [Machine.Config.stepBasis, hf₁, hg₁, hf₂, hg₂, Bool.false_eq_true, ↓reduceIte]
      dsimp only [Machine.Config.gateImage]
      rw [hs₁, hs₂]
      set tp := M.gtapes p
      let g := M.gate p
      let mv : M.Config → (M.T → ℤ → Sym) → M.Config := fun C c =>
        { state := M.gnext p, cont := c, head := fun t => C.head t + (M.gmove p t).toInt }
      have hmv_head : ∀ C₁' C₂' c₁ c₂, mv C₁' c₁ = mv C₂' c₂ → C₁'.head = C₂'.head := by
        intro C₁' C₂' c₁ c₂ h; funext t
        have ht := congr_fun (congrArg Machine.Config.head h) t
        simp only [mv] at ht; omega
      have hmv_cont : ∀ C₁' C₂' c₁ c₂, mv C₁' c₁ = mv C₂' c₂ → c₁ = c₂ :=
        fun _ _ _ _ h => congrArg Machine.Config.cont h
      by_cases hb₁ : ∀ i : Fin (M.gate p).arity, C₁.scanned (tp i) = Sym.b0 ∨ C₁.scanned (tp i) = Sym.b1
      · by_cases hb₂ : ∀ i : Fin (M.gate p).arity, C₂.scanned (tp i) = Sym.b0 ∨ C₂.scanned (tp i) = Sym.b1
        · rw [if_pos hb₁, if_pos hb₂, inner_sum_left]
          have hterm : ∀ ζ₁ : Fin g.arity → Bool,
              inner (Finsupp.single (mv C₁ (C₁.writeBits tp ζ₁))
                  (g.amp ζ₁ fun i => decide (C₁.scanned (tp i) = Sym.b1)))
                (∑ ζ₂ : Fin g.arity → Bool,
                  Finsupp.single (mv C₂ (C₂.writeBits tp ζ₂))
                    (g.amp ζ₂ fun i => decide (C₂.scanned (tp i) = Sym.b1))) =
              ∑ ζ₂ : Fin g.arity → Bool,
                if mv C₁ (C₁.writeBits tp ζ₁) = mv C₂ (C₂.writeBits tp ζ₂) then
                  star (g.amp ζ₁ fun i => decide (C₁.scanned (tp i) = Sym.b1)) *
                    g.amp ζ₂ fun i => decide (C₂.scanned (tp i) = Sym.b1)
                else 0 := by
            intro ζ₁; rw [inner_sum_right]
            refine Finset.sum_congr rfl fun ζ₂ _ => ?_
            rw [inner_single_single]
          change (∑ ζ₁ : Fin g.arity → Bool,
              inner (Finsupp.single (mv C₁ (C₁.writeBits tp ζ₁))
                  (g.amp ζ₁ fun i => decide (C₁.scanned (tp i) = Sym.b1)))
                (∑ ζ₂ : Fin g.arity → Bool,
                  Finsupp.single (mv C₂ (C₂.writeBits tp ζ₂))
                    (g.amp ζ₂ fun i => decide (C₂.scanned (tp i) = Sym.b1)))) = _
          simp_rw [hterm]
          by_cases hagree : C₁.head = C₂.head ∧
              ∀ t z, (∀ i, tp i = t → z ≠ C₁.head (tp i)) → C₁.cont t z = C₂.cont t z
          · rcases hagree with ⟨hhead, hoff⟩
            have hwb_eq : ∀ ζ : Fin g.arity → Bool, C₁.writeBits tp ζ = C₂.writeBits tp ζ := by
              intro ζ; funext t z
              by_cases hex : ∃ i, tp i = t ∧ z = C₁.head (tp i)
              · rcases hex with ⟨i, rfl, rfl⟩
                rw [writeBits_at C₁ tp htp ζ i, hhead, writeBits_at C₂ tp htp ζ i]
              · push Not at hex
                rw [writeBits_ne_cell C₁ tp ζ t z hex,
                    writeBits_ne_cell C₂ tp ζ t z (fun i hi => by rw [← hhead]; exact hex i hi)]
                exact hoff t z hex
            have hmv_iff : ∀ ζ₁ ζ₂, mv C₁ (C₁.writeBits tp ζ₁) = mv C₂ (C₂.writeBits tp ζ₂) ↔
                ζ₁ = ζ₂ := by
              intro ζ₁ ζ₂; constructor
              · intro h
                have hc : C₁.writeBits tp ζ₁ = C₂.writeBits tp ζ₂ := hmv_cont C₁ C₂ _ _ h
                rw [← hwb_eq ζ₂] at hc
                exact writeBits_inj C₁ tp htp hc
              · rintro rfl; simp [mv, hhead, hwb_eq]
            simp only [hmv_iff, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
            rw [gate_amp_orthonormal]
            have hbit_iff : (fun i => decide (C₁.scanned (tp i) = Sym.b1)) =
                (fun i => decide (C₂.scanned (tp i) = Sym.b1)) ↔ C₁ = C₂ := by
              constructor
              · intro hb
                have hcont : C₁.cont = C₂.cont := by
                  funext t z
                  by_cases hex : ∃ i, tp i = t ∧ z = C₁.head (tp i)
                  · rcases hex with ⟨i, rfl, rfl⟩
                    have hbi := congr_fun hb i
                    have hsc₁ : C₁.cont (tp i) (C₁.head (tp i)) = C₁.scanned (tp i) := rfl
                    have hsc₂ : C₂.cont (tp i) (C₁.head (tp i)) = C₂.scanned (tp i) := by
                      rw [hhead]; rfl
                    rw [hsc₁, hsc₂]
                    rcases hb₁ i with h0₁ | h1₁ <;> rcases hb₂ i with h0₂ | h1₂
                    · rw [h0₁, h0₂]
                    · simp [h0₁, h1₂] at hbi
                    · simp [h1₁, h0₂] at hbi
                    · rw [h1₁, h1₂]
                  · push Not at hex; exact hoff t z hex
                cases C₁; cases C₂
                simp only at hs₁ hs₂ hhead hcont
                subst hs₁; subst hs₂; subst hhead; subst hcont; rfl
              · rintro rfl; rfl
            by_cases hC : C₁ = C₂
            · simp [hC]
            · have hne : (fun i => decide (C₁.scanned (tp i) = Sym.b1)) ≠
                  (fun i => decide (C₂.scanned (tp i) = Sym.b1)) := mt hbit_iff.mp hC
              simp only [hC, ↓reduceIte]; exact if_neg hne
          · have hne_cfg : C₁ ≠ C₂ := by rintro rfl; exact hagree ⟨rfl, fun _ _ _ => rfl⟩
            have hdisj : ∀ ζ₁ ζ₂, mv C₁ (C₁.writeBits tp ζ₁) ≠ mv C₂ (C₂.writeBits tp ζ₂) := by
              intro ζ₁ ζ₂ h; apply hagree
              have hhead := hmv_head C₁ C₂ _ _ h
              refine ⟨hhead, fun t z hz => ?_⟩
              have htz := congr_fun (congr_fun (hmv_cont C₁ C₂ _ _ h) t) z
              rw [writeBits_ne_cell C₁ tp ζ₁ t z hz,
                  writeBits_ne_cell C₂ tp ζ₂ t z (fun i hi => by rw [← hhead]; exact hz i hi)] at htz
              exact htz
            simp [hne_cfg, hdisj]
        · rw [if_pos hb₁, if_neg hb₂]
          have hne_cfg : C₁ ≠ C₂ := by rintro rfl; exact hb₂ hb₁
          rw [inner_sum_left]
          have hzero : ∀ ζ₁ : Fin g.arity → Bool,
              inner (Finsupp.single (mv C₁ (C₁.writeBits tp ζ₁))
                  (g.amp ζ₁ fun i => decide (C₁.scanned (tp i) = Sym.b1)))
                (Finsupp.single (mv C₂ C₂.cont) 1) = 0 := by
            intro ζ₁; rw [inner_single_single]
            have hne : mv C₁ (C₁.writeBits tp ζ₁) ≠ mv C₂ C₂.cont := by
              intro h; have hhead := hmv_head C₁ C₂ _ _ h; apply hb₂; intro i
              have hi := congr_fun (congr_fun (hmv_cont C₁ C₂ _ _ h) (tp i)) (C₁.head (tp i))
              rw [writeBits_at C₁ tp htp ζ₁ i, hhead] at hi
              change C₂.scanned (tp i) = Sym.b0 ∨ C₂.scanned (tp i) = Sym.b1
              rw [Machine.Config.scanned, ← hi]; cases ζ₁ i <;> simp [Sym.ofBit]
            simp [hne]
          change (∑ ζ₁ : Fin g.arity → Bool,
              inner (Finsupp.single (mv C₁ (C₁.writeBits tp ζ₁))
                  (g.amp ζ₁ fun i => decide (C₁.scanned (tp i) = Sym.b1)))
                (Finsupp.single (mv C₂ C₂.cont) 1)) = _
          simp [hne_cfg, hzero]
      · by_cases hb₂ : ∀ i : Fin (M.gate p).arity, C₂.scanned (tp i) = Sym.b0 ∨ C₂.scanned (tp i) = Sym.b1
        · rw [if_neg hb₁, if_pos hb₂]
          have hne_cfg : C₁ ≠ C₂ := by rintro rfl; exact hb₁ hb₂
          rw [inner_sum_right]
          have hzero : ∀ ζ₂ : Fin g.arity → Bool,
              inner (Finsupp.single (mv C₁ C₁.cont) 1)
                (Finsupp.single (mv C₂ (C₂.writeBits tp ζ₂))
                  (g.amp ζ₂ fun i => decide (C₂.scanned (tp i) = Sym.b1))) = 0 := by
            intro ζ₂; rw [inner_single_single]
            have hne : mv C₁ C₁.cont ≠ mv C₂ (C₂.writeBits tp ζ₂) := by
              intro h; have hhead := hmv_head C₁ C₂ _ _ h; apply hb₁; intro i
              have hi := congr_fun (congr_fun (hmv_cont C₁ C₂ _ _ h) (tp i)) (C₂.head (tp i))
              rw [writeBits_at C₂ tp htp ζ₂ i, ← hhead] at hi
              change C₁.scanned (tp i) = Sym.b0 ∨ C₁.scanned (tp i) = Sym.b1
              rw [Machine.Config.scanned, hi]; cases ζ₂ i <;> simp [Sym.ofBit]
            simp [hne]
          change (∑ ζ₂ : Fin g.arity → Bool,
              inner (Finsupp.single (mv C₁ C₁.cont) 1)
                (Finsupp.single (mv C₂ (C₂.writeBits tp ζ₂))
                  (g.amp ζ₂ fun i => decide (C₂.scanned (tp i) = Sym.b1)))) = _
          simp [hne_cfg, hzero]
        · rw [if_neg hb₁, if_neg hb₂]
          change inner (Finsupp.single (mv C₁ C₁.cont) 1) (Finsupp.single (mv C₂ C₂.cont) 1) = _
          rw [inner_single_single]
          have hiff : mv C₁ C₁.cont = mv C₂ C₂.cont ↔ C₁ = C₂ := by
            constructor
            · intro h
              have hhead := hmv_head C₁ C₂ _ _ h
              have hcont : C₁.cont = C₂.cont := hmv_cont C₁ C₂ _ _ h
              cases C₁; cases C₂
              simp only at hs₁ hs₂ hhead hcont
              subst hs₁; subst hs₂; subst hhead; subst hcont; rfl
            · rintro rfl; rfl
          simp [hiff]

lemma sqNorm_recSeqs_eq_one (hM : GateInj M) (x : List Bool) (s : ℕ) :
    ∑ ρ ∈ M.recSeqs x s, M.sqNorm (M.branch x ρ) = 1 := by
  have hstep : ∀ φ : M.Config →₀ ℂ,
      ∑ r ∈ φ.support.image Machine.Config.record, M.sqNorm (M.step (M.proj r φ)) = M.sqNorm φ := by
    intro φ
    have h1 : ∀ r : M.Record, M.sqNorm (M.step (M.proj r φ)) = M.sqNorm (M.proj r φ) := by
      intro r
      refine sqNorm_step_of_orthonormal (M.proj r φ) fun C₁ h₁ C₂ h₂ => ?_
      have hr₁ : C₁.record = r := ((by simpa [Machine.proj, Finsupp.mem_support_iff] using h₁) :
        φ C₁ ≠ 0 ∧ C₁.record = r).2
      have hr₂ : C₂.record = r := ((by simpa [Machine.proj, Finsupp.mem_support_iff] using h₂) :
        φ C₂ ≠ 0 ∧ C₂.record = r).2
      exact stepBasis_orthonormal_on_record hM r C₁ C₂ hr₁ hr₂
    calc
      ∑ r ∈ φ.support.image Machine.Config.record, M.sqNorm (M.step (M.proj r φ))
          = ∑ r ∈ φ.support.image Machine.Config.record, M.sqNorm (M.proj r φ) :=
            Finset.sum_congr rfl fun r _ => h1 r
      _ = ∑ r ∈ φ.support.image Machine.Config.record,
            ∑ C ∈ φ.support with C.record = r, ‖φ C‖ ^ 2 := by
            refine Finset.sum_congr rfl fun r _ => ?_
            unfold Machine.sqNorm Machine.proj Finsupp.sum
            have hsup : (φ.filter fun C => C.record = r).support =
                φ.support.filter (fun C => C.record = r) := by
              ext C; simp [Finsupp.mem_support_iff]
            rw [hsup]
            refine Finset.sum_congr rfl fun C hC => ?_
            simp [(Finset.mem_filter.mp hC).2]
      _ = ∑ C ∈ φ.support, ‖φ C‖ ^ 2 :=
            Finset.sum_fiberwise_of_maps_to
              (fun C hC => Finset.mem_image_of_mem _ hC) (fun C => ‖φ C‖ ^ 2)
      _ = M.sqNorm φ := rfl
  have hext : ∀ (ρ : List M.Record) (u : ℕ),
      ∑ ν ∈ M.extSeqs x ρ u, M.sqNorm (M.branch x (ρ ++ ν)) = M.sqNorm (M.branch x ρ) := by
    intro ρ u
    induction u with
    | zero => simp [Machine.extSeqs]
    | succ u ih =>
        unfold Machine.extSeqs
        rw [Finset.sum_biUnion]
        · calc
            ∑ ν ∈ M.extSeqs x ρ u,
                ∑ μ ∈ (M.nextRecords x (ρ ++ ν)).image (fun r => ν ++ [r]),
                  M.sqNorm (M.branch x (ρ ++ μ))
                = ∑ ν ∈ M.extSeqs x ρ u,
                    ∑ r ∈ M.nextRecords x (ρ ++ ν),
                      M.sqNorm (M.branch x (ρ ++ (ν ++ [r]))) := by
                  refine Finset.sum_congr rfl fun ν _ => ?_
                  rw [Finset.sum_image]; intro r₁ _ r₂ _ h; simpa using h
            _ = ∑ ν ∈ M.extSeqs x ρ u, M.sqNorm (M.branch x (ρ ++ ν)) := by
                  refine Finset.sum_congr rfl fun ν _ => ?_
                  have hbr : ∀ r, M.branch x (ρ ++ (ν ++ [r])) =
                      M.step (M.proj r (M.branch x (ρ ++ ν))) := by
                    intro r; rw [← List.append_assoc]; simp [Machine.branch, List.foldl_append]
                  simp_rw [hbr]
                  exact hstep (M.branch x (ρ ++ ν))
            _ = M.sqNorm (M.branch x ρ) := ih
        · intro ν₁ _ ν₂ _ hne
          simp only [Function.onFun, Finset.disjoint_left]
          intro μ hμ₁ hμ₂
          rcases Finset.mem_image.mp hμ₁ with ⟨r₁, _, rfl⟩
          rcases Finset.mem_image.mp hμ₂ with ⟨r₂, _, hEq⟩
          exact hne (by simpa using (congrArg List.dropLast hEq).symm)
  simpa [Machine.recSeqs, Machine.branch, Machine.sqNorm] using hext [] s

lemma outputProb_add_le_one (hM : GateInj M) (x : List Bool) (t : ℕ)
    {w₁ w₂ : List Bool} (hne : w₁ ≠ w₂) :
    M.outputProb x t w₁ + M.outputProb x t w₂ ≤ 1 := by
  unfold Machine.outputProb
  by_cases ht : t = 0
  · subst ht; simp only [↓reduceIte]
    split_ifs with h1 h2
    · exact absurd (h1.2.trans h2.2.symm) hne
    · norm_num
    · norm_num
    · norm_num
  · simp only [ht, ↓reduceIte]
    rw [← Finset.sum_add_distrib]
    calc
      ∑ ρ ∈ M.recSeqs x t,
          ((∑ C ∈ (M.branch x ρ).support with M.isFinal C.state = true ∧ C.output = w₁,
              ‖M.branch x ρ C‖ ^ 2) +
           ∑ C ∈ (M.branch x ρ).support with M.isFinal C.state = true ∧ C.output = w₂,
              ‖M.branch x ρ C‖ ^ 2)
          ≤ ∑ ρ ∈ M.recSeqs x t, M.sqNorm (M.branch x ρ) := by
            refine Finset.sum_le_sum fun ρ _ => ?_
            have hdisj : Disjoint
                ((M.branch x ρ).support.filter fun C => M.isFinal C.state = true ∧ C.output = w₁)
                ((M.branch x ρ).support.filter fun C => M.isFinal C.state = true ∧ C.output = w₂) := by
              rw [Finset.disjoint_left]
              intro C h₁ h₂
              exact hne ((Finset.mem_filter.mp h₁).2.2.symm.trans (Finset.mem_filter.mp h₂).2.2)
            rw [← Finset.sum_union hdisj]
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
            intro C hC
            rcases Finset.mem_union.mp hC with hC | hC
            · exact (Finset.mem_filter.mp hC).1
            · exact (Finset.mem_filter.mp hC).1
      _ = 1 := sqNorm_recSeqs_eq_one hM x t

end NormPreservation

lemma desc_machine_gateInj (G : GlueRoutines) (e : Desc) : GateInj (e.machine G) := by
  induction e with
  | base A =>
      exact A.2.2.gate_inj
  | lit d =>
      intro p ⟨_, hg⟩; simp [Desc.machine, litMachine] at hg
  | seq g e₁ e₂ ih₁ ih₂ =>
      intro p ⟨hf, hg⟩
      rcases p with q | r | q | r | u
      · have hgp : (e₁.machine G).IsGateState q.1 := ⟨q.2, hg⟩
        have hinj : Function.Injective (seqE₁ (e₁.machine G) (e₂.machine G) (G.α g) (G.β g)) := by
          intro t₁ t₂ h
          unfold seqE₁ at h
          split_ifs at h with h1 h2 h2
          · exact h1.trans h2.symm
          · simp [SeqT.inp] at h
          · simp [SeqT.inp] at h
          · injection h with h; injection h with h; injection h with h
            exact congrArg Subtype.val h
        exact hinj.comp (ih₁ q.1 hgp)
      · simp [Desc.machine, seqMachine] at hg
      · have hgp : (e₂.machine G).IsGateState q.1 := ⟨q.2, hg⟩
        have hinj : Function.Injective (seqE₂ (e₁.machine G) (e₂.machine G) (G.α g) (G.β g)) := by
          intro t₁ t₂ h; unfold seqE₂ at h
          injection h with h; injection h with h; injection h with h; injection h with h
        exact hinj.comp (ih₂ q.1 hgp)
      · simp [Desc.machine, seqMachine] at hg
      · simp [Desc.machine, seqMachine] at hg
  | amp r e ih =>
      unfold Desc.machine ampMachine
      split_ifs with hinit
      · intro p ⟨_, hg⟩; simp [haltMachine] at hg
      · intro p ⟨hf, hg⟩
        rcases p with k | ⟨i, cs, H⟩ | c | c | u
        · simp [ampCore] at hg
        · simp only [ampCore, Bool.and_eq_true, Bool.not_eq_true'] at hg
          have hgp : (e.machine G).IsGateState (cs i) := ⟨hg.2, hg.1⟩
          have hinj : Function.Injective (ampCp (e.machine G) r i) := by
            intro t₁ t₂ h; unfold ampCp at h
            injection h with h; injection h with h; exact congrArg Prod.snd h
          exact hinj.comp (ih (cs i) hgp)
        · simp [ampCore] at hg
        · simp [ampCore] at hg
        · simp [ampCore] at hg

lemma desc_prob_unique (G : GlueRoutines) {α : ℝ} (hα : 1 / 2 < α)
    (e : Desc) (u : List Bool) (t : ℕ) {w₁ w₂ : List Bool}
    (h₁ : α ≤ e.prob G u t w₁) (h₂ : α ≤ e.prob G u t w₂) : w₁ = w₂ := by
  by_contra hne
  have hsum := outputProb_add_le_one (desc_machine_gateInj G e) u t hne
  change e.prob G u t w₁ + e.prob G u t w₂ ≤ 1 at hsum
  linarith

/-! ### Part 2: Feasibility of `LIT(d)` -/

private noncomputable def litCfg (d x : List Bool) (k : ℕ) : (litMachine d).Config where
  state := if h : k ≤ d.length then some ⟨k, by omega⟩ else none
  cont := fun t z =>
    match (t : Bool) with
    | true =>
      if z = 0 then Sym.mark
      else if 1 ≤ z ∧ z < k then Sym.ofBit (d.getD (z - 1).toNat false)
      else Sym.blank
    | false => ((litMachine d).initConfig x).cont false z
  head := fun t => match (t : Bool) with | true => (k : ℤ) | false => 0

private lemma litCfg_zero (d x : List Bool) : litCfg d x 0 = (litMachine d).initConfig x := by
  have hst : (litCfg d x 0).state = ((litMachine d).initConfig x).state := by
    simp [litCfg, Machine.initConfig, litMachine]
  have hhd : (litCfg d x 0).head = ((litMachine d).initConfig x).head := by
    funext t; cases t <;> simp [litCfg, Machine.initConfig]
  have hct : (litCfg d x 0).cont = ((litMachine d).initConfig x).cont := by
    funext t z
    cases t
    · simp [litCfg]
    · by_cases hz : z = 0
      · simp [litCfg, Machine.initConfig, litMachine, hz]
      · simp [litCfg, Machine.initConfig, litMachine, Machine.blankOf, hz]
        intro h1 h2; omega
  cases h1 : litCfg d x 0; cases h2 : (litMachine d).initConfig x
  rw [h1, h2] at hst hhd hct
  simp only at hst hhd hct
  subst hst; subst hhd; subst hct; rfl

private lemma litMachine_delta_write (d : List Bool) (i : Fin (d.length + 1))
    (σ : (litMachine d).T → Sym) (hi : i.val ≠ 0) (hσ : σ (litMachine d).outT ≠ Sym.mark) :
    ((litMachine d).δ (some i) σ).2.1 (litMachine d).outT = Sym.ofBit (d.getD (i.val - 1) false) := by
  change (if true = true then if i.val = 0 then σ true else if σ true = Sym.mark then Sym.mark
    else Sym.ofBit (d.getD (i.val - 1) false) else σ true) = _
  simp [hi, show σ true ≠ Sym.mark from hσ]

private lemma litCfg_stepBasis (d x : List Bool) {k : ℕ} (hk : k ≤ d.length) :
    (litCfg d x k).stepBasis = Finsupp.single (litCfg d x (k + 1)) 1 := by
  have hfin : (litMachine d).isFinal (litCfg d x k).state = false := by
    simp [litMachine, litCfg, hk]
  have hgt : (litMachine d).isGate (litCfg d x k).state = false := rfl
  simp only [Machine.Config.stepBasis, hfin, hgt, Bool.false_eq_true, ↓reduceIte]
  congr 1
  have hst : (litCfg d x k).classicalNext.state = (litCfg d x (k + 1)).state := by
    simp [Machine.Config.classicalNext, litMachine, litCfg, hk]
  have hhd : (litCfg d x k).classicalNext.head = (litCfg d x (k + 1)).head := by
    funext t; cases t <;> simp [Machine.Config.classicalNext, litMachine, litCfg, hk, Move.toInt]
  have hct : (litCfg d x k).classicalNext.cont = (litCfg d x (k + 1)).cont := by
    funext t z
    have ht_cases : t = (litMachine d).inT ∨ t = (litMachine d).outT := by
      cases t <;> simp [litMachine]
    rcases ht_cases with rfl | rfl
    · have hnot : (litMachine d).inT ∉ (litMachine d).act (litCfg d x k).state := by
        intro h; exact Bool.false_ne_true (Finset.mem_singleton.mp h)
      dsimp only [Machine.Config.classicalNext]
      rw [if_neg hnot]
      rfl
    · have hmem : (litMachine d).outT ∈ (litMachine d).act (litCfg d x k).state :=
        Finset.mem_singleton_self _
      dsimp only [Machine.Config.classicalNext]
      rw [if_pos hmem]
      have hhead : (litCfg d x k).head (litMachine d).outT = (k : ℤ) := rfl
      rw [hhead]
      by_cases hz : z = (k : ℤ)
      · subst hz
        rw [Function.update_self]
        by_cases hk0 : k = 0
        · subst hk0
          simp [litCfg, litMachine, Machine.mask, Machine.Config.scanned]
        · have hkpos : (1 : ℤ) ≤ (k : ℤ) := by omega
          have hsc : (litCfg d x k).scanned (litMachine d).outT = Sym.blank := by
            simp [Machine.Config.scanned, litCfg, litMachine, hk0]
          have hmask : (litMachine d).mask (litCfg d x k).state (litCfg d x k).scanned
              (litMachine d).outT = Sym.blank := by
            dsimp only [Machine.mask]
            rw [if_pos hmem]
            exact hsc
          have hst_eq : (litCfg d x k).state = some ⟨k, by omega⟩ := by
            simp only [litCfg, hk, ↓reduceDIte]; rfl
          have hwr : ((litMachine d).δ (litCfg d x k).state
              ((litMachine d).mask (litCfg d x k).state (litCfg d x k).scanned)).2.1
              (litMachine d).outT = Sym.ofBit (d.getD (k - 1) false) := by
            rw [hst_eq]
            exact litMachine_delta_write d ⟨k, by omega⟩ _ hk0 (by rw [← hst_eq, hmask]; simp)
          rw [hwr]
          simp [litCfg, litMachine, hk0, hkpos]
      · rw [Function.update_of_ne hz]
        dsimp only [litCfg, litMachine]
        by_cases hz0 : z = 0
        · simp [hz0]
        · simp only [hz0, ↓reduceIte]
          have hiff : (1 ≤ z ∧ z < (k : ℤ)) ↔ (1 ≤ z ∧ z < ((k + 1 : ℕ) : ℤ)) := by omega
          simp [hiff]
  cases h1 : (litCfg d x k).classicalNext; cases h2 : litCfg d x (k + 1)
  rw [h1, h2] at hst hhd hct
  simp only at hst hhd hct
  subst hst; subst hhd; subst hct; rfl

private lemma litMachine_branch_det (d x : List Bool) (k : ℕ) (hk : k ≤ d.length + 1) :
    ∃ ρ : List (litMachine d).Record,
      (litMachine d).recSeqs x k = {ρ} ∧
        (litMachine d).branch x ρ = Finsupp.single (litCfg d x k) 1 := by
  induction k with
  | zero =>
      refine ⟨[], by simp [Machine.recSeqs, Machine.extSeqs], ?_⟩
      simp [Machine.branch, litCfg_zero]
  | succ k ih =>
      obtain ⟨ρ, hrec, hbr⟩ := ih (by omega)
      refine ⟨ρ ++ [(litCfg d x k).record], ?_, ?_⟩
      · have hnr : (litMachine d).nextRecords x ρ = {(litCfg d x k).record} := by
          simp [Machine.nextRecords, hbr]
        unfold Machine.recSeqs Machine.extSeqs
        change ((litMachine d).recSeqs x k).biUnion
            (fun ν => ((litMachine d).nextRecords x ([] ++ ν)).image fun r => ν ++ [r]) = _
        rw [hrec]
        simp [hnr]
      · simp only [Machine.branch, List.foldl_append, List.foldl_cons, List.foldl_nil]
        change (litMachine d).step ((litMachine d).proj (litCfg d x k).record
          ((litMachine d).branch x ρ)) = _
        rw [hbr]
        have hproj : (litMachine d).proj (litCfg d x k).record
            (Finsupp.single (litCfg d x k) (1 : ℂ)) = Finsupp.single (litCfg d x k) 1 := by
          ext C; simp [Machine.proj, Finsupp.single_apply]
        rw [hproj]
        simp only [Machine.step, Finsupp.linearCombination_single, one_smul]
        exact litCfg_stepBasis d x (by omega)

lemma litMachine_outputProb (d x : List Bool) :
    (litMachine d).outputProb x (d.length + 1) d = 1 := by
  obtain ⟨ρ, hrec, hbr⟩ := litMachine_branch_det d x (d.length + 1) le_rfl
  unfold Machine.outputProb
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hrec, Finset.sum_singleton,
    hbr]
  have hfin : (litMachine d).isFinal (litCfg d x (d.length + 1)).state = true := by
    simp [litMachine, litCfg]
  have houtLen : (litCfg d x (d.length + 1)).outLen = d.length := by
    unfold Machine.Config.outLen
    have hS : {k : ℕ | ∀ i < k,
        (litCfg d x (d.length + 1)).cont (litMachine d).outT ((i : ℤ) + 1) = Sym.b0 ∨
        (litCfg d x (d.length + 1)).cont (litMachine d).outT ((i : ℤ) + 1) = Sym.b1} =
        Set.Iic d.length := by
      ext k
      simp only [Set.mem_ofPred_eq, Set.mem_Iic]
      constructor
      · intro hk
        by_contra hlt
        push Not at hlt
        have hbad := hk d.length hlt
        simp only [litMachine, litCfg] at hbad
        have h1 : ¬ ((d.length : ℤ) + 1 = 0) := by omega
        simp [h1] at hbad
      · intro hk i hi
        simp only [litMachine, litCfg]
        have h1 : ¬ ((i : ℤ) + 1 = 0) := by omega
        have h2 : (1 : ℤ) ≤ (i : ℤ) + 1 ∧ (i : ℤ) + 1 < ((d.length + 1 : ℕ) : ℤ) := by omega
        simp only [h1, ↓reduceIte, h2, and_self]
        cases d.getD ((i : ℤ) + 1 - 1).toNat false <;> simp [Sym.ofBit]
    rw [hS]
    exact csSup_Iic
  have hout : (litCfg d x (d.length + 1)).output = d := by
    unfold Machine.Config.output
    rw [houtLen]
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp only [List.getElem_ofFn, litMachine, litCfg]
    have hne0 : ¬ ((i : ℤ) + 1 = 0) := by omega
    have hlt : (1 : ℤ) ≤ (i : ℤ) + 1 ∧ (i : ℤ) + 1 < ((d.length + 1 : ℕ) : ℤ) := by omega
    simp only [hne0, ↓reduceIte, hlt, and_self]
    have htoNat : ((i : ℤ) + 1 - 1).toNat = i := by omega
    rw [htoNat, List.getD_eq_getElem _ _ h2]
    cases d[i] <;> simp [Sym.ofBit]
  rw [Finset.sum_filter]
  simp [hfin, hout]

lemma qKtRho_feasible_nonempty (G : GlueRoutines) {α : ℝ} (hα₂ : α ≤ 1) (w u : List Bool) :
    {n : ℕ | ∃ e : Desc, ∃ t : ℕ, 1 ≤ t ∧ α ≤ e.prob G u t w ∧
      n = e.bits.length + Nat.clog 2 t}.Nonempty := by
  refine ⟨(Desc.lit w).bits.length + Nat.clog 2 (w.length + 1), Desc.lit w, w.length + 1,
    by omega, ?_, rfl⟩
  have hp : (Desc.lit w).prob G u (w.length + 1) w = 1 := litMachine_outputProb w u
  linarith

/-! ### Part 3: Prefix-freeness and injectivity of `Desc.bits` -/

private def ofBitsList : List Bool → ℕ
  | [] => 0
  | b :: bs => Nat.bit b (ofBitsList bs)

private lemma ofBitsList_bits (n : ℕ) : ofBitsList (Nat.bits n) = n := by
  induction n using Nat.binaryRec' with
  | zero => simp [ofBitsList]
  | bit b n h ih => simp [Nat.bits_append_bit _ _ h, ofBitsList, ih]

lemma bin_head_of_pos {n : ℕ} (hn : n ≠ 0) : (bin n).head? = some true := by
  unfold bin
  simp only [hn, ↓reduceIte]
  have hlast : (Nat.bits n).getLast? = some true := by
    induction n using Nat.binaryRec' with
    | zero => exact absurd rfl hn
    | bit b n h ih =>
        rw [Nat.bits_append_bit _ _ h]
        by_cases hn0 : n = 0
        · subst hn0; simp [h rfl]
        · cases hnb : n.bits with
          | nil =>
              have := congrArg ofBitsList hnb
              rw [ofBitsList_bits] at this
              exact absurd this hn0
          | cons c cs =>
              have ih' := ih hn0
              rw [hnb] at ih'
              simpa using ih'
  rw [List.head?_reverse, hlast]

lemma bin_inj : Function.Injective bin := by
  intro m n h
  by_cases hm : m = 0
  · subst hm
    by_cases hn : n = 0
    · exact hn.symm
    · have h1 : (bin 0).head? = some false := rfl
      have h2 := bin_head_of_pos hn
      rw [h] at h1
      rw [h1] at h2
      cases h2
  · by_cases hn : n = 0
    · subst hn
      have h1 := bin_head_of_pos hm
      have h2 : (bin 0).head? = some false := rfl
      rw [h] at h1
      rw [h1] at h2
      cases h2
    · unfold bin at h
      simp only [hm, hn, ↓reduceIte] at h
      have hbits : Nat.bits m = Nat.bits n := List.reverse_injective h
      rw [← ofBitsList_bits m, ← ofBitsList_bits n, hbits]

private lemma replicate_true_false_eq {k₁ k₂ : ℕ} {t₁ t₂ : List Bool}
    (h : List.replicate k₁ true ++ false :: t₁ = List.replicate k₂ true ++ false :: t₂) :
    k₁ = k₂ ∧ t₁ = t₂ := by
  induction k₁ generalizing k₂ with
  | zero =>
      cases k₂ with
      | zero => simpa using h
      | succ k₂ => simp [List.replicate_succ] at h
  | succ k₁ ih =>
      cases k₂ with
      | zero => simp [List.replicate_succ] at h
      | succ k₂ =>
          simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
          rcases ih h with ⟨hk, ht⟩
          exact ⟨congrArg Nat.succ hk, ht⟩

lemma sd_prefix_free (d₁ d₂ s₁ s₂ : List Bool)
    (h : sd d₁ ++ s₁ = sd d₂ ++ s₂) : d₁ = d₂ ∧ s₁ = s₂ := by
  unfold sd at h
  simp only [List.append_assoc, List.cons_append] at h
  rcases replicate_true_false_eq h with ⟨hlen, hrest⟩
  rcases List.append_inj hrest hlen with ⟨hbin, htail⟩
  have hdlen : d₁.length = d₂.length := bin_inj hbin
  exact List.append_inj htail hdlen

lemma sdNat_prefix_free (m n : ℕ) (s₁ s₂ : List Bool)
    (h : sdNat m ++ s₁ = sdNat n ++ s₂) : m = n ∧ s₁ = s₂ := by
  rcases sd_prefix_free (bin m) (bin n) s₁ s₂ h with ⟨hb, hs⟩
  exact ⟨bin_inj hb, hs⟩

private lemma flatMap_prefix_free {α : Type*} (f : α → List Bool)
    (hf : ∀ a₁ a₂ s₁ s₂, f a₁ ++ s₁ = f a₂ ++ s₂ → a₁ = a₂ ∧ s₁ = s₂) :
    ∀ (l₁ l₂ : List α), l₁.length = l₂.length →
      ∀ s₁ s₂, l₁.flatMap f ++ s₁ = l₂.flatMap f ++ s₂ → l₁ = l₂ ∧ s₁ = s₂ := by
  intro l₁
  induction l₁ with
  | nil =>
      intro l₂ hlen s₁ s₂ h
      cases l₂ with
      | nil => simpa using h
      | cons _ _ => simp at hlen
  | cons a₁ t₁ ih =>
      intro l₂ hlen s₁ s₂ h
      cases l₂ with
      | nil => simp at hlen
      | cons a₂ t₂ =>
          simp only [List.flatMap_cons, List.append_assoc] at h
          rcases hf a₁ a₂ _ _ h with ⟨ha, hrest⟩
          rcases ih t₂ (by simpa using hlen) s₁ s₂ hrest with ⟨ht, hs⟩
          exact ⟨by rw [ha, ht], hs⟩

private lemma finRange_flatMap_prefix_free {n : ℕ} {α : Type*} (g : α → List Bool)
    (hg : ∀ a₁ a₂ s₁ s₂, g a₁ ++ s₁ = g a₂ ++ s₂ → a₁ = a₂ ∧ s₁ = s₂)
    (f₁ f₂ : Fin n → α) (s₁ s₂ : List Bool)
    (h : (List.finRange n).flatMap (fun i => g (f₁ i)) ++ s₁ =
         (List.finRange n).flatMap (fun i => g (f₂ i)) ++ s₂) :
    f₁ = f₂ ∧ s₁ = s₂ := by
  have h1 : ∀ l : List (Fin n), ∀ s₁ s₂,
      l.flatMap (fun i => g (f₁ i)) ++ s₁ = l.flatMap (fun i => g (f₂ i)) ++ s₂ →
      (∀ i ∈ l, f₁ i = f₂ i) ∧ s₁ = s₂ := by
    intro l
    induction l with
    | nil =>
        intro s₁ s₂ h; exact ⟨fun _ hi => (by cases hi), by simpa using h⟩
    | cons i t ih =>
        intro s₁ s₂ h
        simp only [List.flatMap_cons, List.append_assoc] at h
        rcases hg (f₁ i) (f₂ i) _ _ h with ⟨hi, hrest⟩
        rcases ih s₁ s₂ hrest with ⟨ht, hs⟩
        refine ⟨fun j hj => ?_, hs⟩
        rcases List.mem_cons.mp hj with rfl | hj
        · exact hi
        · exact ht j hj
  rcases h1 (List.finRange n) s₁ s₂ h with ⟨hall, hs⟩
  exact ⟨funext fun i => hall i (List.mem_finRange i), hs⟩

private lemma moveCode_inj : Function.Injective CodedMachine.moveCode := by
  intro m₁ m₂ h; cases m₁ <;> cases m₂ <;> simp [CodedMachine.moveCode] at h ⊢

private lemma gateCode_inj : Function.Injective CodedMachine.gateCode := by
  intro g₁ g₂ h; cases g₁ <;> cases g₂ <;> simp [CodedMachine.gateCode] at h ⊢

private lemma encState_prefix_free {n s : ℕ} (c₁ c₂ : StateCode n s) (s₁ s₂ : List Bool)
    (h : CodedMachine.encState c₁ ++ s₁ = CodedMachine.encState c₂ ++ s₂) :
    c₁ = c₂ ∧ s₁ = s₂ := by
  cases c₁ with
  | final =>
      cases c₂ with
      | final =>
          simp only [CodedMachine.encState] at h
          exact ⟨rfl, (sdNat_prefix_free 0 0 s₁ s₂ h).2⟩
      | classical _ _ =>
          simp only [CodedMachine.encState, List.append_assoc] at h
          exact absurd (sdNat_prefix_free 0 1 _ _ h).1 (by decide)
      | gate _ _ _ _ =>
          simp only [CodedMachine.encState, List.append_assoc] at h
          exact absurd (sdNat_prefix_free 0 2 _ _ h).1 (by decide)
  | classical act₁ rows₁ =>
      cases c₂ with
      | final =>
          simp only [CodedMachine.encState, List.append_assoc] at h
          exact absurd (sdNat_prefix_free 1 0 _ _ h).1 (by decide)
      | gate _ _ _ _ =>
          simp only [CodedMachine.encState, List.append_assoc] at h
          exact absurd (sdNat_prefix_free 1 2 _ _ h).1 (by decide)
      | classical act₂ rows₂ =>
          simp only [CodedMachine.encState, List.append_assoc] at h
          have h := (sdNat_prefix_free 1 1 _ _ h).2
          rcases sdNat_prefix_free act₁.length act₂.length _ _ h with ⟨hactlen, h⟩
          rcases flatMap_prefix_free (fun t : Fin n => sdNat t.val)
            (fun a₁ a₂ u₁ u₂ hu => by
              rcases sdNat_prefix_free a₁.val a₂.val u₁ u₂ hu with ⟨hv, hs⟩
              exact ⟨Fin.ext hv, hs⟩)
            act₁ act₂ hactlen _ _ h with ⟨hact, h⟩
          rcases sdNat_prefix_free rows₁.length rows₂.length _ _ h with ⟨hrowslen, h⟩
          rcases flatMap_prefix_free
            (fun r : Fin s × List ℕ × (Fin n → Move) =>
              sdNat r.1.val ++ (sdNat r.2.1.length ++ (r.2.1.flatMap sdNat ++
                (List.finRange n).flatMap fun t => sdNat (CodedMachine.moveCode (r.2.2 t)))))
            (fun r₁ r₂ u₁ u₂ hu => by
              simp only [List.append_assoc] at hu
              rcases sdNat_prefix_free r₁.1.val r₂.1.val _ _ hu with ⟨hq, hu⟩
              rcases sdNat_prefix_free r₁.2.1.length r₂.2.1.length _ _ hu with ⟨hwlen, hu⟩
              rcases flatMap_prefix_free sdNat sdNat_prefix_free r₁.2.1 r₂.2.1 hwlen _ _ hu with
                ⟨hw, hu⟩
              rcases finRange_flatMap_prefix_free
                (fun m : Move => sdNat (CodedMachine.moveCode m))
                (fun m₁ m₂ v₁ v₂ hv => by
                  rcases sdNat_prefix_free _ _ v₁ v₂ hv with ⟨hm, hs⟩
                  exact ⟨moveCode_inj hm, hs⟩)
                r₁.2.2 r₂.2.2 u₁ u₂ hu with ⟨hmv, hu⟩
              refine ⟨?_, hu⟩
              rcases r₁ with ⟨q₁, w₁, mv₁⟩; rcases r₂ with ⟨q₂, w₂, mv₂⟩
              simp only at hq hw hmv
              exact Prod.ext (Fin.ext hq) (Prod.ext hw hmv))
            rows₁ rows₂ hrowslen s₁ s₂ h with ⟨hrows, hs⟩
          exact ⟨by rw [hact, hrows], hs⟩
  | gate g₁ tp₁ nx₁ mv₁ =>
      cases c₂ with
      | final =>
          simp only [CodedMachine.encState, List.append_assoc] at h
          exact absurd (sdNat_prefix_free 2 0 _ _ h).1 (by decide)
      | classical _ _ =>
          simp only [CodedMachine.encState, List.append_assoc] at h
          exact absurd (sdNat_prefix_free 2 1 _ _ h).1 (by decide)
      | gate g₂ tp₂ nx₂ mv₂ =>
          simp only [CodedMachine.encState, List.append_assoc] at h
          have h := (sdNat_prefix_free 2 2 _ _ h).2
          rcases sdNat_prefix_free (CodedMachine.gateCode g₁) (CodedMachine.gateCode g₂) _ _ h with
            ⟨hg, h⟩
          have hg' : g₁ = g₂ := gateCode_inj hg
          subst hg'
          rcases finRange_flatMap_prefix_free
            (fun t : Fin n => sdNat t.val)
            (fun t₁ t₂ u₁ u₂ hu => by
              rcases sdNat_prefix_free t₁.val t₂.val u₁ u₂ hu with ⟨hv, hs⟩
              exact ⟨Fin.ext hv, hs⟩)
            tp₁ tp₂ _ _ h with ⟨htp, h⟩
          rcases sdNat_prefix_free nx₁.val nx₂.val _ _ h with ⟨hnx, h⟩
          rcases finRange_flatMap_prefix_free
            (fun m : Move => sdNat (CodedMachine.moveCode m))
            (fun m₁ m₂ v₁ v₂ hv => by
              rcases sdNat_prefix_free _ _ v₁ v₂ hv with ⟨hm, hs⟩
              exact ⟨moveCode_inj hm, hs⟩)
            mv₁ mv₂ s₁ s₂ h with ⟨hmv, hs⟩
          exact ⟨by rw [htp, Fin.ext hnx, hmv], hs⟩

lemma codedMachine_encode_inj : Function.Injective CodedMachine.encode := by
  intro A₁ A₂ h
  have h' : A₁.encode ++ [] = A₂.encode ++ [] := by simpa using h
  unfold CodedMachine.encode at h'
  simp only [List.append_assoc] at h'
  rcases sdNat_prefix_free A₁.k A₂.k _ _ h' with ⟨hk, h'⟩
  rcases sdNat_prefix_free A₁.s A₂.s _ _ h' with ⟨hs, h'⟩
  cases A₁ with
  | mk k₁ qb₁ asz₁ s₁ init₁ st₁ =>
    cases A₂ with
    | mk k₂ qb₂ asz₂ s₂ init₂ st₂ =>
      simp only at hk hs
      subst hk; subst hs
      rcases finRange_flatMap_prefix_free
        (fun p : Bool × ℕ => sdNat p.1.toNat ++ sdNat p.2)
        (fun p₁ p₂ u₁ u₂ hu => by
          rcases p₁ with ⟨b₁, a₁⟩; rcases p₂ with ⟨b₂, a₂⟩
          simp only [List.append_assoc] at hu
          rcases sdNat_prefix_free b₁.toNat b₂.toNat _ _ hu with ⟨hb, hu⟩
          rcases sdNat_prefix_free a₁ a₂ u₁ u₂ hu with ⟨ha, hu⟩
          have hb' : b₁ = b₂ := by cases b₁ <;> cases b₂ <;> simp at hb ⊢
          exact ⟨Prod.ext hb' ha, hu⟩)
        (fun t => (qb₁ t, asz₁ t)) (fun t => (qb₂ t, asz₂ t)) _ _ h' with ⟨hqba, h'⟩
      have hqb : qb₁ = qb₂ := funext fun t => congrArg Prod.fst (congr_fun hqba t)
      have hasz : asz₁ = asz₂ := funext fun t => congrArg Prod.snd (congr_fun hqba t)
      rcases sdNat_prefix_free init₁.val init₂.val _ _ h' with ⟨hinit, h'⟩
      rcases finRange_flatMap_prefix_free CodedMachine.encState encState_prefix_free
        st₁ st₂ [] [] h' with ⟨hst, _⟩
      subst hqb; subst hasz; subst hst
      have hinit' : init₁ = init₂ := Fin.ext hinit
      subst hinit'
      rfl

private lemma desc_bits_tag_ne {b₁ b₂ b₃ c₁ c₂ c₃ : Bool} {t₁ t₂ : List Bool}
    (hne : (b₁, b₂, b₃) ≠ (c₁, c₂, c₃)) :
    ([b₁, b₂, b₃] ++ t₁) ≠ ([c₁, c₂, c₃] ++ t₂) := by
  intro h
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
  exact hne (by simp [h.1, h.2.1, h.2.2.1])

lemma desc_bits_prefix_free (e₁ e₂ : Desc) (s₁ s₂ : List Bool)
    (h : e₁.bits ++ s₁ = e₂.bits ++ s₂) : e₁ = e₂ ∧ s₁ = s₂ := by
  induction e₁ generalizing e₂ s₁ s₂ with
  | base A₁ =>
      cases e₂ with
      | base A₂ =>
          dsimp only [Desc.bits] at h
          simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at h
          rcases sd_prefix_free _ _ s₁ s₂ h with ⟨henc, hs⟩
          exact ⟨congrArg Desc.base (Subtype.ext (codedMachine_encode_inj henc)), hs⟩
      | lit _ =>
          dsimp only [Desc.bits] at h; rw [List.append_assoc, List.append_assoc] at h
          exact absurd h (desc_bits_tag_ne (by decide))
      | seq g _ _ =>
          cases g
          · dsimp only [Desc.bits] at h; simp only [List.append_assoc] at h
            exact absurd h (desc_bits_tag_ne (by decide))
          · dsimp only [Desc.bits] at h; simp only [List.append_assoc] at h
            exact absurd h (desc_bits_tag_ne (by decide))
          · dsimp only [Desc.bits] at h; simp only [List.append_assoc] at h
            exact absurd h (desc_bits_tag_ne (by decide))
      | amp _ _ =>
          dsimp only [Desc.bits] at h; simp only [List.append_assoc] at h
          exact absurd h (desc_bits_tag_ne (by decide))
  | lit d₁ =>
      cases e₂ with
      | base _ =>
          dsimp only [Desc.bits] at h; rw [List.append_assoc, List.append_assoc] at h
          exact absurd h (desc_bits_tag_ne (by decide))
      | lit d₂ =>
          dsimp only [Desc.bits] at h
          simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at h
          rcases sd_prefix_free d₁ d₂ s₁ s₂ h with ⟨hd, hs⟩
          exact ⟨congrArg Desc.lit hd, hs⟩
      | seq g _ _ =>
          cases g
          · dsimp only [Desc.bits] at h; simp only [List.append_assoc] at h
            exact absurd h (desc_bits_tag_ne (by decide))
          · dsimp only [Desc.bits] at h; simp only [List.append_assoc] at h
            exact absurd h (desc_bits_tag_ne (by decide))
          · dsimp only [Desc.bits] at h; simp only [List.append_assoc] at h
            exact absurd h (desc_bits_tag_ne (by decide))
      | amp _ _ =>
          dsimp only [Desc.bits] at h; simp only [List.append_assoc] at h
          exact absurd h (desc_bits_tag_ne (by decide))
  | seq g₁ a₁ b₁ iha ihb =>
      cases e₂ with
      | base _ =>
          cases g₁
          · dsimp only [Desc.bits] at h; simp only [List.append_assoc] at h
            exact absurd h (desc_bits_tag_ne (by decide))
          · dsimp only [Desc.bits] at h; simp only [List.append_assoc] at h
            exact absurd h (desc_bits_tag_ne (by decide))
          · dsimp only [Desc.bits] at h; simp only [List.append_assoc] at h
            exact absurd h (desc_bits_tag_ne (by decide))
      | lit _ =>
          cases g₁
          · dsimp only [Desc.bits] at h; simp only [List.append_assoc] at h
            exact absurd h (desc_bits_tag_ne (by decide))
          · dsimp only [Desc.bits] at h; simp only [List.append_assoc] at h
            exact absurd h (desc_bits_tag_ne (by decide))
          · dsimp only [Desc.bits] at h; simp only [List.append_assoc] at h
            exact absurd h (desc_bits_tag_ne (by decide))
      | amp _ _ =>
          cases g₁
          · dsimp only [Desc.bits] at h; simp only [List.append_assoc] at h
            exact absurd h (desc_bits_tag_ne (by decide))
          · dsimp only [Desc.bits] at h; simp only [List.append_assoc] at h
            exact absurd h (desc_bits_tag_ne (by decide))
          · dsimp only [Desc.bits] at h; simp only [List.append_assoc] at h
            exact absurd h (desc_bits_tag_ne (by decide))
      | seq g₂ a₂ b₂ =>
          have hg : g₁ = g₂ := by
            cases g₁ <;> cases g₂
            · rfl
            · dsimp only [Desc.bits] at h; simp only [List.append_assoc] at h
              exact absurd h (desc_bits_tag_ne (by decide))
            · dsimp only [Desc.bits] at h; simp only [List.append_assoc] at h
              exact absurd h (desc_bits_tag_ne (by decide))
            · dsimp only [Desc.bits] at h; simp only [List.append_assoc] at h
              exact absurd h (desc_bits_tag_ne (by decide))
            · rfl
            · dsimp only [Desc.bits] at h; simp only [List.append_assoc] at h
              exact absurd h (desc_bits_tag_ne (by decide))
            · dsimp only [Desc.bits] at h; simp only [List.append_assoc] at h
              exact absurd h (desc_bits_tag_ne (by decide))
            · dsimp only [Desc.bits] at h; simp only [List.append_assoc] at h
              exact absurd h (desc_bits_tag_ne (by decide))
            · rfl
          subst hg
          have h' : a₁.bits ++ (b₁.bits ++ s₁) = a₂.bits ++ (b₂.bits ++ s₂) := by
            cases g₁
            · dsimp only [Desc.bits] at h
              simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                true_and] at h; exact h
            · dsimp only [Desc.bits] at h
              simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                true_and] at h; exact h
            · dsimp only [Desc.bits] at h
              simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                true_and] at h; exact h
          rcases iha a₂ (b₁.bits ++ s₁) (b₂.bits ++ s₂) h' with ⟨ha, hb⟩
          rcases ihb b₂ s₁ s₂ hb with ⟨hb', hs⟩
          exact ⟨by rw [ha, hb'], hs⟩
  | amp r₁ a₁ iha =>
      cases e₂ with
      | base _ =>
          dsimp only [Desc.bits] at h; simp only [List.append_assoc] at h
          exact absurd h (desc_bits_tag_ne (by decide))
      | lit _ =>
          dsimp only [Desc.bits] at h; simp only [List.append_assoc] at h
          exact absurd h (desc_bits_tag_ne (by decide))
      | seq g _ _ =>
          cases g
          · dsimp only [Desc.bits] at h; simp only [List.append_assoc] at h
            exact absurd h (desc_bits_tag_ne (by decide))
          · dsimp only [Desc.bits] at h; simp only [List.append_assoc] at h
            exact absurd h (desc_bits_tag_ne (by decide))
          · dsimp only [Desc.bits] at h; simp only [List.append_assoc] at h
            exact absurd h (desc_bits_tag_ne (by decide))
      | amp r₂ a₂ =>
          dsimp only [Desc.bits] at h
          simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
            true_and] at h
          rcases sdNat_prefix_free (r₁ : ℕ) (r₂ : ℕ) _ _ h with ⟨hr, hrest⟩
          rcases iha a₂ s₁ s₂ hrest with ⟨ha, hs⟩
          exact ⟨by rw [PNat.eq hr, ha], hs⟩

/-! ### Part 4: Counting bound via injection into `Fin ⌊s⌋₊ → Bool` -/

private def bitsOfNat (m k : ℕ) : List Bool :=
  List.ofFn fun i : Fin m => Nat.testBit k i.val

private lemma bitsOfNat_length (m k : ℕ) : (bitsOfNat m k).length = m := by
  simp [bitsOfNat]

private lemma bitsOfNat_inj {m k₁ k₂ : ℕ} (h₁ : k₁ < 2 ^ m) (h₂ : k₂ < 2 ^ m)
    (heq : bitsOfNat m k₁ = bitsOfNat m k₂) : k₁ = k₂ := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < m
  · have := congrArg (fun l => l.getD i false) heq
    simpa [bitsOfNat, List.getD_eq_getElem, hi] using this
  · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le h₁ (Nat.pow_le_pow_right (by omega) (by omega))),
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le h₂ (Nat.pow_le_pow_right (by omega) (by omega)))]

lemma encard_qKtRho_le (G : GlueRoutines) {α : ℝ} (hα₁ : 1 / 2 < α) (hα₂ : α ≤ 1)
    (s : ℝ) (_hs : 0 ≤ s) (u : List Bool) :
    {w : List Bool | (qKtRho G α w u : ℝ) ≤ s}.encard ≤ 2 ^ ⌊s⌋₊ := by
  set L : ℕ := ⌊s⌋₊
  let S : Set (List Bool) := {w : List Bool | (qKtRho G α w u : ℝ) ≤ s}
  have hw_ex : ∀ w ∈ S, ∃ e : Desc, ∃ t : ℕ, 1 ≤ t ∧ α ≤ e.prob G u t w ∧
      e.bits.length + Nat.clog 2 t ≤ L := by
    intro w hw
    have hmem : qKtRho G α w u ∈ {n : ℕ | ∃ e : Desc, ∃ t : ℕ, 1 ≤ t ∧ α ≤ e.prob G u t w ∧
        n = e.bits.length + Nat.clog 2 t} :=
      Nat.sInf_mem (qKtRho_feasible_nonempty G hα₂ w u)
    rcases hmem with ⟨e, t, ht, hp, hlen⟩
    have hle : qKtRho G α w u ≤ L := Nat.le_floor hw
    exact ⟨e, t, ht, hp, by omega⟩
  let eOf : S → Desc := fun w => (hw_ex w.1 w.2).choose
  let tOf : S → ℕ := fun w => (hw_ex w.1 w.2).choose_spec.choose
  have hspec : ∀ w : S, 1 ≤ tOf w ∧ α ≤ (eOf w).prob G u (tOf w) w.1 ∧
      (eOf w).bits.length + Nat.clog 2 (tOf w) ≤ L :=
    fun w => (hw_ex w.1 w.2).choose_spec.choose_spec
  let f : S → (Fin L → Bool) := fun w =>
    let l := (eOf w).bits ++ bitsOfNat (L - (eOf w).bits.length) (tOf w - 1)
    have hl : l.length = L := by
      have hle := (hspec w).2.2
      simp [l, bitsOfNat_length]; omega
    fun i => l.get (i.cast hl.symm)
  have hf_inj : Function.Injective f := by
    intro w₁ w₂ h
    have h1 := hspec w₁
    have h2 := hspec w₂
    have hl₁ : ((eOf w₁).bits ++ bitsOfNat (L - (eOf w₁).bits.length) (tOf w₁ - 1)).length = L := by
      have := h1.2.2; simp [bitsOfNat_length]; omega
    have hl₂ : ((eOf w₂).bits ++ bitsOfNat (L - (eOf w₂).bits.length) (tOf w₂ - 1)).length = L := by
      have := h2.2.2; simp [bitsOfNat_length]; omega
    have hlist : (eOf w₁).bits ++ bitsOfNat (L - (eOf w₁).bits.length) (tOf w₁ - 1) =
        (eOf w₂).bits ++ bitsOfNat (L - (eOf w₂).bits.length) (tOf w₂ - 1) := by
      refine List.ext_getElem (hl₁.trans hl₂.symm) fun i hi₁ hi₂ => ?_
      have hiL : i < L := hl₁ ▸ hi₁
      have hfi := congr_fun h ⟨i, hiL⟩
      simpa [f] using hfi
    rcases desc_bits_prefix_free (eOf w₁) (eOf w₂) _ _ hlist with ⟨he, hsuf⟩
    have ht₁_le : tOf w₁ ≤ 2 ^ (L - (eOf w₁).bits.length) := by
      have hclog : Nat.clog 2 (tOf w₁) ≤ L - (eOf w₁).bits.length := by have := h1.2.2; omega
      exact (Nat.clog_le_iff_le_pow (by omega)).mp hclog
    have ht₂_le : tOf w₂ ≤ 2 ^ (L - (eOf w₁).bits.length) := by
      have hclog : Nat.clog 2 (tOf w₂) ≤ L - (eOf w₁).bits.length := by
        have := h2.2.2; rw [he]; omega
      exact (Nat.clog_le_iff_le_pow (by omega)).mp hclog
    have ht₁_lt : tOf w₁ - 1 < 2 ^ (L - (eOf w₁).bits.length) := by have := h1.1; omega
    have ht₂_lt : tOf w₂ - 1 < 2 ^ (L - (eOf w₁).bits.length) := by have := h2.1; omega
    have hsuf' : bitsOfNat (L - (eOf w₁).bits.length) (tOf w₁ - 1) =
        bitsOfNat (L - (eOf w₁).bits.length) (tOf w₂ - 1) := by
      simpa [he] using hsuf
    have ht_sub : tOf w₁ - 1 = tOf w₂ - 1 := bitsOfNat_inj ht₁_lt ht₂_lt hsuf'
    have ht : tOf w₁ = tOf w₂ := by have := h1.1; have := h2.1; omega
    apply Subtype.ext
    exact desc_prob_unique G hα₁ (eOf w₁) u (tOf w₁) h1.2.1 (by rw [he, ht]; exact h2.2.1)
  have hcard : S.encard ≤ ENat.card (Fin L → Bool) := by
    rw [← ENat.card_coe_set_eq]
    exact ENat.card_le_card_of_injective hf_inj
  have hpow : ENat.card (Fin L → Bool) = 2 ^ L := by
    simp [ENat.card_eq_coe_fintype_card]
  exact hpow ▸ hcard

lemma prob_random_le (G : GlueRoutines) {α : ℝ} (hα₁ : 1 / 2 < α) (hα₂ : α ≤ 1) (n : ℕ) :
    ((Finset.univ.filter fun r : Fin n → Bool =>
        (qKtRho G α (List.ofFn r) [] : ℝ) ≤ (n : ℝ) / 2).card : ℝ) / 2 ^ n ≤
      (2 : ℝ) ^ (((n / 2 : ℕ) : ℤ) - n) := by
  let F := Finset.univ.filter fun r : Fin n → Bool =>
    (qKtRho G α (List.ofFn r) [] : ℝ) ≤ (n : ℝ) / 2
  have hfloor : ⌊(n : ℝ) / 2⌋₊ = n / 2 := by
    rw [Nat.floor_eq_iff (by positivity)]
    constructor
    · have : (2 * (n / 2) : ℕ) ≤ n := Nat.mul_div_le n 2
      have hcast : (2 : ℝ) * (n / 2 : ℕ) ≤ (n : ℝ) := by exact_mod_cast this
      linarith
    · have : n < 2 * (n / 2 + 1) := by omega
      have hcast : (n : ℝ) < (2 : ℝ) * ((n / 2 : ℕ) + 1) := by exact_mod_cast this
      linarith
  have henc := encard_qKtRho_le G hα₁ hα₂ ((n : ℝ) / 2) (by positivity) []
  rw [hfloor] at henc
  have hsub : ((F.image List.ofFn : Finset (List Bool)) : Set (List Bool)) ⊆
      {w : List Bool | (qKtRho G α w [] : ℝ) ≤ (n : ℝ) / 2} := by
    intro w hw
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hw) with ⟨r, hr, rfl⟩
    exact (Finset.mem_filter.mp hr).2
  have hcard_enat : (F.card : ℕ∞) ≤ 2 ^ (n / 2) := by
    have hinj : (F.image List.ofFn).card = F.card :=
      Finset.card_image_of_injective F List.ofFn_injective
    calc
      (F.card : ℕ∞) = ((F.image List.ofFn).card : ℕ∞) := by rw [hinj]
      _ = (((F.image List.ofFn : Finset (List Bool)) : Set (List Bool)).encard) := by
            rw [Set.encard_coe_eq_coe_finsetCard]
      _ ≤ {w : List Bool | (qKtRho G α w [] : ℝ) ≤ (n : ℝ) / 2}.encard :=
            Set.encard_le_encard hsub
      _ ≤ 2 ^ (n / 2) := henc
  have hcard_nat : F.card ≤ 2 ^ (n / 2) := by exact_mod_cast hcard_enat
  have hcard_real : (F.card : ℝ) ≤ (2 : ℝ) ^ (n / 2) := by exact_mod_cast hcard_nat
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  calc
    (F.card : ℝ) / 2 ^ n ≤ (2 : ℝ) ^ (n / 2) / (2 : ℝ) ^ n :=
      div_le_div_of_nonneg_right hcard_real hpos.le
    _ = (2 : ℝ) ^ (((n / 2 : ℕ) : ℤ) - n) := by
      rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, zpow_natCast]

end QuantumKtSoI_Lemma46_Aux

theorem solution (G : GlueRoutines) (α : ℝ) (hα₁ : 1 / 2 < α) (hα₂ : α ≤ 1) :
    (∀ s : ℝ, 0 ≤ s → ∀ u : List Bool,
        {w : List Bool | (qKtRho G α w u : ℝ) ≤ s}.encard ≤ 2 ^ ⌊s⌋₊) ∧
      (∀ s : ℝ, 0 ≤ s → {w : List Bool | (qKtRho G α w [] : ℝ) ≤ s}.encard ≤ 2 ^ ⌊s⌋₊) ∧
      ∀ n : ℕ,
        ((Finset.univ.filter fun r : Fin n → Bool =>
            (qKtRho G α (List.ofFn r) [] : ℝ) ≤ (n : ℝ) / 2).card : ℝ) / 2 ^ n ≤
          (2 : ℝ) ^ (((n / 2 : ℕ) : ℤ) - n) :=
  ⟨QuantumKtSoI_Lemma46_Aux.encard_qKtRho_le G hα₁ hα₂,
   fun s hs => QuantumKtSoI_Lemma46_Aux.encard_qKtRho_le G hα₁ hα₂ s hs [],
   QuantumKtSoI_Lemma46_Aux.prob_random_le G hα₁ hα₂⟩
