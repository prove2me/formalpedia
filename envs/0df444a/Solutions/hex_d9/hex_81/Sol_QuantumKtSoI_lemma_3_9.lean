-- Prove2me | solution 1 for QuantumKtSoI.lemma_3_9
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-01T17:38:28.559886+00:00
-- url     : https://prove2.me/submissions/0a1328a1-0586-4ccb-9ff2-5db21603760e

import Mathlib
import Definitions.hex_1f.hex_f1.Def_QuantumKtSoI_qKt
import Definitions.hex_1c.hex_fc.Def_QuantumKtSoI_RunSafe
import Theorems.hex_3e.hex_40.Thm_QuantumKtSoI_gateSafe_record_law
import Theorems.hex_31.hex_c1.Thm_QuantumKtSoI_desc_runSafe

open Classical
open QuantumKtSoI

namespace QuantumKtSoI_Lemma39_Aux

/-! ## Section 1: Imported Record-Law & Output-Tape Shorthands -/

section Helpers

variable {M : Machine}

lemma sqNorm_step_proj (hM : GateSafe M) (φ : M.Config →₀ ℂ) (r : M.Record) :
    M.sqNorm (M.step (M.proj r φ)) = M.sqNorm (M.proj r φ) :=
  (gateSafe_record_law hM).1 φ r

lemma sum_sqNorm_recSeqs (hM : GateSafe M) (x : List Bool) (s : ℕ) :
    ∑ ρ ∈ M.recSeqs x s, M.sqNorm (M.branch x ρ) = 1 :=
  (gateSafe_record_law hM).2.2.2.1 x s

lemma classicalAgree_step_proj (hM : GateSafe M) {v : M.Config →₀ ℂ}
    (hv : ClassicalAgree v) (r : M.Record) :
    ClassicalAgree (M.step (M.proj r v)) :=
  (gateSafe_record_law hM).2.2.2.2.1 v hv r

lemma branch_classicalAgree (hM : GateSafe M) (x : List Bool) (ρ : List M.Record) :
    ClassicalAgree (M.branch x ρ) :=
  (gateSafe_record_law hM).2.2.2.2.2 x ρ

lemma sqNorm_nonneg (v : M.Config →₀ ℂ) : 0 ≤ M.sqNorm v := by
  unfold Machine.sqNorm Finsupp.sum
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma sqNorm_eq_zero_iff (v : M.Config →₀ ℂ) : M.sqNorm v = 0 ↔ v = 0 := by
  constructor
  · intro h
    unfold Machine.sqNorm Finsupp.sum at h
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)] at h
    ext C
    by_cases hC : C ∈ v.support
    · have := h C hC; simp at this; exact this
    · exact Finsupp.notMem_support_iff.mp hC
  · rintro rfl; simp [Machine.sqNorm]

lemma branch_append_singleton (x : List Bool) (ρ : List M.Record) (r : M.Record) :
    M.branch x (ρ ++ [r]) = M.step (M.proj r (M.branch x ρ)) := by
  simp [Machine.branch, List.foldl_append]

lemma mem_recSeqs_of_branch_ne_zero (x : List Bool) (ρ : List M.Record)
    (h : M.branch x ρ ≠ 0) : ρ ∈ M.recSeqs x ρ.length := by
  induction ρ using List.reverseRecOn with
  | nil => simp [Machine.recSeqs, Machine.extSeqs]
  | append_singleton ρ r ih =>
      have hprev : M.branch x ρ ≠ 0 := by
        intro h0
        rw [branch_append_singleton, h0] at h
        simp [Machine.proj, Finsupp.filter_zero] at h
      have hmem : ρ ∈ M.recSeqs x ρ.length := ih hprev
      have hr : r ∈ M.nextRecords x ρ := by
        have hproj : M.proj r (M.branch x ρ) ≠ 0 := by
          intro h0; rw [branch_append_singleton, h0, map_zero] at h; exact h rfl
        obtain ⟨C, hC⟩ := Finsupp.support_nonempty_iff.mpr hproj
        have hC' : M.branch x ρ C ≠ 0 ∧ C.record = r := by
          simpa [Machine.proj, Finsupp.mem_support_iff] using hC
        exact Finset.mem_image.mpr ⟨C, Finsupp.mem_support_iff.mpr hC'.1, hC'.2⟩
      simp only [List.length_append, List.length_singleton, Machine.recSeqs, Machine.extSeqs]
      exact Finset.mem_biUnion.mpr ⟨ρ, hmem, Finset.mem_image.mpr ⟨r, hr, rfl⟩⟩

lemma mem_support_step_exists (v : M.Config →₀ ℂ) {C : M.Config}
    (hC : C ∈ (M.step v).support) :
    ∃ D ∈ v.support, C ∈ D.stepBasis.support := by
  by_contra h; push Not at h
  have hzero : (M.step v) C = 0 := by
    have hstep : M.step v = ∑ D ∈ v.support, v D • D.stepBasis := by
      simp [Machine.step, Finsupp.linearCombination_apply, Finsupp.sum]
    rw [hstep, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun D hD => ?_
    simp [Finsupp.notMem_support_iff.mp (h D hD)]
  exact Finsupp.mem_support_iff.mp hC hzero

lemma mem_support_proj {v : M.Config →₀ ℂ} {r : M.Record} {D : M.Config}
    (hD : D ∈ (M.proj r v).support) : D ∈ v.support ∧ D.record = r := by
  have h := Finsupp.mem_support_iff.mp hD
  simp only [Machine.proj, Finsupp.filter_apply] at h
  split_ifs at h with hr
  · exact ⟨Finsupp.mem_support_iff.mpr h, hr⟩
  · exact absurd rfl h

lemma record_fn_iff (C : M.Config) (p : M.Q) :
    C.record = Machine.Record.fn p ↔ M.isFinal C.state = true ∧ C.state = p := by
  unfold Machine.Config.record; split_ifs with h1 <;> simp [h1]

lemma outTapeOK_output_props {s : ℕ} (C : M.Config) (hc : OutTapeOK s (C.cont M.outT)) :
    C.output.length ≤ s ∧ OutputShaped C.output (C.cont M.outT) := by
  set S : Set ℕ :=
    {k : ℕ | ∀ i < k, C.cont M.outT ((i : ℤ) + 1) = Sym.b0 ∨ C.cont M.outT ((i : ℤ) + 1) = Sym.b1}
  have hS0 : 0 ∈ S := fun i hi => absurd hi (Nat.not_lt_zero _)
  have hSbdd : ∀ k ∈ S, k ≤ s := by
    intro k hk
    by_contra hgt; push Not at hgt
    have hs := hk s hgt
    have hbl : C.cont M.outT ((s : ℤ) + 1) = Sym.blank := hc.2.2 _ (Or.inr (by omega))
    rw [hbl] at hs; rcases hs with h' | h' <;> cases h'
  have hBdd : BddAbove S := ⟨s, fun k hk => hSbdd k hk⟩
  have hmem : C.outLen ∈ S := by
    change sSup S ∈ S; exact Nat.sSup_mem ⟨0, hS0⟩ hBdd
  have hle : C.outLen ≤ s := hSbdd C.outLen hmem
  have hnot : ¬(C.cont M.outT ((C.outLen : ℤ) + 1) = Sym.b0 ∨
      C.cont M.outT ((C.outLen : ℤ) + 1) = Sym.b1) := by
    intro hbit
    have hsucc : C.outLen + 1 ∈ S := by
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact hmem i hlt
      · exact hbit
    have hle' : C.outLen + 1 ≤ C.outLen := le_csSup hBdd hsucc
    omega
  have hlen : C.output.length = C.outLen := by simp [Machine.Config.output]
  refine ⟨by rw [hlen]; exact hle, hc.1, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [hlen] at hi
    have hget : C.output.getD i false = decide (C.cont M.outT ((i : ℤ) + 1) = Sym.b1) := by
      simp [Machine.Config.output, List.getD_eq_getElem?_getD, hi]
    rw [hget]
    rcases hmem i hi with h0 | h1
    · simp [h0, Sym.ofBit]
    · simp [h1, Sym.ofBit]
  · rw [hlen]
    rcases hc.2.1 ((C.outLen : ℤ) + 1) (by omega) with h0 | h1 | hb
    · exact absurd (Or.inl h0) hnot
    · exact absurd (Or.inr h1) hnot
    · exact hb
  · intro j hj; exact hc.2.1 j (by omega)
  · intro j hj; exact hc.2.2 j (Or.inl hj)

lemma config_output_of_stringTape (C : M.Config) (w : List Bool)
    (hw : C.cont M.outT = stringTape w) : C.output = w := by
  have hlen : C.outLen = w.length := by
    set S : Set ℕ :=
      {k : ℕ | ∀ i < k, C.cont M.outT ((i : ℤ) + 1) = Sym.b0 ∨ C.cont M.outT ((i : ℤ) + 1) = Sym.b1}
    have hmem : w.length ∈ S := by
      intro i hi
      rw [hw]; simp only [stringTape]
      have h1 : ((i : ℤ) + 1) ≠ 0 := by omega
      have h2 : 1 ≤ ((i : ℤ) + 1) ∧ ((i : ℤ) + 1) ≤ w.length := by omega
      rw [if_neg h1, if_pos h2]
      cases w.getD (((i : ℤ) + 1) - 1).toNat false <;> simp [Sym.ofBit]
    have hbdd : ∀ k ∈ S, k ≤ w.length := by
      intro k hk
      by_contra hgt; push Not at hgt
      have hs := hk w.length hgt
      have hbl : C.cont M.outT ((w.length : ℤ) + 1) = Sym.blank := by
        rw [hw]; simp only [stringTape]
        have h1 : ((w.length : ℤ) + 1) ≠ 0 := by omega
        have h2 : ¬(1 ≤ ((w.length : ℤ) + 1) ∧ ((w.length : ℤ) + 1) ≤ w.length) := by omega
        rw [if_neg h1, if_neg h2]
      rw [hbl] at hs; rcases hs with h' | h' <;> cases h'
    exact le_antisymm (csSup_le ⟨w.length, hmem⟩ hbdd) (le_csSup ⟨w.length, hbdd⟩ hmem)
  apply List.ext_getElem
  · simp [Machine.Config.output, hlen]
  · intro i hi₁ hi₂
    simp only [Machine.Config.output, List.getElem_ofFn, hw, stringTape]
    have h1 : ((i : ℤ) + 1) ≠ 0 := by omega
    have h2 : 1 ≤ ((i : ℤ) + 1) ∧ ((i : ℤ) + 1) ≤ w.length := by omega
    rw [if_neg h1, if_pos h2]
    have hidx : (((i : ℤ) + 1) - 1).toNat = i := by omega
    rw [hidx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₂]
    cases w[i] <;> simp [Sym.ofBit]

lemma rstep_none_iterate {n : ℕ} (ρ : Routine n) (c : RTape n ρ.nWork → ℤ → Sym)
    (h : RTape n ρ.nWork → ℤ) (m : ℕ) :
    ρ.rstep^[m] (none, c, h) = (none, c, h) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply, Routine.rstep, ih]

lemma rstep_eq_of_none {n : ℕ} (ρ : Routine n) (init : ρ.Conf) {j N : ℕ}
    (hj : (ρ.rstep^[j] init).1 = none) (hle : j ≤ N) :
    ρ.rstep^[N] init = ρ.rstep^[j] init := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [add_comm, Function.iterate_add_apply]
  rcases hcfg : ρ.rstep^[j] init with ⟨st, c, h⟩
  simp only [hcfg] at hj; subst hj
  exact rstep_none_iterate ρ c h k

lemma config_ext {C₁ C₂ : M.Config}
    (hs : C₁.state = C₂.state) (hc : ∀ t j, C₁.cont t j = C₂.cont t j)
    (hh : ∀ t, C₁.head t = C₂.head t) : C₁ = C₂ := by
  cases C₁; cases C₂; simp only at hs hc hh; subst hs
  congr 1
  · funext t j; exact hc t j
  · funext t; exact hh t

end Helpers

/-! ## Section 2: Embeddings, `preOf`, and `GateSafe` for `seqMachine` -/

section SeqBasic

variable {M₁ M₂ : Machine} {α : Routine 2} {β : Routine 3}

lemma preOf_apply {A T : Type} {e : A → T} (he : Function.Injective e) (a : A) :
    preOf e (e a) = some a := by
  unfold preOf
  have hex : ∃ x, e x = e a := ⟨a, rfl⟩
  rw [dif_pos hex]
  exact congrArg some (he hex.choose_spec)

lemma preOf_eq_some_iff {A T : Type} {e : A → T} (he : Function.Injective e) (t : T) (a : A) :
    preOf e t = some a ↔ t = e a := by
  constructor
  · intro h
    unfold preOf at h
    split_ifs at h with hex
    injection h with ha
    rw [← ha, hex.choose_spec]
  · rintro rfl; exact preOf_apply he a

lemma preOf_eq_none_iff {A T : Type} {e : A → T} (t : T) :
    preOf e t = none ↔ ∀ a, e a ≠ t := by
  unfold preOf
  split_ifs with hex
  · simp only [false_iff, not_forall, not_not]; exact hex
  · simp only [true_iff]; push Not at hex; exact hex

lemma seqE₁_inj : Function.Injective (seqE₁ M₁ M₂ α β) := by
  intro s₁ s₂ h
  unfold seqE₁ SeqT.inp at h
  by_cases h1 : s₁ = M₁.inT <;> by_cases h2 : s₂ = M₁.inT
  · rw [h1, h2]
  · rw [dif_pos h1, dif_neg h2] at h; cases h
  · rw [dif_neg h1, dif_pos h2] at h; cases h
  · rw [dif_neg h1, dif_neg h2] at h
    injection h with h1'; injection h1' with h2'; injection h2' with h3'
    exact congrArg Subtype.val h3'

lemma seqE₂_inj : Function.Injective (seqE₂ M₁ M₂ α β) := by
  intro s₁ s₂ h
  unfold seqE₂ at h
  injection h with h1; injection h1 with h2; injection h2 with h3; injection h3 with h4

lemma seqP₁_seqE₁ (s : M₁.T) : seqP₁ M₁ M₂ α β (seqE₁ M₁ M₂ α β s) = some s := by
  unfold seqE₁ SeqT.inp
  split_ifs with h
  · subst h; rfl
  · rfl

lemma seqP₁_eq_some_iff (t : SeqT M₁ M₂ α β) (s : M₁.T) :
    seqP₁ M₁ M₂ α β t = some s ↔ t = seqE₁ M₁ M₂ α β s := by
  constructor
  · intro h
    rcases t with u | u | ⟨s', hs'⟩ | s₂ | i | i
    · simp only [seqP₁, Option.some.injEq] at h; subst h; simp [seqE₁, SeqT.inp]
    · cases h
    · simp only [seqP₁, Option.some.injEq] at h; subst h; simp [seqE₁, hs']
    · cases h
    · cases h
    · cases h
  · rintro rfl; exact seqP₁_seqE₁ s

lemma seqP₂_seqE₂ (s : M₂.T) : seqP₂ M₁ M₂ α β (seqE₂ M₁ M₂ α β s) = some s := rfl

lemma seqP₂_eq_some_iff (t : SeqT M₁ M₂ α β) (s : M₂.T) :
    seqP₂ M₁ M₂ α β t = some s ↔ t = seqE₂ M₁ M₂ α β s := by
  constructor
  · intro h
    rcases t with u | u | s₁ | s₂ | i | i <;> simp only [seqP₂] at h
    · cases h
    · cases h
    · cases h
    · injection h with hs; subst hs; rfl
    · cases h
    · cases h
  · rintro rfl; rfl

lemma seqP₁_seqE₂ (s : M₂.T) : seqP₁ M₁ M₂ α β (seqE₂ M₁ M₂ α β s) = none := rfl

lemma seqP₂_seqE₁ (s : M₁.T) : seqP₂ M₁ M₂ α β (seqE₁ M₁ M₂ α β s) = none := by
  unfold seqE₁ SeqT.inp; split_ifs <;> rfl

lemma seqE₁_ne_seqE₂ (s₁ : M₁.T) (s₂ : M₂.T) :
    seqE₁ M₁ M₂ α β s₁ ≠ seqE₂ M₁ M₂ α β s₂ := by
  intro h; have := congrArg (seqP₂ M₁ M₂ α β) h
  rw [seqP₂_seqE₁, seqP₂_seqE₂] at this; cases this

lemma seqEα_inj (hio₁ : M₁.inT ≠ M₁.outT) : Function.Injective (seqEα M₁ M₂ α β) := by
  intro a b h
  cases a with
  | src i =>
      cases b with
      | src j => fin_cases i <;> fin_cases j <;> simp [seqEα, seqE₁, SeqT.inp, hio₁.symm] at h ⊢
      | tgt => fin_cases i <;> simp [seqEα, seqE₁, seqE₂, SeqT.inp, hio₁.symm] at h
      | wk j => fin_cases i <;> simp [seqEα, seqE₁, SeqT.inp, hio₁.symm] at h
  | tgt =>
      cases b with
      | src j => fin_cases j <;> simp [seqEα, seqE₁, seqE₂, SeqT.inp, hio₁.symm] at h
      | tgt => rfl
      | wk j => simp [seqEα, seqE₂] at h
  | wk i =>
      cases b with
      | src j => fin_cases j <;> simp [seqEα, seqE₁, SeqT.inp, hio₁.symm] at h
      | tgt => simp [seqEα, seqE₂] at h
      | wk j =>
          simp only [seqEα] at h
          injection h with h1; injection h1 with h2; injection h2 with h3
          injection h3 with h4; injection h4 with h5; rw [h5]

lemma seqEβ_inj (hio₁ : M₁.inT ≠ M₁.outT) : Function.Injective (seqEβ M₁ M₂ α β) := by
  intro a b h
  cases a with
  | src i =>
      cases b with
      | src j => fin_cases i <;> fin_cases j <;> simp [seqEβ, seqE₁, seqE₂, SeqT.inp, hio₁.symm] at h ⊢
      | tgt => fin_cases i <;> simp [seqEβ, seqE₁, seqE₂, SeqT.inp, SeqT.out, hio₁.symm] at h
      | wk j => fin_cases i <;> simp [seqEβ, seqE₁, seqE₂, SeqT.inp, hio₁.symm] at h
  | tgt =>
      cases b with
      | src j => fin_cases j <;> simp [seqEβ, seqE₁, seqE₂, SeqT.inp, SeqT.out, hio₁.symm] at h
      | tgt => rfl
      | wk j => simp [seqEβ, SeqT.out] at h
  | wk i =>
      cases b with
      | src j => fin_cases j <;> simp [seqEβ, seqE₁, seqE₂, SeqT.inp, hio₁.symm] at h
      | tgt => simp [seqEβ, SeqT.out] at h
      | wk j =>
          simp only [seqEβ] at h
          injection h with h1; injection h1 with h2; injection h2 with h3
          injection h3 with h4; injection h4 with h5; rw [h5]

lemma seqKind_seqE₁ (hin₁ : M₁.kind M₁.inT = TapeKind.classical) (s : M₁.T) :
    seqKind M₁ M₂ α β (seqE₁ M₁ M₂ α β s) = M₁.kind s := by
  unfold seqE₁ SeqT.inp
  split_ifs with h
  · subst h; exact hin₁.symm
  · rfl

lemma seqKind_seqE₂ (s : M₂.T) :
    seqKind M₁ M₂ α β (seqE₂ M₁ M₂ α β s) = M₂.kind s := rfl

lemma seqKind_seqEα (h₁ : RunSafe M₁) (h₂ : RunSafe M₂) (t : RTape 2 α.nWork) :
    seqKind M₁ M₂ α β (seqEα M₁ M₂ α β t) = TapeKind.classical := by
  cases t with
  | src i =>
      fin_cases i
      · rfl
      · change seqKind M₁ M₂ α β (seqE₁ M₁ M₂ α β M₁.outT) = TapeKind.classical
        rw [seqKind_seqE₁ h₁.in_kind, h₁.out_kind]
  | tgt =>
      change seqKind M₁ M₂ α β (seqE₂ M₁ M₂ α β M₂.inT) = TapeKind.classical
      rw [seqKind_seqE₂, h₂.in_kind]
  | wk _ => rfl

lemma seqKind_seqEβ (h₁ : RunSafe M₁) (h₂ : RunSafe M₂) (t : RTape 3 β.nWork) :
    seqKind M₁ M₂ α β (seqEβ M₁ M₂ α β t) = TapeKind.classical := by
  cases t with
  | src i =>
      fin_cases i
      · rfl
      · change seqKind M₁ M₂ α β (seqE₁ M₁ M₂ α β M₁.outT) = TapeKind.classical
        rw [seqKind_seqE₁ h₁.in_kind, h₁.out_kind]
      · change seqKind M₁ M₂ α β (seqE₂ M₁ M₂ α β M₂.outT) = TapeKind.classical
        rw [seqKind_seqE₂, h₂.out_kind]
  | tgt => rfl
  | wk _ => rfl

lemma seqMachine_gateSafe (h₁ : RunSafe M₁) (h₂ : RunSafe M₂) :
    GateSafe (seqMachine M₁ M₂ α β) where
  gate_inj := fun p hp => by
    rcases p with q₁ | rα | q₂ | rβ | u
    · exact seqE₁_inj.comp (h₁.gate_inj q₁.1 ⟨q₁.2, hp.2⟩)
    · simp [Machine.IsGateState, seqMachine] at hp
    · exact seqE₂_inj.comp (h₂.gate_inj q₂.1 ⟨q₂.2, hp.2⟩)
    · simp [Machine.IsGateState, seqMachine] at hp
    · simp [Machine.IsGateState, seqMachine] at hp
  gate_qubit := fun p hp i => by
    rcases p with q₁ | rα | q₂ | rβ | u
    · change seqKind M₁ M₂ α β (seqE₁ M₁ M₂ α β (M₁.gtapes q₁.1 i)) = TapeKind.qubit
      rw [seqKind_seqE₁ h₁.in_kind, h₁.gate_qubit q₁.1 ⟨q₁.2, hp.2⟩ i]
    · simp [Machine.IsGateState, seqMachine] at hp
    · exact h₂.gate_qubit q₂.1 ⟨q₂.2, hp.2⟩ i
    · simp [Machine.IsGateState, seqMachine] at hp
    · simp [Machine.IsGateState, seqMachine] at hp

end SeqBasic

/-! ## Section 3: Minimal Halting Prefixes (`trimHalting`) -/

section TrimHalting

variable {M : Machine}

lemma branch_append (x : List Bool) (ρ₁ ρ₂ : List M.Record) :
    M.branch x (ρ₁ ++ ρ₂) = ρ₂.foldl (fun v r => M.step (M.proj r v)) (M.branch x ρ₁) := by
  simp [Machine.branch, List.foldl_append]

lemma step_proj_fn_of_final {v : M.Config →₀ ℂ} {q : M.Q} (hq : M.isFinal q = true)
    (hall : ∀ C ∈ v.support, C.state = q) :
    M.step (M.proj (Machine.Record.fn q) v) = v := by
  have hproj : M.proj (Machine.Record.fn q) v = v := by
    ext C
    simp only [Machine.proj, Finsupp.filter_apply]
    by_cases hC : C ∈ v.support
    · have hst := hall C hC
      have hrec : C.record = Machine.Record.fn q := (record_fn_iff C q).mpr ⟨hst ▸ hq, hst⟩
      simp [hrec]
    · simp [Finsupp.notMem_support_iff.mp hC]
  rw [hproj]
  ext C
  have hstep : M.step v = ∑ D ∈ v.support, v D • D.stepBasis := by
    simp [Machine.step, Finsupp.linearCombination_apply, Finsupp.sum]
  rw [hstep, Finsupp.finsetSum_apply]
  have hterm : ∀ D ∈ v.support, (v D • D.stepBasis) C = if D = C then v D else 0 := by
    intro D hD
    have hst : M.isFinal D.state = true := hall D hD ▸ hq
    simp [Machine.Config.stepBasis, hst, Finsupp.single_apply, eq_comm]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with hC
  · rfl
  · exact (Finsupp.notMem_support_iff.mp hC).symm

lemma step_proj_ne_fn_of_final {v : M.Config →₀ ℂ} {q : M.Q} (hq : M.isFinal q = true)
    (hall : ∀ C ∈ v.support, C.state = q) {r : M.Record} (hr : r ≠ Machine.Record.fn q) :
    M.proj r v = 0 := by
  ext C
  simp only [Machine.proj, Finsupp.filter_apply, Finsupp.coe_zero, Pi.zero_apply]
  by_cases hC : C ∈ v.support
  · have hst := hall C hC
    have hrec : C.record = Machine.Record.fn q := (record_fn_iff C q).mpr ⟨hst ▸ hq, hst⟩
    rw [if_neg (by rw [hrec]; exact hr.symm)]
  · simp [Finsupp.notMem_support_iff.mp hC]

lemma foldl_step_proj_zero (l : List M.Record) :
    l.foldl (fun v r => M.step (M.proj r v)) 0 = 0 := by
  induction l with
  | nil => rfl
  | cons r l ih =>
      simp only [List.foldl_cons]
      have : M.step (M.proj r 0) = 0 := by simp [Machine.proj, Finsupp.filter_zero]
      rw [this]; exact ih

lemma branch_final_suffix (x : List Bool) (ρ₁ ρ₂ : List M.Record)
    (hne : M.branch x (ρ₁ ++ ρ₂) ≠ 0) {q : M.Q} (hq : M.isFinal q = true)
    (hall : ∀ C ∈ (M.branch x ρ₁).support, C.state = q) :
    M.branch x (ρ₁ ++ ρ₂) = M.branch x ρ₁ ∧ ρ₂ = List.replicate ρ₂.length (Machine.Record.fn q) := by
  induction ρ₂ using List.reverseRecOn with
  | nil => simp
  | append_singleton ρ₂ r ih =>
      rw [← List.append_assoc, branch_append_singleton] at hne ⊢
      have hne' : M.branch x (ρ₁ ++ ρ₂) ≠ 0 := by
        intro h0; rw [h0] at hne; simp [Machine.proj, Finsupp.filter_zero] at hne
      obtain ⟨hb, hrep⟩ := ih hne'
      rw [hb] at hne ⊢
      have hr : r = Machine.Record.fn q := by
        by_contra hne_r
        rw [step_proj_ne_fn_of_final hq hall hne_r, map_zero] at hne
        exact hne rfl
      subst hr
      refine ⟨step_proj_fn_of_final hq hall, ?_⟩
      rw [List.length_append, List.length_singleton, List.replicate_succ', ← hrep]

noncomputable def minHaltLen (M : Machine) (x : List Bool) (ρ : List M.Record) : ℕ :=
  if h : ∃ j ≤ ρ.length, ∀ C ∈ (M.branch x (ρ.take j)).support, M.isFinal C.state = true
  then Nat.find h
  else ρ.length

noncomputable def trimHalting (M : Machine) (x : List Bool) (ρ : List M.Record) : List M.Record :=
  ρ.take (minHaltLen M x ρ)

lemma trimHalting_props (hM : GateSafe M) (x : List Bool) (ρ : List M.Record)
    (hne : M.branch x ρ ≠ 0)
    (hfin : ∀ C ∈ (M.branch x ρ).support, M.isFinal C.state = true) :
    let ρ₀ := trimHalting M x ρ
    ρ₀.length ≤ ρ.length ∧
    M.branch x ρ₀ = M.branch x ρ ∧
    (∀ C ∈ (M.branch x ρ₀).support, M.isFinal C.state = true) ∧
    (∀ j < ρ₀.length, ∀ C ∈ (M.branch x (ρ₀.take j)).support, M.isFinal C.state = false) ∧
    (∃ q : M.Q, M.isFinal q = true ∧
      (∀ C ∈ (M.branch x ρ₀).support, C.state = q) ∧
      ρ = ρ₀ ++ List.replicate (ρ.length - ρ₀.length) (Machine.Record.fn q)) := by
  have hex : ∃ j ≤ ρ.length, ∀ C ∈ (M.branch x (ρ.take j)).support, M.isFinal C.state = true :=
    ⟨ρ.length, le_rfl, by simpa using hfin⟩
  have hlen_def : minHaltLen M x ρ = Nat.find hex := dif_pos hex
  set k := Nat.find hex
  have hk_spec : k ≤ ρ.length ∧ ∀ C ∈ (M.branch x (ρ.take k)).support, M.isFinal C.state = true :=
    Nat.find_spec hex
  have hρ_eq : ρ = ρ.take k ++ ρ.drop k := (List.take_append_drop k ρ).symm
  have hne_k : M.branch x (ρ.take k) ≠ 0 := by
    intro h0
    have : M.branch x ρ = 0 := by
      rw [hρ_eq, branch_append, h0]; exact foldl_step_proj_zero (ρ.drop k)
    exact hne this
  obtain ⟨C₀, hC₀⟩ := Finsupp.support_nonempty_iff.mpr hne_k
  set q := C₀.state
  have hq : M.isFinal q = true := hk_spec.2 C₀ hC₀
  have hall_q : ∀ C ∈ (M.branch x (ρ.take k)).support, C.state = q := fun C hC =>
    (branch_classicalAgree hM x (ρ.take k) C hC C₀ hC₀).1
  have hne_app : M.branch x (ρ.take k ++ ρ.drop k) ≠ 0 := by rwa [← hρ_eq]
  obtain ⟨hb_eq, hrep⟩ := branch_final_suffix x (ρ.take k) (ρ.drop k) hne_app hq hall_q
  rw [← hρ_eq] at hb_eq
  have htake_len : (ρ.take k).length = k := List.length_take_of_le hk_spec.1
  have hdrop_len : (ρ.drop k).length = ρ.length - k := List.length_drop
  dsimp only
  rw [trimHalting, hlen_def]
  refine ⟨by rw [htake_len]; exact hk_spec.1, hb_eq.symm, hk_spec.2, ?_,
    ⟨q, hq, hall_q, ?_⟩⟩
  · intro j hj C hC
    rw [htake_len] at hj
    have hlt : j < k := hj
    have htake : (ρ.take k).take j = ρ.take j := List.take_take.trans (by rw [min_eq_left (le_of_lt hlt)])
    rw [htake] at hC
    by_contra hnotf
    have htf : M.isFinal C.state = true := by
      cases h : M.isFinal C.state
      · exact absurd h hnotf
      · rfl
    have hall_j : ∀ C' ∈ (M.branch x (ρ.take j)).support, M.isFinal C'.state = true := by
      intro C' hC'
      rw [(branch_classicalAgree hM x (ρ.take j) C' hC' C hC).1]; exact htf
    exact Nat.find_min hex hlt ⟨le_trans (le_of_lt hlt) hk_spec.1, hall_j⟩
  · rw [htake_len, ← hdrop_len, ← hrep]; exact hρ_eq

lemma trimHalting_inj (hM : GateSafe M) (x : List Bool) (s : ℕ)
    {ρ₁ ρ₂ : List M.Record} (hl₁ : ρ₁.length = s) (hl₂ : ρ₂.length = s)
    (hne₁ : M.branch x ρ₁ ≠ 0) (hne₂ : M.branch x ρ₂ ≠ 0)
    (hf₁ : ∀ C ∈ (M.branch x ρ₁).support, M.isFinal C.state = true)
    (hf₂ : ∀ C ∈ (M.branch x ρ₂).support, M.isFinal C.state = true)
    (heq : trimHalting M x ρ₁ = trimHalting M x ρ₂) : ρ₁ = ρ₂ := by
  obtain ⟨_, hb₁, _, _, q₁, _, hq₁, hrep₁⟩ := trimHalting_props hM x ρ₁ hne₁ hf₁
  obtain ⟨_, hb₂, _, _, q₂, _, hq₂, hrep₂⟩ := trimHalting_props hM x ρ₂ hne₂ hf₂
  have hne₀ : M.branch x (trimHalting M x ρ₁) ≠ 0 := by rw [hb₁]; exact hne₁
  obtain ⟨C, hC⟩ := Finsupp.support_nonempty_iff.mpr hne₀
  have hqeq : q₁ = q₂ := (hq₁ C hC).symm.trans (hq₂ C (heq ▸ hC))
  rw [hrep₁, hrep₂, heq, hl₁, hl₂, hqeq]

end TrimHalting

/-! ## Section 4: Phase 1 (`lift₁`) -/

section Phase1

variable (M₁ M₂ : Machine) (α : Routine 2) (β : Routine 3)

noncomputable def lift₁ (C₁ : M₁.Config) : (seqMachine M₁ M₂ α β).Config where
  state := seqν₁ M₁ M₂ α β C₁.state
  cont := fun t =>
    match seqP₁ M₁ M₂ α β t with
    | some s => C₁.cont s
    | none => fun j => if j = 0 then Sym.mark else (seqMachine M₁ M₂ α β).blankOf t
  head := fun t =>
    match seqP₁ M₁ M₂ α β t with
    | some s => C₁.head s
    | none => 0

noncomputable def liftRec₁ (r : M₁.Record) : (seqMachine M₁ M₂ α β).Record :=
  match r with
  | .cl p σ =>
      if h : M₁.isFinal p = false then
        Machine.Record.cl (Sum.inl ⟨p, h⟩)
          (fun t => match seqP₁ M₁ M₂ α β t with
            | some s => if s ∈ M₁.act p then σ s else Sym.blank
            | none => Sym.blank)
      else Machine.Record.fn (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))
  | .gt p =>
      if h : M₁.isFinal p = false then Machine.Record.gt (Sum.inl ⟨p, h⟩)
      else Machine.Record.fn (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))
  | .fn _ => Machine.Record.fn (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))

variable {M₁ M₂ α β}

lemma lift₁_cont_seqE₁ (C₁ : M₁.Config) (s : M₁.T) :
    (lift₁ M₁ M₂ α β C₁).cont (seqE₁ M₁ M₂ α β s) = C₁.cont s := by
  simp [lift₁, seqP₁_seqE₁]

lemma lift₁_head_seqE₁ (C₁ : M₁.Config) (s : M₁.T) :
    (lift₁ M₁ M₂ α β C₁).head (seqE₁ M₁ M₂ α β s) = C₁.head s := by
  simp [lift₁, seqP₁_seqE₁]

lemma lift₁_initConfig (h₁ : RunSafe M₁) (x : List Bool) :
    lift₁ M₁ M₂ α β (M₁.initConfig x) = (seqMachine M₁ M₂ α β).initConfig x := by
  apply config_ext
  · rfl
  · intro t j
    dsimp only [lift₁, Machine.initConfig]
    rcases hp : seqP₁ M₁ M₂ α β t with _ | s
    · have hne : t ≠ (seqMachine M₁ M₂ α β).inT := by intro h; rw [h] at hp; cases hp
      simp [hne]
    · have ht : t = seqE₁ M₁ M₂ α β s := (seqP₁_eq_some_iff t s).mp hp
      have hbl : (seqMachine M₁ M₂ α β).blankOf t = M₁.blankOf s := by
        rw [ht]; unfold Machine.blankOf
        change (if seqKind M₁ M₂ α β (seqE₁ M₁ M₂ α β s) = TapeKind.qubit then Sym.b0 else Sym.blank) = _
        rw [seqKind_seqE₁ h₁.in_kind]
      have hin_iff : (t = (seqMachine M₁ M₂ α β).inT) ↔ (s = M₁.inT) := by
        rw [ht]
        have : (seqMachine M₁ M₂ α β).inT = seqE₁ M₁ M₂ α β M₁.inT := by simp [seqMachine, seqE₁]
        rw [this]; exact seqE₁_inj.eq_iff
      simp only [hbl, hin_iff]
  · intro t
    dsimp only [lift₁, Machine.initConfig]
    cases seqP₁ M₁ M₂ α β t <;> rfl

lemma lift₁_inj_of_state_eq {C₁ C₁' : M₁.Config} (hs : C₁.state = C₁'.state)
    (h : lift₁ M₁ M₂ α β C₁ = lift₁ M₁ M₂ α β C₁') : C₁ = C₁' := by
  have hc : C₁.cont = C₁'.cont := by
    funext s
    simpa [lift₁_cont_seqE₁] using congr_fun (congrArg Machine.Config.cont h) (seqE₁ M₁ M₂ α β s)
  have hh : C₁.head = C₁'.head := by
    funext s
    simpa [lift₁_head_seqE₁] using congr_fun (congrArg Machine.Config.head h) (seqE₁ M₁ M₂ α β s)
  cases C₁; cases C₁'; simp only at hs hc hh; subst hs hc hh; rfl

lemma lift₁_mem_act_iff {q₁ : M₁.Q} (hq : M₁.isFinal q₁ = false) (t : (seqMachine M₁ M₂ α β).T) :
    t ∈ (seqMachine M₁ M₂ α β).act (Sum.inl ⟨q₁, hq⟩ : (seqMachine M₁ M₂ α β).Q) ↔
      ∃ s ∈ M₁.act q₁, (seqE₁ M₁ M₂ α β s : (seqMachine M₁ M₂ α β).T) = t := by
  change (t : SeqT M₁ M₂ α β) ∈ (M₁.act q₁).image (seqE₁ M₁ M₂ α β) ↔ _
  exact Finset.mem_image

lemma lift₁_mem_act_seqE₁ {q₁ : M₁.Q} (hq : M₁.isFinal q₁ = false) (s : M₁.T) :
    seqE₁ M₁ M₂ α β s ∈ (seqMachine M₁ M₂ α β).act (Sum.inl ⟨q₁, hq⟩) ↔ s ∈ M₁.act q₁ := by
  change seqE₁ M₁ M₂ α β s ∈ (M₁.act q₁).image (seqE₁ M₁ M₂ α β) ↔ s ∈ M₁.act q₁
  exact Finset.mem_image.trans ⟨fun ⟨s', hs', he⟩ => seqE₁_inj he ▸ hs', fun hs => ⟨s, hs, rfl⟩⟩

lemma lift₁_mask_eq {C₁ : M₁.Config} (hq : M₁.isFinal C₁.state = false) :
    (seqMachine M₁ M₂ α β).mask (Sum.inl ⟨C₁.state, hq⟩ : (seqMachine M₁ M₂ α β).Q)
        (lift₁ M₁ M₂ α β C₁).scanned =
      fun t => match seqP₁ M₁ M₂ α β t with
        | some s => if s ∈ M₁.act C₁.state then M₁.mask C₁.state C₁.scanned s else Sym.blank
        | none => Sym.blank := by
  funext t
  unfold Machine.mask
  rcases hp : seqP₁ M₁ M₂ α β t with _ | s
  · split_ifs with hmem
    · exfalso
      rcases Finset.mem_image.mp hmem with ⟨s, _, heq⟩
      rw [← heq, seqP₁_seqE₁] at hp; cases hp
    · rfl
  · have ht : t = seqE₁ M₁ M₂ α β s := (seqP₁_eq_some_iff t s).mp hp
    subst ht
    dsimp only
    by_cases hs : s ∈ M₁.act C₁.state
    · simp only [if_pos hs]
      split_ifs with hmem
      · change (lift₁ M₁ M₂ α β C₁).cont (seqE₁ M₁ M₂ α β s) ((lift₁ M₁ M₂ α β C₁).head (seqE₁ M₁ M₂ α β s)) = _
        rw [lift₁_cont_seqE₁, lift₁_head_seqE₁]; rfl
      · exact absurd ((lift₁_mem_act_seqE₁ hq s).mpr hs) hmem
    · simp only [if_neg hs]
      split_ifs with hmem
      · exact absurd ((lift₁_mem_act_seqE₁ hq s).mp hmem) hs
      · rfl

lemma lift₁_record {C₁ : M₁.Config} (hq : M₁.isFinal C₁.state = false) :
    (lift₁ M₁ M₂ α β C₁).record = liftRec₁ M₁ M₂ α β C₁.record := by
  have hst : (lift₁ M₁ M₂ α β C₁).state = (Sum.inl ⟨C₁.state, hq⟩ : (seqMachine M₁ M₂ α β).Q) := dif_pos hq
  have hsf : (seqMachine M₁ M₂ α β).isFinal (lift₁ M₁ M₂ α β C₁).state = false := by rw [hst]; rfl
  have hsg : (seqMachine M₁ M₂ α β).isGate (lift₁ M₁ M₂ α β C₁).state = M₁.isGate C₁.state := by rw [hst]; rfl
  have hsf' : ¬((seqMachine M₁ M₂ α β).isFinal (lift₁ M₁ M₂ α β C₁).state = true) := by simp [hsf]
  have hq' : ¬(M₁.isFinal C₁.state = true) := by simp [hq]
  unfold Machine.Config.record
  rw [if_neg hsf', if_neg hq', hsg]
  by_cases hg : M₁.isGate C₁.state = true
  · rw [if_pos hg, if_pos hg, hst]; simp [liftRec₁, hq]
  · rw [if_neg hg, if_neg hg, hst]
    simp only [liftRec₁, dif_pos hq]
    congr 1; exact lift₁_mask_eq hq

lemma lift₁_classicalNext {C₁ : M₁.Config} (hq : M₁.isFinal C₁.state = false) :
    (lift₁ M₁ M₂ α β C₁).classicalNext = lift₁ M₁ M₂ α β C₁.classicalNext := by
  set q : (seqMachine M₁ M₂ α β).Q := Sum.inl ⟨C₁.state, hq⟩
  have hst : (lift₁ M₁ M₂ α β C₁).state = q := dif_pos hq
  have hcomp_mask : M₁.mask C₁.state
      (((seqMachine M₁ M₂ α β).mask q (lift₁ M₁ M₂ α β C₁).scanned) ∘ seqE₁ M₁ M₂ α β) =
      M₁.mask C₁.state C₁.scanned := by
    funext s
    have hms := congr_fun (lift₁_mask_eq hq) (seqE₁ M₁ M₂ α β s)
    rw [seqP₁_seqE₁] at hms
    change (if s ∈ M₁.act C₁.state then
      (seqMachine M₁ M₂ α β).mask q (lift₁ M₁ M₂ α β C₁).scanned (seqE₁ M₁ M₂ α β s) else Sym.blank) =
      (if s ∈ M₁.act C₁.state then C₁.scanned s else Sym.blank)
    rw [hms]; unfold Machine.mask; dsimp only; split_ifs <;> rfl
  let out := M₁.δ C₁.state (M₁.mask C₁.state C₁.scanned)
  have hδ_eq : (seqMachine M₁ M₂ α β).δ (lift₁ M₁ M₂ α β C₁).state
      ((seqMachine M₁ M₂ α β).mask (lift₁ M₁ M₂ α β C₁).state (lift₁ M₁ M₂ α β C₁).scanned) =
      (seqν₁ M₁ M₂ α β out.1,
        fun t => match seqP₁ M₁ M₂ α β t with
          | some s => out.2.1 s
          | none => (seqMachine M₁ M₂ α β).mask q (lift₁ M₁ M₂ α β C₁).scanned t,
        fun t => match seqP₁ M₁ M₂ α β t with
          | some s => out.2.2 s
          | none => Move.N) := by
    rw [hst]
    change (seqν₁ M₁ M₂ α β (M₁.δ C₁.state (M₁.mask C₁.state
        ((seqMachine M₁ M₂ α β).mask q (lift₁ M₁ M₂ α β C₁).scanned ∘ seqE₁ M₁ M₂ α β))).1,
      fun t => match seqP₁ M₁ M₂ α β t with
        | some s => (M₁.δ C₁.state (M₁.mask C₁.state
            ((seqMachine M₁ M₂ α β).mask q (lift₁ M₁ M₂ α β C₁).scanned ∘ seqE₁ M₁ M₂ α β))).2.1 s
        | none => (seqMachine M₁ M₂ α β).mask q (lift₁ M₁ M₂ α β C₁).scanned t,
      fun t => match seqP₁ M₁ M₂ α β t with
        | some s => (M₁.δ C₁.state (M₁.mask C₁.state
            ((seqMachine M₁ M₂ α β).mask q (lift₁ M₁ M₂ α β C₁).scanned ∘ seqE₁ M₁ M₂ α β))).2.2 s
        | none => Move.N) = _
    rw [hcomp_mask]
  apply config_ext
  · dsimp only [Machine.Config.classicalNext]; rw [hδ_eq]; rfl
  · intro t j
    dsimp only [Machine.Config.classicalNext]
    rcases hp : seqP₁ M₁ M₂ α β t with _ | s
    · split_ifs with hmem
      · exfalso
        rw [hst] at hmem
        rcases Finset.mem_image.mp hmem with ⟨s, _, heq⟩
        rw [← heq, seqP₁_seqE₁] at hp; cases hp
      · simp [lift₁, hp]
    · have ht : t = seqE₁ M₁ M₂ α β s := (seqP₁_eq_some_iff t s).mp hp
      subst ht
      split_ifs with hmem
      · have hs : s ∈ M₁.act C₁.state := (lift₁_mem_act_seqE₁ hq s).mp (hst ▸ hmem)
        rw [hδ_eq]; dsimp only [lift₁]; simp only [seqP₁_seqE₁, if_pos hs]; rfl
      · have hs : s ∉ M₁.act C₁.state := fun h => hmem (hst ▸ (lift₁_mem_act_seqE₁ hq s).mpr h)
        dsimp only [lift₁]; simp only [seqP₁_seqE₁, if_neg hs]
  · intro t
    dsimp only [Machine.Config.classicalNext]
    rw [hδ_eq]; dsimp only [lift₁]
    rcases hp : seqP₁ M₁ M₂ α β t with _ | s
    · simp only [Move.toInt, add_zero]
    · rfl

lemma lift₁_writeBits (C₁ : M₁.Config) {a : ℕ} (tp : Fin a → M₁.T) (ζ' : Fin a → Bool) :
    (lift₁ M₁ M₂ α β C₁).writeBits (seqE₁ M₁ M₂ α β ∘ tp) ζ' =
      (lift₁ M₁ M₂ α β { C₁ with cont := C₁.writeBits tp ζ' }).cont := by
  have hfold : ∀ (l : List (Fin a)) (acc : M₁.T → ℤ → Sym),
      l.foldl (fun f i => Function.update f (seqE₁ M₁ M₂ α β (tp i))
          (Function.update (f (seqE₁ M₁ M₂ α β (tp i)))
            ((lift₁ M₁ M₂ α β C₁).head (seqE₁ M₁ M₂ α β (tp i))) (Sym.ofBit (ζ' i))))
        (lift₁ M₁ M₂ α β { C₁ with cont := acc }).cont =
      (lift₁ M₁ M₂ α β { C₁ with
        cont := l.foldl (fun f i => Function.update f (tp i)
          (Function.update (f (tp i)) (C₁.head (tp i)) (Sym.ofBit (ζ' i)))) acc }).cont := by
    intro l
    induction l with
    | nil => intro acc; rfl
    | cons i l ih =>
        intro acc
        let acc' := Function.update acc (tp i) (Function.update (acc (tp i)) (C₁.head (tp i)) (Sym.ofBit (ζ' i)))
        have hstep :
            Function.update (lift₁ M₁ M₂ α β { C₁ with cont := acc }).cont (seqE₁ M₁ M₂ α β (tp i))
              (Function.update ((lift₁ M₁ M₂ α β { C₁ with cont := acc }).cont (seqE₁ M₁ M₂ α β (tp i)))
                ((lift₁ M₁ M₂ α β C₁).head (seqE₁ M₁ M₂ α β (tp i))) (Sym.ofBit (ζ' i))) =
            (lift₁ M₁ M₂ α β { C₁ with cont := acc' }).cont := by
          funext t z
          by_cases ht : t = seqE₁ M₁ M₂ α β (tp i)
          · subst ht
            refine (congr_fun (Function.update_self (seqE₁ M₁ M₂ α β (tp i) : (seqMachine M₁ M₂ α β).T) _ _) z).trans ?_
            simp [lift₁, seqP₁_seqE₁, acc']
          · rw [Function.update_of_ne ht]; dsimp only [lift₁, acc']
            rcases hp : seqP₁ M₁ M₂ α β t with _ | s
            · rfl
            · have hs : s ≠ tp i := fun h => ht (by rw [(seqP₁_eq_some_iff t s).mp hp, h])
              simp [Function.update_of_ne hs]
        exact (congrArg (fun g => l.foldl (fun f i => Function.update f (seqE₁ M₁ M₂ α β (tp i))
          (Function.update (f (seqE₁ M₁ M₂ α β (tp i)))
            ((lift₁ M₁ M₂ α β C₁).head (seqE₁ M₁ M₂ α β (tp i))) (Sym.ofBit (ζ' i)))) g) hstep).trans (ih acc')
  exact hfold (List.finRange a) C₁.cont

lemma lift₁_stepBasis {C₁ : M₁.Config} (hq : M₁.isFinal C₁.state = false) :
    (lift₁ M₁ M₂ α β C₁).stepBasis = C₁.stepBasis.mapDomain (lift₁ M₁ M₂ α β) := by
  have hst : (lift₁ M₁ M₂ α β C₁).state = Sum.inl ⟨C₁.state, hq⟩ := dif_pos hq
  have hsf : (seqMachine M₁ M₂ α β).isFinal (lift₁ M₁ M₂ α β C₁).state = false := by rw [hst]; rfl
  have hsg : (seqMachine M₁ M₂ α β).isGate (lift₁ M₁ M₂ α β C₁).state = M₁.isGate C₁.state := by rw [hst]; rfl
  have hsf' : ¬((seqMachine M₁ M₂ α β).isFinal (lift₁ M₁ M₂ α β C₁).state = true) := by simp [hsf]
  have hq' : ¬(M₁.isFinal C₁.state = true) := by simp [hq]
  unfold Machine.Config.stepBasis
  rw [if_neg hsf', if_neg hq', hsg]
  by_cases hg : M₁.isGate C₁.state = true
  · rw [if_pos hg, if_pos hg]; dsimp only [Machine.Config.gateImage]; rw [hst]
    have hsc : ∀ i : Fin (M₁.gate C₁.state).arity,
        (lift₁ M₁ M₂ α β C₁).scanned (seqE₁ M₁ M₂ α β (M₁.gtapes C₁.state i)) =
        C₁.scanned (M₁.gtapes C₁.state i) := by
      intro i
      change (lift₁ M₁ M₂ α β C₁).cont (seqE₁ M₁ M₂ α β (M₁.gtapes C₁.state i))
        ((lift₁ M₁ M₂ α β C₁).head (seqE₁ M₁ M₂ α β (M₁.gtapes C₁.state i))) = _
      rw [lift₁_cont_seqE₁, lift₁_head_seqE₁]; rfl
    have hmv_eq : ∀ (c : M₁.T → ℤ → Sym),
        ({ state := (seqMachine M₁ M₂ α β).gnext (Sum.inl ⟨C₁.state, hq⟩),
           cont := (lift₁ M₁ M₂ α β { C₁ with cont := c }).cont,
           head := fun t => (lift₁ M₁ M₂ α β C₁).head t +
             ((seqMachine M₁ M₂ α β).gmove (Sum.inl ⟨C₁.state, hq⟩) t).toInt } :
          (seqMachine M₁ M₂ α β).Config) =
        lift₁ M₁ M₂ α β ({ state := M₁.gnext C₁.state, cont := c, head := fun s => C₁.head s + (M₁.gmove C₁.state s).toInt } : M₁.Config) := by
      intro c; apply config_ext
      · rfl
      · intro _ _; rfl
      · intro t; dsimp only [lift₁, seqMachine]; cases seqP₁ M₁ M₂ α β t <;> simp [Move.toInt]
    by_cases hb : ∀ i, C₁.scanned (M₁.gtapes C₁.state i) = Sym.b0 ∨
        C₁.scanned (M₁.gtapes C₁.state i) = Sym.b1
    · have hb' : ∀ i : Fin (M₁.gate C₁.state).arity,
          (lift₁ M₁ M₂ α β C₁).scanned (seqE₁ M₁ M₂ α β (M₁.gtapes C₁.state i)) = Sym.b0 ∨
          (lift₁ M₁ M₂ α β C₁).scanned (seqE₁ M₁ M₂ α β (M₁.gtapes C₁.state i)) = Sym.b1 := by
        intro i; rw [hsc]; exact hb i
      change (if ∀ i, (lift₁ M₁ M₂ α β C₁).scanned (seqE₁ M₁ M₂ α β (M₁.gtapes C₁.state i)) = Sym.b0 ∨
          (lift₁ M₁ M₂ α β C₁).scanned (seqE₁ M₁ M₂ α β (M₁.gtapes C₁.state i)) = Sym.b1 then _ else _) = _
      rw [if_pos hb', if_pos hb, Finsupp.mapDomain_finsetSum]
      refine Finset.sum_congr rfl fun ζ' _ => ?_
      rw [Finsupp.mapDomain_single]; congr 1
      · rw [← hmv_eq (C₁.writeBits (M₁.gtapes C₁.state) ζ')]
        apply config_ext
        · rfl
        · intro t j; exact congr_fun (congr_fun (lift₁_writeBits C₁ (M₁.gtapes C₁.state) ζ') t) j
        · intro _; rfl
      · congr 1; funext i; exact congrArg (fun a => decide (a = Sym.b1)) (hsc i)
    · have hb' : ¬(∀ i : Fin (M₁.gate C₁.state).arity,
          (lift₁ M₁ M₂ α β C₁).scanned (seqE₁ M₁ M₂ α β (M₁.gtapes C₁.state i)) = Sym.b0 ∨
          (lift₁ M₁ M₂ α β C₁).scanned (seqE₁ M₁ M₂ α β (M₁.gtapes C₁.state i)) = Sym.b1) := by
        intro h; apply hb; intro i; rw [← hsc]; exact h i
      change (if ∀ i, (lift₁ M₁ M₂ α β C₁).scanned (seqE₁ M₁ M₂ α β (M₁.gtapes C₁.state i)) = Sym.b0 ∨
          (lift₁ M₁ M₂ α β C₁).scanned (seqE₁ M₁ M₂ α β (M₁.gtapes C₁.state i)) = Sym.b1 then _ else _) = _
      rw [if_neg hb', if_neg hb, Finsupp.mapDomain_single]; congr 1; exact hmv_eq C₁.cont
  · rw [if_neg hg, if_neg hg, Finsupp.mapDomain_single, lift₁_classicalNext hq]

lemma liftRec₁_inj_on_nonfinal {r₁ r₂ : M₁.Record} {C₁ C₂ : M₁.Config}
    (hf₁ : M₁.isFinal C₁.state = false) (hf₂ : M₁.isFinal C₂.state = false)
    (hr₁ : C₁.record = r₁) (hr₂ : C₂.record = r₂)
    (heq : liftRec₁ M₁ M₂ α β r₁ = liftRec₁ M₁ M₂ α β r₂) : r₁ = r₂ := by
  have hf₁' : ¬(M₁.isFinal C₁.state = true) := by simp [hf₁]
  have hf₂' : ¬(M₁.isFinal C₂.state = true) := by simp [hf₂]
  rw [← hr₁, ← hr₂] at heq ⊢
  unfold Machine.Config.record at heq ⊢
  rw [if_neg hf₁', if_neg hf₂'] at heq ⊢
  by_cases hg₁ : M₁.isGate C₁.state = true <;> by_cases hg₂ : M₁.isGate C₂.state = true
  · rw [if_pos hg₁, if_pos hg₂] at heq ⊢
    simp only [liftRec₁, dif_pos hf₁, dif_pos hf₂] at heq
    injection heq with h1; injection h1 with h2
    exact congrArg Machine.Record.gt (congrArg Subtype.val h2)
  · rw [if_pos hg₁, if_neg hg₂] at heq; simp only [liftRec₁, dif_pos hf₁, dif_pos hf₂] at heq; cases heq
  · rw [if_neg hg₁, if_pos hg₂] at heq; simp only [liftRec₁, dif_pos hf₁, dif_pos hf₂] at heq; cases heq
  · rw [if_neg hg₁, if_neg hg₂] at heq ⊢
    simp only [liftRec₁, dif_pos hf₁, dif_pos hf₂] at heq
    injection heq with hq hσ; injection hq with hq'
    have hst : C₁.state = C₂.state := congrArg Subtype.val hq'
    congr 1; funext s
    have hs := congr_fun hσ (seqE₁ M₁ M₂ α β s); simp only [seqP₁_seqE₁] at hs
    by_cases hact : s ∈ M₁.act C₁.state
    · have hact₂ : s ∈ M₁.act C₂.state := hst ▸ hact; simpa [hact, hact₂] using hs
    · have hact₂ : s ∉ M₁.act C₂.state := hst ▸ hact; simp [Machine.mask, hact, hact₂]

lemma seq_step_proj_lift₁ {v₁ : M₁.Config →₀ ℂ}
    (hnonfin : ∀ C₁ ∈ v₁.support, M₁.isFinal C₁.state = false)
    (hagree : ∀ C₁ ∈ v₁.support, ∀ C₁' ∈ v₁.support, C₁.state = C₁'.state)
    {r₁ : M₁.Record}
    (hr₁_nf : ∀ C₁ ∈ v₁.support, liftRec₁ M₁ M₂ α β C₁.record = liftRec₁ M₁ M₂ α β r₁ → C₁.record = r₁) :
    (seqMachine M₁ M₂ α β).step
      ((seqMachine M₁ M₂ α β).proj (liftRec₁ M₁ M₂ α β r₁) (v₁.mapDomain (lift₁ M₁ M₂ α β))) =
    (M₁.step (M₁.proj r₁ v₁)).mapDomain (lift₁ M₁ M₂ α β) := by
  have hinj : Set.InjOn (lift₁ M₁ M₂ α β) (v₁.support : Set M₁.Config) := fun C₁ hC₁ C₁' hC₁' h =>
    lift₁_inj_of_state_eq (hagree C₁ hC₁ C₁' hC₁') h
  have hproj : (seqMachine M₁ M₂ α β).proj (liftRec₁ M₁ M₂ α β r₁) (v₁.mapDomain (lift₁ M₁ M₂ α β)) =
      (M₁.proj r₁ v₁).mapDomain (lift₁ M₁ M₂ α β) := by
    have hmap_proj : (M₁.proj r₁ v₁).mapDomain (lift₁ M₁ M₂ α β) =
        ∑ C₁ ∈ v₁.support with C₁.record = r₁, Finsupp.single (lift₁ M₁ M₂ α β C₁) (v₁ C₁) := by
      unfold Finsupp.mapDomain Finsupp.sum
      have hsup : (M₁.proj r₁ v₁).support = v₁.support.filter (fun C₁ => C₁.record = r₁) := by
        ext C₁; simp [Machine.proj, Finsupp.mem_support_iff]
      rw [hsup]
      refine Finset.sum_congr rfl fun C₁ hC₁ => ?_
      simp [Machine.proj, (Finset.mem_filter.mp hC₁).2]
    rw [hmap_proj]
    ext C
    simp only [Machine.proj, Finsupp.filter_apply, Finsupp.mapDomain, Finsupp.sum, Finsupp.finsetSum_apply]
    by_cases hC : ∃ C₁ ∈ v₁.support, lift₁ M₁ M₂ α β C₁ = C
    · rcases hC with ⟨C₁, hC₁, rfl⟩
      have hsum_all : (∑ D ∈ v₁.support, (Finsupp.single (lift₁ M₁ M₂ α β D) (v₁ D)) (lift₁ M₁ M₂ α β C₁)) = v₁ C₁ := by
        rw [Finset.sum_eq_single C₁]
        · simp
        · intro D hD hne; rw [Finsupp.single_apply, if_neg (fun h => hne (hinj hD hC₁ h))]
        · intro h; exact absurd hC₁ h
      rw [hsum_all, lift₁_record (hnonfin C₁ hC₁)]
      by_cases hrec : C₁.record = r₁
      · rw [if_pos (congrArg (liftRec₁ M₁ M₂ α β) hrec), Finset.sum_eq_single C₁]
        · simp
        · intro D hD hne; rw [Finsupp.single_apply, if_neg (fun h => hne (hinj (Finset.mem_filter.mp hD).1 hC₁ h))]
        · intro h; exact absurd (Finset.mem_filter.mpr ⟨hC₁, hrec⟩) h
      · rw [if_neg (fun heq => hrec (hr₁_nf C₁ hC₁ heq))]
        symm
        refine Finset.sum_eq_zero fun D hD => ?_
        have hDf := Finset.mem_filter.mp hD
        have hne : D ≠ C₁ := fun h => hrec (h ▸ hDf.2)
        rw [Finsupp.single_apply, if_neg (fun h => hne (hinj hDf.1 hC₁ h))]
    · push Not at hC
      have h1 : (∑ D ∈ v₁.support, (Finsupp.single (lift₁ M₁ M₂ α β D) (v₁ D)) C) = 0 :=
        Finset.sum_eq_zero fun D hD => by rw [Finsupp.single_apply, if_neg (hC D hD)]
      have h2 : (∑ D ∈ v₁.support with D.record = r₁, (Finsupp.single (lift₁ M₁ M₂ α β D) (v₁ D)) C) = 0 :=
        Finset.sum_eq_zero fun D hD => by rw [Finsupp.single_apply, if_neg (hC D (Finset.mem_filter.mp hD).1)]
      rw [h1, h2, ite_self]
  rw [hproj]
  have hlin : (seqMachine M₁ M₂ α β).step ((M₁.proj r₁ v₁).mapDomain (lift₁ M₁ M₂ α β)) =
      (M₁.proj r₁ v₁).sum fun C₁ a => a • (lift₁ M₁ M₂ α β C₁).stepBasis := by
    unfold Finsupp.mapDomain Finsupp.sum; rw [map_sum]
    refine Finset.sum_congr rfl fun C₁ _ => by simp [Machine.step, Finsupp.linearCombination_single]
  have hlin2 : (M₁.step (M₁.proj r₁ v₁)).mapDomain (lift₁ M₁ M₂ α β) =
      (M₁.proj r₁ v₁).sum fun C₁ a => a • C₁.stepBasis.mapDomain (lift₁ M₁ M₂ α β) := by
    have hstep : M₁.step (M₁.proj r₁ v₁) =
        ∑ C₁ ∈ (M₁.proj r₁ v₁).support, (M₁.proj r₁ v₁) C₁ • C₁.stepBasis := by
      simp [Machine.step, Finsupp.linearCombination_apply, Finsupp.sum]
    rw [hstep, Finsupp.mapDomain_finsetSum]; unfold Finsupp.sum
    exact Finset.sum_congr rfl fun C₁ _ => Finsupp.mapDomain_smul ..
  rw [hlin, hlin2]; unfold Finsupp.sum
  refine Finset.sum_congr rfl fun C₁ hC₁ => ?_
  dsimp only
  rw [lift₁_stepBasis (hnonfin C₁ (mem_support_proj hC₁).1)]

lemma seq_branch_phase1 (h₁ : RunSafe M₁) (x : List Bool) (ρ₁ : List M₁.Record)
    (hne : M₁.branch x ρ₁ ≠ 0)
    (hpref : ∀ j < ρ₁.length, ∀ C₁ ∈ (M₁.branch x (ρ₁.take j)).support, M₁.isFinal C₁.state = false) :
    (seqMachine M₁ M₂ α β).branch x (ρ₁.map (liftRec₁ M₁ M₂ α β)) =
      (M₁.branch x ρ₁).mapDomain (lift₁ M₁ M₂ α β) := by
  induction ρ₁ using List.reverseRecOn with
  | nil => simp [Machine.branch, lift₁_initConfig h₁ x]
  | append_singleton ρ₁ r₁ ih =>
      have hne_prev : M₁.branch x ρ₁ ≠ 0 := by
        intro h0; rw [branch_append_singleton, h0] at hne; simp [Machine.proj, Finsupp.filter_zero] at hne
      have hpref' : ∀ j < ρ₁.length, ∀ C₁ ∈ (M₁.branch x (ρ₁.take j)).support, M₁.isFinal C₁.state = false := by
        intro j hj C₁ hC₁
        have htake : (ρ₁ ++ [r₁]).take j = ρ₁.take j := List.take_append_of_le_length (le_of_lt hj)
        exact hpref j (by simp; omega) C₁ (by rwa [htake])
      have hnonfin : ∀ C₁ ∈ (M₁.branch x ρ₁).support, M₁.isFinal C₁.state = false := by
        intro C₁ hC₁
        have htake : (ρ₁ ++ [r₁]).take ρ₁.length = ρ₁ := by simp
        exact hpref ρ₁.length (by simp) C₁ (by rwa [htake])
      have hex : ∃ D₁ ∈ (M₁.branch x ρ₁).support, D₁.record = r₁ := by
        have hproj_ne : M₁.proj r₁ (M₁.branch x ρ₁) ≠ 0 := by
          intro h0; rw [branch_append_singleton, h0, map_zero] at hne; exact hne rfl
        obtain ⟨D₁, hD₁⟩ := Finsupp.support_nonempty_iff.mpr hproj_ne
        exact ⟨D₁, mem_support_proj hD₁⟩
      rcases hex with ⟨D₁, hD₁, hDr⟩
      rw [List.map_append, List.map_singleton, branch_append_singleton, ih hne_prev hpref',
          branch_append_singleton]
      refine seq_step_proj_lift₁ hnonfin
        (fun C₁ hC₁ C₁' hC₁' => (branch_classicalAgree h₁.toGateSafe x ρ₁ C₁ hC₁ C₁' hC₁').1) ?_
      intro C₁ hC₁ heq
      exact liftRec₁_inj_on_nonfinal (hnonfin C₁ hC₁) (hnonfin D₁ hD₁) rfl hDr heq

lemma seq_sqNorm_mapDomain_lift₁ (h₁ : RunSafe M₁) (x : List Bool) (ρ₁ : List M₁.Record) :
    (seqMachine M₁ M₂ α β).sqNorm ((M₁.branch x ρ₁).mapDomain (lift₁ M₁ M₂ α β)) =
      M₁.sqNorm (M₁.branch x ρ₁) := by
  have hinj : Set.InjOn (lift₁ M₁ M₂ α β) ((M₁.branch x ρ₁).support : Set M₁.Config) := fun C₁ hC₁ C₁' hC₁' h =>
    lift₁_inj_of_state_eq (branch_classicalAgree h₁.toGateSafe x ρ₁ C₁ hC₁ C₁' hC₁').1 h
  have happly : ∀ C₁ ∈ (M₁.branch x ρ₁).support,
      ((M₁.branch x ρ₁).mapDomain (lift₁ M₁ M₂ α β)) (lift₁ M₁ M₂ α β C₁) = (M₁.branch x ρ₁) C₁ := by
    intro C₁ hC₁; unfold Finsupp.mapDomain Finsupp.sum
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single C₁]
    · simp
    · intro D hD hne; rw [Finsupp.single_apply, if_neg (fun h => hne (hinj hD hC₁ h))]
    · intro h; exact absurd hC₁ h
  unfold Machine.sqNorm Finsupp.sum
  have hsup : ((M₁.branch x ρ₁).mapDomain (lift₁ M₁ M₂ α β)).support =
      (M₁.branch x ρ₁).support.image (lift₁ M₁ M₂ α β) := by
    ext C; simp only [Finset.mem_image]
    constructor
    · intro hC; exact Finset.mem_image.mp (Finsupp.mapDomain_support hC)
    · rintro ⟨C₁, hC₁, rfl⟩; rw [Finsupp.mem_support_iff, happly C₁ hC₁]; exact Finsupp.mem_support_iff.mp hC₁
  rw [hsup, Finset.sum_image (fun C₁ hC₁ C₁' hC₁' h => hinj hC₁ hC₁' h)]
  exact Finset.sum_congr rfl fun C₁ hC₁ => by rw [happly C₁ hC₁]

end Phase1

/-! ## Section 5: Generic Deterministic Routine Execution Inside a Machine -/

section RoutineExec

lemma routine_exec_one_step {S : Machine} (hS : GateSafe S)
    {n : ℕ} (ρ : Routine (n + 1)) (e : RTape (n + 1) ρ.nWork → S.T)
    (he : Function.Injective e) (wrap : ρ.R → S.Q) (exit : S.Q)
    (hfin : ∀ r, S.isFinal (wrap r) = false)
    (hgt : ∀ r, S.isGate (wrap r) = false)
    (hact : ∀ r, S.act (wrap r) = (ρ.act r).image e)
    (hδ : ∀ r σ, S.δ (wrap r) σ =
      routineδ ρ e (preOf e) (fun t => decide (S.kind t = TapeKind.qubit)) S.companion wrap exit r σ)
    (hkind : ∀ t, S.kind (e t) = TapeKind.classical)
    {v : S.Config →₀ ℂ} (hv_ne : v ≠ 0) (hv_agree : ClassicalAgree v)
    {r : ρ.R} {c : RTape (n + 1) ρ.nWork → ℤ → Sym} {h : RTape (n + 1) ρ.nWork → ℤ}
    (hv_match : ∀ C ∈ v.support, C.state = wrap r ∧ ∀ t, C.cont (e t) = c t ∧ C.head (e t) = h t) :
    let nxt := ρ.rstep (some r, c, h)
    ∃ rec : S.Record,
      (∀ C ∈ v.support, C.record = rec) ∧
      (∀ rec', rec' ≠ rec → S.proj rec' v = 0) ∧
      S.proj rec v = v ∧
      S.sqNorm (S.step (S.proj rec v)) = S.sqNorm v ∧
      ClassicalAgree (S.step (S.proj rec v)) ∧
      (∀ C' ∈ (S.step (S.proj rec v)).support,
        C'.state = (match nxt.1 with | some r' => wrap r' | none => exit) ∧
        (∀ t, C'.cont (e t) = nxt.2.1 t ∧ C'.head (e t) = nxt.2.2 t) ∧
        (∀ u, (∀ t, e t ≠ u) →
          ∃ C ∈ v.support,
            C'.cont u = C.cont u ∧
            (S.kind u = TapeKind.classical → C'.head u = C.head u) ∧
            (S.kind u = TapeKind.qubit →
              (∀ t, e t = S.companion u → C'.head u - C'.head (e t) = C.head u - C.head (e t)) ∧
              ((∀ t, e t ≠ S.companion u) → C'.head u = C.head u)))) ∧
      (∃ σ, rec = Machine.Record.cl (wrap r) σ) := by
  obtain ⟨C₀, hC₀⟩ := Finsupp.support_nonempty_iff.mpr hv_ne
  set rec := C₀.record
  have hall_rec : ∀ C ∈ v.support, C.record = rec := by
    intro C hC
    rcases hv_agree C hC C₀ hC₀ with ⟨_, hh, hc⟩
    have hst : C.state = wrap r := (hv_match C hC).1
    have hst0 : C₀.state = wrap r := (hv_match C₀ hC₀).1
    change C.record = C₀.record
    unfold Machine.Config.record
    rw [hst, hst0]
    simp only [hfin, hgt, Bool.false_eq_true, ↓reduceIte]
    congr 1; funext u; unfold Machine.mask
    split_ifs with hu
    · rw [hact] at hu
      rcases Finset.mem_image.mp hu with ⟨t, _, rfl⟩
      change C.cont (e t) (C.head (e t)) = C₀.cont (e t) (C₀.head (e t))
      rw [hc (e t) (hkind t), hh]
    · rfl
  have hproj_eq : S.proj rec v = v := by
    ext C; simp only [Machine.proj, Finsupp.filter_apply]
    by_cases hC : C ∈ v.support
    · rw [if_pos (hall_rec C hC)]
    · simp [Finsupp.notMem_support_iff.mp hC]
  have hproj_ne : ∀ rec', rec' ≠ rec → S.proj rec' v = 0 := by
    intro rec' hne; ext C
    simp only [Machine.proj, Finsupp.filter_apply, Finsupp.coe_zero, Pi.zero_apply]
    by_cases hC : C ∈ v.support
    · rw [if_neg (by rw [hall_rec C hC]; exact hne.symm)]
    · simp [Finsupp.notMem_support_iff.mp hC]
  have hrec_cl : ∃ σ, rec = Machine.Record.cl (wrap r) σ := by
    refine ⟨S.mask (wrap r) C₀.scanned, ?_⟩
    have hst0 := (hv_match C₀ hC₀).1
    change C₀.record = _; unfold Machine.Config.record
    rw [hst0, if_neg (by simp [hfin]), if_neg (by simp [hgt])]
  refine ⟨rec, hall_rec, hproj_ne, hproj_eq, ?_, classicalAgree_step_proj hS hv_agree rec, ?_, hrec_cl⟩
  · rw [sqNorm_step_proj hS v rec, hproj_eq]
  · intro C' hC'
    obtain ⟨D, hD, hCD⟩ := mem_support_step_exists (S.proj rec v) hC'
    obtain ⟨hDv, _⟩ := mem_support_proj hD
    rcases hv_match D hDv with ⟨hDs, hDt⟩
    have hstep_cl : D.stepBasis = Finsupp.single D.classicalNext 1 := by
      unfold Machine.Config.stepBasis; rw [hDs, if_neg (by simp [hfin]), if_neg (by simp [hgt])]
    rw [hstep_cl] at hCD
    have hEq : C' = D.classicalNext := by
      have hne := Finsupp.mem_support_iff.mp hCD
      by_contra hneC; exact hne (by simp [Ne.symm hneC])
    subst hEq
    have hmask_comp : ρ.mask r ((S.mask (wrap r) D.scanned) ∘ e) = ρ.mask r (fun t => c t (h t)) := by
      funext t; unfold Routine.mask Machine.mask; simp only [Function.comp_apply]
      by_cases ht : t ∈ ρ.act r
      · have het : e t ∈ S.act (wrap r) := by rw [hact]; exact Finset.mem_image_of_mem e ht
        rw [if_pos ht, if_pos het, if_pos ht]; simp only [Machine.Config.scanned, (hDt t).1, (hDt t).2]
      · rw [if_neg ht, if_neg ht]
    have hδD : S.δ D.state (S.mask D.state D.scanned) =
        routineδ ρ e (preOf e) (fun t => decide (S.kind t = TapeKind.qubit)) S.companion wrap exit r
          (S.mask (wrap r) D.scanned) := by rw [hDs]; exact hδ r _
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [Machine.Config.classicalNext]; rw [hδD]; dsimp only [routineδ, Routine.rstep]; rw [hmask_comp]
      cases (ρ.δ r (ρ.mask r fun t => c t (h t))).1 <;> rfl
    · intro t
      constructor
      · dsimp only [Machine.Config.classicalNext, Routine.rstep]
        rw [hδD, hDs, hact]
        have hiff : e t ∈ (ρ.act r).image e ↔ t ∈ ρ.act r :=
          ⟨fun hm => by rcases Finset.mem_image.mp hm with ⟨t', ht', heq⟩; exact he heq ▸ ht',
           fun ht => Finset.mem_image_of_mem e ht⟩
        by_cases ht : t ∈ ρ.act r
        · rw [if_pos (hiff.mpr ht), if_pos ht, (hDt t).1, (hDt t).2]
          dsimp only [routineδ]; rw [preOf_apply he, hmask_comp]
        · rw [if_neg (mt hiff.mp ht), if_neg ht, (hDt t).1]
      · dsimp only [Machine.Config.classicalNext, Routine.rstep]
        rw [hδD, (hDt t).2]; dsimp only [routineδ]; rw [preOf_apply he, hmask_comp]
    · intro u hnot
      refine ⟨D, hDv, ?_, ?_, ?_⟩
      · dsimp only [Machine.Config.classicalNext]
        have hu_not : u ∉ S.act D.state := by
          rw [hDs, hact]; intro hm; rcases Finset.mem_image.mp hm with ⟨t, _, heq⟩; exact hnot t heq
        exact if_neg hu_not
      · intro hu
        dsimp only [Machine.Config.classicalNext]; rw [hδD]; dsimp only [routineδ]
        simp only [(preOf_eq_none_iff u).mpr hnot, hu, reduceCtorEq, decide_false,
          Bool.false_eq_true, ↓reduceIte, Move.toInt, add_zero]
      · intro hu
        constructor
        · intro t ht
          dsimp only [Machine.Config.classicalNext]; rw [hδD]; dsimp only [routineδ]
          simp only [(preOf_eq_none_iff u).mpr hnot, hu, decide_true, ↓reduceIte, ← ht,
            preOf_apply he]
          ring
        · intro hnotc
          dsimp only [Machine.Config.classicalNext]; rw [hδD]; dsimp only [routineδ]
          simp only [(preOf_eq_none_iff u).mpr hnot, hu, decide_true, ↓reduceIte,
            (preOf_eq_none_iff (S.companion u)).mpr hnotc, Move.toInt, add_zero]

lemma routine_exec_iterate {S : Machine} (hS : GateSafe S)
    {n : ℕ} (ρ : Routine (n + 1)) (e : RTape (n + 1) ρ.nWork → S.T)
    (he : Function.Injective e) (wrap : ρ.R → S.Q) (exit : S.Q)
    (hfin : ∀ r, S.isFinal (wrap r) = false)
    (hgt : ∀ r, S.isGate (wrap r) = false)
    (hact : ∀ r, S.act (wrap r) = (ρ.act r).image e)
    (hδ : ∀ r σ, S.δ (wrap r) σ =
      routineδ ρ e (preOf e) (fun t => decide (S.kind t = TapeKind.qubit)) S.companion wrap exit r σ)
    (hkind : ∀ t, S.kind (e t) = TapeKind.classical)
    {v : S.Config →₀ ℂ} (hv_ne : v ≠ 0) (hv_agree : ClassicalAgree v)
    (c₀ : RTape (n + 1) ρ.nWork → ℤ → Sym) (h₀ : RTape (n + 1) ρ.nWork → ℤ)
    (hv_match : ∀ C ∈ v.support, C.state = wrap ρ.start ∧ ∀ t, C.cont (e t) = c₀ t ∧ C.head (e t) = h₀ t)
    (k : ℕ) (hk : ∀ j < k, (ρ.rstep^[j] (some ρ.start, c₀, h₀)).1 ≠ none) :
    ∃ ρ_run : List S.Record,
      ρ_run.length = k ∧
      (∀ rec ∈ ρ_run, ∃ r σ, rec = Machine.Record.cl (wrap r) σ) ∧
      let v_k := ρ_run.foldl (fun w rec => S.step (S.proj rec w)) v
      let cfg_k := ρ.rstep^[k] (some ρ.start, c₀, h₀)
      S.sqNorm v_k = S.sqNorm v ∧
      ClassicalAgree v_k ∧
      ∀ C ∈ v_k.support,
        C.state = (match cfg_k.1 with | some r' => wrap r' | none => exit) ∧
        (∀ t, C.cont (e t) = cfg_k.2.1 t ∧ C.head (e t) = cfg_k.2.2 t) ∧
        (∀ u, (∀ t, e t ≠ u) →
          ∃ C₀ ∈ v.support,
            C.cont u = C₀.cont u ∧
            (S.kind u = TapeKind.classical → C.head u = C₀.head u) ∧
            (S.kind u = TapeKind.qubit →
              (∀ t, e t = S.companion u → C.head u - C.head (e t) = C₀.head u - C₀.head (e t)) ∧
              ((∀ t, e t ≠ S.companion u) → C.head u = C₀.head u))) := by
  induction k with
  | zero =>
      refine ⟨[], rfl, fun _ h => (by cases h), rfl, hv_agree, fun C hC => ?_⟩
      exact ⟨(hv_match C hC).1, (hv_match C hC).2,
        fun u _ => ⟨C, hC, rfl, fun _ => rfl, fun _ => ⟨fun _ _ => rfl, fun _ => rfl⟩⟩⟩
  | succ k ih =>
      obtain ⟨ρ_run, hlen, hrecs, hnorm, hagree, hsupp⟩ :=
        ih (fun j hj => hk j (Nat.lt_succ_of_lt hj))
      set v_k := ρ_run.foldl (fun w rec => S.step (S.proj rec w)) v
      set cfg_k := ρ.rstep^[k] (some ρ.start, c₀, h₀)
      have hv_k_ne : v_k ≠ 0 := by
        intro h0; rw [← sqNorm_eq_zero_iff, hnorm, sqNorm_eq_zero_iff] at h0; exact hv_ne h0
      have hst_ne : cfg_k.1 ≠ none := hk k (Nat.lt_succ_self k)
      rcases hst : cfg_k.1 with _ | r_k
      · exact absurd hst hst_ne
      · have hmatch_k : ∀ C ∈ v_k.support, C.state = wrap r_k ∧
            ∀ t, C.cont (e t) = cfg_k.2.1 t ∧ C.head (e t) = cfg_k.2.2 t := by
          intro C hC; rcases hsupp C hC with ⟨hCs, hCt, _⟩; rw [hst] at hCs; exact ⟨hCs, hCt⟩
        obtain ⟨rec, _, _, _, hnorm1, hagree1, hsupp1, σ, hrec_cl⟩ :=
          routine_exec_one_step hS ρ e he wrap exit hfin hgt hact hδ hkind hv_k_ne hagree hmatch_k
        refine ⟨ρ_run ++ [rec], by simp [hlen], ?_, ?_, ?_, ?_⟩
        · intro rec' hmem
          rcases List.mem_append.mp hmem with hm | hm
          · exact hrecs rec' hm
          · rw [List.mem_singleton.mp hm]; exact ⟨r_k, σ, hrec_cl⟩
        · simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]; exact hnorm1.trans hnorm
        · simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]; exact hagree1
        · intro C hC
          simp only [List.foldl_append, List.foldl_cons, List.foldl_nil] at hC
          have hcfg_eq : cfg_k = (some r_k, cfg_k.2.1, cfg_k.2.2) := by
            rcases cfg_k with ⟨st, c, h⟩; dsimp only at hst ⊢; rw [hst]
          have hcfg_succ : ρ.rstep^[k + 1] (some ρ.start, c₀, h₀) =
              ρ.rstep (some r_k, cfg_k.2.1, cfg_k.2.2) := by
            rw [Function.iterate_succ_apply']; exact congrArg ρ.rstep hcfg_eq
          rw [hcfg_succ]
          rcases hsupp1 C hC with ⟨hCs, hCt, hCu⟩
          refine ⟨hCs, hCt, fun u hnot => ?_⟩
          obtain ⟨D, hD, hDu_c, hDu_cl, hDu_q⟩ := hCu u hnot
          obtain ⟨C₀, hC₀, hDC_c, hDC_cl, hDC_q⟩ := (hsupp D hD).2.2 u hnot
          exact ⟨C₀, hC₀, hDu_c.trans hDC_c, fun hcl => (hDu_cl hcl).trans (hDC_cl hcl),
            fun hq => ⟨fun t ht => (hDu_q hq).1 t ht |>.trans ((hDC_q hq).1 t ht),
                       fun hnc => (hDu_q hq).2 hnc |>.trans ((hDC_q hq).2 hnc)⟩⟩

end RoutineExec

/-! ## Section 6: Phase 3 (`splice₂` and `tensor₂`) -/

section Phase3

variable (M₁ M₂ : Machine) (α : Routine 2) (β : Routine 3)

noncomputable def splice₂ (C_bg : (seqMachine M₁ M₂ α β).Config) (C₂ : M₂.Config) :
    (seqMachine M₁ M₂ α β).Config where
  state := seqν₂ M₁ M₂ α β C₂.state
  cont := fun t =>
    match seqP₂ M₁ M₂ α β t with
    | some s => C₂.cont s
    | none => C_bg.cont t
  head := fun t =>
    match seqP₂ M₁ M₂ α β t with
    | some s => C₂.head s
    | none => C_bg.head t

noncomputable def tensor₂ (v_bg : (seqMachine M₁ M₂ α β).Config →₀ ℂ) (v₂ : M₂.Config →₀ ℂ) :
    (seqMachine M₁ M₂ α β).Config →₀ ℂ :=
  v_bg.sum fun C_bg a => v₂.sum fun C₂ b => Finsupp.single (splice₂ M₁ M₂ α β C_bg C₂) (a * b)

noncomputable def liftRec₂ (r : M₂.Record) : (seqMachine M₁ M₂ α β).Record :=
  match r with
  | .cl p σ =>
      if h : M₂.isFinal p = false then
        Machine.Record.cl (Sum.inr (Sum.inr (Sum.inl ⟨p, h⟩)))
          (fun t => match seqP₂ M₁ M₂ α β t with
            | some s => if s ∈ M₂.act p then σ s else Sym.blank
            | none => Sym.blank)
      else Machine.Record.fn (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))
  | .gt p =>
      if h : M₂.isFinal p = false then Machine.Record.gt (Sum.inr (Sum.inr (Sum.inl ⟨p, h⟩)))
      else Machine.Record.fn (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))
  | .fn _ => Machine.Record.fn (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))

variable {M₁ M₂ α β}

lemma splice₂_cont_seqE₂ (C_bg : (seqMachine M₁ M₂ α β).Config) (C₂ : M₂.Config) (s : M₂.T) :
    (splice₂ M₁ M₂ α β C_bg C₂).cont (seqE₂ M₁ M₂ α β s) = C₂.cont s := rfl

lemma splice₂_head_seqE₂ (C_bg : (seqMachine M₁ M₂ α β).Config) (C₂ : M₂.Config) (s : M₂.T) :
    (splice₂ M₁ M₂ α β C_bg C₂).head (seqE₂ M₁ M₂ α β s) = C₂.head s := rfl

lemma splice₂_cont_of_none (C_bg : (seqMachine M₁ M₂ α β).Config) (C₂ : M₂.Config)
    {t : SeqT M₁ M₂ α β} (ht : seqP₂ M₁ M₂ α β t = none) :
    (splice₂ M₁ M₂ α β C_bg C₂).cont t = C_bg.cont t := by simp [splice₂, ht]

lemma splice₂_head_of_none (C_bg : (seqMachine M₁ M₂ α β).Config) (C₂ : M₂.Config)
    {t : SeqT M₁ M₂ α β} (ht : seqP₂ M₁ M₂ α β t = none) :
    (splice₂ M₁ M₂ α β C_bg C₂).head t = C_bg.head t := by simp [splice₂, ht]

lemma splice₂_inj {C_bg C_bg' : (seqMachine M₁ M₂ α β).Config} {C₂ C₂' : M₂.Config}
    (hbg_st : C_bg.state = C_bg'.state)
    (hbg_t2 : ∀ s, C_bg.cont (seqE₂ M₁ M₂ α β s) = C_bg'.cont (seqE₂ M₁ M₂ α β s) ∧
      C_bg.head (seqE₂ M₁ M₂ α β s) = C_bg'.head (seqE₂ M₁ M₂ α β s))
    (h2_st : C₂.state = C₂'.state)
    (heq : splice₂ M₁ M₂ α β C_bg C₂ = splice₂ M₁ M₂ α β C_bg' C₂') :
    C_bg = C_bg' ∧ C₂ = C₂' := by
  have hC₂ : C₂ = C₂' := by
    have hc : C₂.cont = C₂'.cont := by
      funext s; exact congr_fun (congrArg Machine.Config.cont heq) (seqE₂ M₁ M₂ α β s)
    have hh : C₂.head = C₂'.head := by
      funext s; exact congr_fun (congrArg Machine.Config.head heq) (seqE₂ M₁ M₂ α β s)
    cases C₂; cases C₂'; simp only at h2_st hc hh; subst h2_st hc hh; rfl
  have hCbg : C_bg = C_bg' := by
    have hc : C_bg.cont = C_bg'.cont := by
      funext t
      rcases hp : seqP₂ M₁ M₂ α β t with _ | s
      · simpa [splice₂, hp] using congr_fun (congrArg Machine.Config.cont heq) t
      · rw [(seqP₂_eq_some_iff t s).mp hp]; exact (hbg_t2 s).1
    have hh : C_bg.head = C_bg'.head := by
      funext t
      rcases hp : seqP₂ M₁ M₂ α β t with _ | s
      · simpa [splice₂, hp] using congr_fun (congrArg Machine.Config.head heq) t
      · rw [(seqP₂_eq_some_iff t s).mp hp]; exact (hbg_t2 s).2
    cases C_bg; cases C_bg'; simp only at hbg_st hc hh; subst hbg_st hc hh; rfl
  exact ⟨hCbg, hC₂⟩

lemma tensor₂_single_right {v_bg : (seqMachine M₁ M₂ α β).Config →₀ ℂ} {C₂ : M₂.Config}
    (hbg : ∀ C ∈ v_bg.support, C.state = seqν₂ M₁ M₂ α β C₂.state ∧
      ∀ s, C.cont (seqE₂ M₁ M₂ α β s) = C₂.cont s ∧ C.head (seqE₂ M₁ M₂ α β s) = C₂.head s) :
    tensor₂ M₁ M₂ α β v_bg (Finsupp.single C₂ 1) = v_bg := by
  unfold tensor₂
  have hterm : ∀ C_bg ∈ v_bg.support,
      ((Finsupp.single C₂ (1 : ℂ)).sum fun D₂ b =>
        Finsupp.single (splice₂ M₁ M₂ α β C_bg D₂) (v_bg C_bg * b)) =
      Finsupp.single C_bg (v_bg C_bg) := by
    intro C_bg hC
    rw [Finsupp.sum_single_index (by simp), mul_one]; congr 1
    rcases hbg C_bg hC with ⟨hst, ht2⟩
    apply config_ext
    · exact hst.symm
    · intro t j; dsimp only [splice₂]
      rcases hp : seqP₂ M₁ M₂ α β t with _ | s
      · rfl
      · rw [(seqP₂_eq_some_iff t s).mp hp]; exact congr_fun (ht2 s).1.symm j
    · intro t; dsimp only [splice₂]
      rcases hp : seqP₂ M₁ M₂ α β t with _ | s
      · rfl
      · rw [(seqP₂_eq_some_iff t s).mp hp]; exact (ht2 s).2.symm
  calc
    (v_bg.sum fun C_bg a => (Finsupp.single C₂ (1 : ℂ)).sum fun D₂ b =>
        Finsupp.single (splice₂ M₁ M₂ α β C_bg D₂) (a * b))
      = ∑ C_bg ∈ v_bg.support, Finsupp.single C_bg (v_bg C_bg) := Finset.sum_congr rfl hterm
    _ = v_bg := Finsupp.sum_single v_bg

lemma tensor₂_apply_splice₂ {v_bg : (seqMachine M₁ M₂ α β).Config →₀ ℂ} {v₂ : M₂.Config →₀ ℂ}
    (hbg_agree : ∀ C ∈ v_bg.support, ∀ C' ∈ v_bg.support,
      C.state = C'.state ∧
      ∀ s, C.cont (seqE₂ M₁ M₂ α β s) = C'.cont (seqE₂ M₁ M₂ α β s) ∧
        C.head (seqE₂ M₁ M₂ α β s) = C'.head (seqE₂ M₁ M₂ α β s))
    (h2_agree : ∀ C₂ ∈ v₂.support, ∀ C₂' ∈ v₂.support, C₂.state = C₂'.state)
    {C_bg : (seqMachine M₁ M₂ α β).Config} {C₂ : M₂.Config}
    (hbg : C_bg ∈ v_bg.support) (h2 : C₂ ∈ v₂.support) :
    tensor₂ M₁ M₂ α β v_bg v₂ (splice₂ M₁ M₂ α β C_bg C₂) = v_bg C_bg * v₂ C₂ := by
  unfold tensor₂ Finsupp.sum
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single C_bg]
  · rw [Finsupp.finsetSum_apply, Finset.sum_eq_single C₂]
    · simp
    · intro D₂ hD₂ hne; simp only [Finsupp.single_apply]; rw [if_neg]
      intro heq; exact hne (splice₂_inj rfl (fun _ => ⟨rfl, rfl⟩) (h2_agree D₂ hD₂ C₂ h2) heq).2
    · intro h; exact absurd h2 h
  · intro D_bg hDbg hne
    rw [Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun D₂ hD₂ => ?_
    simp only [Finsupp.single_apply]; rw [if_neg]
    intro heq
    have hbg' := hbg_agree D_bg hDbg C_bg hbg
    exact hne (splice₂_inj hbg'.1 hbg'.2 (h2_agree D₂ hD₂ C₂ h2) heq).1
  · intro h; exact absurd hbg h

lemma mem_support_tensor₂_exists {v_bg : (seqMachine M₁ M₂ α β).Config →₀ ℂ} {v₂ : M₂.Config →₀ ℂ}
    {C : (seqMachine M₁ M₂ α β).Config} (hC : C ∈ (tensor₂ M₁ M₂ α β v_bg v₂).support) :
    ∃ C_bg ∈ v_bg.support, ∃ C₂ ∈ v₂.support, C = splice₂ M₁ M₂ α β C_bg C₂ := by
  have hne := Finsupp.mem_support_iff.mp hC
  unfold tensor₂ Finsupp.sum at hne
  rw [Finsupp.finsetSum_apply] at hne
  obtain ⟨C_bg, hbg, hne1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [Finsupp.finsetSum_apply] at hne1
  obtain ⟨C₂, h2, hne2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne1
  refine ⟨C_bg, hbg, C₂, h2, ?_⟩
  by_contra hneC; exact hne2 (by simp [Ne.symm hneC])

lemma sqNorm_tensor₂ {v_bg : (seqMachine M₁ M₂ α β).Config →₀ ℂ} {v₂ : M₂.Config →₀ ℂ}
    (hbg_agree : ∀ C ∈ v_bg.support, ∀ C' ∈ v_bg.support,
      C.state = C'.state ∧
      ∀ s, C.cont (seqE₂ M₁ M₂ α β s) = C'.cont (seqE₂ M₁ M₂ α β s) ∧
        C.head (seqE₂ M₁ M₂ α β s) = C'.head (seqE₂ M₁ M₂ α β s))
    (h2_agree : ∀ C₂ ∈ v₂.support, ∀ C₂' ∈ v₂.support, C₂.state = C₂'.state) :
    (seqMachine M₁ M₂ α β).sqNorm (tensor₂ M₁ M₂ α β v_bg v₂) =
      (seqMachine M₁ M₂ α β).sqNorm v_bg * M₂.sqNorm v₂ := by
  have hsup : (tensor₂ M₁ M₂ α β v_bg v₂).support =
      (v_bg.support ×ˢ v₂.support).image (fun p => splice₂ M₁ M₂ α β p.1 p.2) := by
    ext C; simp only [Finset.mem_image, Finset.mem_product]
    constructor
    · intro hC; obtain ⟨C_bg, hbg, C₂, h2, rfl⟩ := mem_support_tensor₂_exists hC
      exact ⟨(C_bg, C₂), ⟨hbg, h2⟩, rfl⟩
    · rintro ⟨⟨C_bg, C₂⟩, ⟨hbg, h2⟩, rfl⟩
      rw [Finsupp.mem_support_iff, tensor₂_apply_splice₂ hbg_agree h2_agree hbg h2]
      exact mul_ne_zero (Finsupp.mem_support_iff.mp hbg) (Finsupp.mem_support_iff.mp h2)
  have hinj : Set.InjOn (fun p : (seqMachine M₁ M₂ α β).Config × M₂.Config => splice₂ M₁ M₂ α β p.1 p.2)
      ((v_bg.support ×ˢ v₂.support : Finset _) : Set _) := by
    rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
    rcases Finset.mem_product.mp h1 with ⟨ha1, hb1⟩
    rcases Finset.mem_product.mp h2 with ⟨ha2, hb2⟩
    have hbg' := hbg_agree a₁ ha1 a₂ ha2
    obtain ⟨ha, hb⟩ := splice₂_inj hbg'.1 hbg'.2 (h2_agree b₁ hb1 b₂ hb2) heq
    exact Prod.ext ha hb
  unfold Machine.sqNorm Finsupp.sum
  rw [hsup, Finset.sum_image (fun a ha b hb h => hinj ha hb h), Finset.sum_product, Finset.sum_mul]
  refine Finset.sum_congr rfl fun C_bg hbg => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun C₂ h2 => ?_
  dsimp only
  rw [tensor₂_apply_splice₂ hbg_agree h2_agree hbg h2, norm_mul, mul_pow]

lemma splice₂_mem_act_seqE₂ {q₂ : M₂.Q} (hq : M₂.isFinal q₂ = false) (s : M₂.T) :
    seqE₂ M₁ M₂ α β s ∈ (seqMachine M₁ M₂ α β).act (Sum.inr (Sum.inr (Sum.inl ⟨q₂, hq⟩))) ↔
    s ∈ M₂.act q₂ := by
  change seqE₂ M₁ M₂ α β s ∈ (M₂.act q₂).image (seqE₂ M₁ M₂ α β) ↔ s ∈ M₂.act q₂
  exact Finset.mem_image.trans ⟨fun ⟨s', hs', he⟩ => seqE₂_inj he ▸ hs', fun hs => ⟨s, hs, rfl⟩⟩

lemma splice₂_mask_eq (C_bg : (seqMachine M₁ M₂ α β).Config) {C₂ : M₂.Config}
    (hq : M₂.isFinal C₂.state = false) :
    (seqMachine M₁ M₂ α β).mask (Sum.inr (Sum.inr (Sum.inl ⟨C₂.state, hq⟩)) : (seqMachine M₁ M₂ α β).Q)
        (splice₂ M₁ M₂ α β C_bg C₂).scanned =
      fun t => match seqP₂ M₁ M₂ α β t with
        | some s => if s ∈ M₂.act C₂.state then M₂.mask C₂.state C₂.scanned s else Sym.blank
        | none => Sym.blank := by
  funext t; unfold Machine.mask
  rcases hp : seqP₂ M₁ M₂ α β t with _ | s
  · split_ifs with hmem
    · exfalso
      rcases Finset.mem_image.mp hmem with ⟨s, _, heq⟩
      rw [← heq, seqP₂_seqE₂] at hp; cases hp
    · rfl
  · have ht : t = seqE₂ M₁ M₂ α β s := (seqP₂_eq_some_iff t s).mp hp
    subst ht
    dsimp only
    by_cases hs : s ∈ M₂.act C₂.state
    · simp only [if_pos hs]
      split_ifs with hmem
      · rfl
      · exact absurd ((splice₂_mem_act_seqE₂ hq s).mpr hs) hmem
    · simp only [if_neg hs]
      split_ifs with hmem
      · exact absurd ((splice₂_mem_act_seqE₂ hq s).mp hmem) hs
      · rfl

lemma splice₂_record (C_bg : (seqMachine M₁ M₂ α β).Config) {C₂ : M₂.Config}
    (hq : M₂.isFinal C₂.state = false) :
    (splice₂ M₁ M₂ α β C_bg C₂).record = liftRec₂ M₁ M₂ α β C₂.record := by
  have hst : (splice₂ M₁ M₂ α β C_bg C₂).state = (Sum.inr (Sum.inr (Sum.inl ⟨C₂.state, hq⟩)) : (seqMachine M₁ M₂ α β).Q) := dif_pos hq
  have hsf : (seqMachine M₁ M₂ α β).isFinal (splice₂ M₁ M₂ α β C_bg C₂).state = false := by rw [hst]; rfl
  have hsg : (seqMachine M₁ M₂ α β).isGate (splice₂ M₁ M₂ α β C_bg C₂).state = M₂.isGate C₂.state := by rw [hst]; rfl
  have hsf' : ¬((seqMachine M₁ M₂ α β).isFinal (splice₂ M₁ M₂ α β C_bg C₂).state = true) := by simp [hsf]
  have hq' : ¬(M₂.isFinal C₂.state = true) := by simp [hq]
  unfold Machine.Config.record
  rw [if_neg hsf', if_neg hq', hsg]
  by_cases hg : M₂.isGate C₂.state = true
  · rw [if_pos hg, if_pos hg, hst]; simp [liftRec₂, hq]
  · rw [if_neg hg, if_neg hg, hst]; simp only [liftRec₂, dif_pos hq]; congr 1; exact splice₂_mask_eq C_bg hq

lemma splice₂_classicalNext (C_bg : (seqMachine M₁ M₂ α β).Config) {C₂ : M₂.Config}
    (hq : M₂.isFinal C₂.state = false) :
    (splice₂ M₁ M₂ α β C_bg C₂).classicalNext = splice₂ M₁ M₂ α β C_bg C₂.classicalNext := by
  set q : (seqMachine M₁ M₂ α β).Q := Sum.inr (Sum.inr (Sum.inl ⟨C₂.state, hq⟩))
  have hst : (splice₂ M₁ M₂ α β C_bg C₂).state = q := dif_pos hq
  have hcomp_mask : M₂.mask C₂.state
      (((seqMachine M₁ M₂ α β).mask q (splice₂ M₁ M₂ α β C_bg C₂).scanned) ∘ seqE₂ M₁ M₂ α β) =
      M₂.mask C₂.state C₂.scanned := by
    funext s
    have hms := congr_fun (splice₂_mask_eq C_bg hq) (seqE₂ M₁ M₂ α β s)
    rw [seqP₂_seqE₂] at hms
    change (if s ∈ M₂.act C₂.state then
      (seqMachine M₁ M₂ α β).mask q (splice₂ M₁ M₂ α β C_bg C₂).scanned (seqE₂ M₁ M₂ α β s) else Sym.blank) =
      (if s ∈ M₂.act C₂.state then C₂.scanned s else Sym.blank)
    rw [hms]; unfold Machine.mask; dsimp only; split_ifs <;> rfl
  let out := M₂.δ C₂.state (M₂.mask C₂.state C₂.scanned)
  have hδ_eq : (seqMachine M₁ M₂ α β).δ (splice₂ M₁ M₂ α β C_bg C₂).state
      ((seqMachine M₁ M₂ α β).mask (splice₂ M₁ M₂ α β C_bg C₂).state (splice₂ M₁ M₂ α β C_bg C₂).scanned) =
      (seqν₂ M₁ M₂ α β out.1,
        fun t => match seqP₂ M₁ M₂ α β t with
          | some s => out.2.1 s
          | none => (seqMachine M₁ M₂ α β).mask q (splice₂ M₁ M₂ α β C_bg C₂).scanned t,
        fun t => match seqP₂ M₁ M₂ α β t with
          | some s => out.2.2 s
          | none => Move.N) := by
    rw [hst]
    change (seqν₂ M₁ M₂ α β (M₂.δ C₂.state (M₂.mask C₂.state
        ((seqMachine M₁ M₂ α β).mask q (splice₂ M₁ M₂ α β C_bg C₂).scanned ∘ seqE₂ M₁ M₂ α β))).1,
      fun t => match seqP₂ M₁ M₂ α β t with
        | some s => (M₂.δ C₂.state (M₂.mask C₂.state
            ((seqMachine M₁ M₂ α β).mask q (splice₂ M₁ M₂ α β C_bg C₂).scanned ∘ seqE₂ M₁ M₂ α β))).2.1 s
        | none => (seqMachine M₁ M₂ α β).mask q (splice₂ M₁ M₂ α β C_bg C₂).scanned t,
      fun t => match seqP₂ M₁ M₂ α β t with
        | some s => (M₂.δ C₂.state (M₂.mask C₂.state
            ((seqMachine M₁ M₂ α β).mask q (splice₂ M₁ M₂ α β C_bg C₂).scanned ∘ seqE₂ M₁ M₂ α β))).2.2 s
        | none => Move.N) = _
    rw [hcomp_mask]
  apply config_ext
  · dsimp only [Machine.Config.classicalNext]; rw [hδ_eq]; rfl
  · intro t j
    dsimp only [Machine.Config.classicalNext]
    rcases hp : seqP₂ M₁ M₂ α β t with _ | s
    · split_ifs with hmem
      · exfalso
        rw [hst] at hmem
        rcases Finset.mem_image.mp hmem with ⟨s, _, heq⟩
        rw [← heq, seqP₂_seqE₂] at hp; cases hp
      · simp [splice₂, hp]
    · have ht : t = seqE₂ M₁ M₂ α β s := (seqP₂_eq_some_iff t s).mp hp
      subst ht
      split_ifs with hmem
      · have hs : s ∈ M₂.act C₂.state := (splice₂_mem_act_seqE₂ hq s).mp (hst ▸ hmem)
        rw [hδ_eq]; dsimp only [splice₂]; simp only [seqP₂_seqE₂, if_pos hs]; rfl
      · have hs : s ∉ M₂.act C₂.state := fun h => hmem (hst ▸ (splice₂_mem_act_seqE₂ hq s).mpr h)
        dsimp only [splice₂]; simp only [seqP₂_seqE₂, if_neg hs]
  · intro t
    dsimp only [Machine.Config.classicalNext]
    rw [hδ_eq]; dsimp only [splice₂]
    rcases hp : seqP₂ M₁ M₂ α β t with _ | s
    · simp only [Move.toInt, add_zero]
    · rfl

lemma splice₂_writeBits (C_bg : (seqMachine M₁ M₂ α β).Config) (C₂ : M₂.Config)
    {a : ℕ} (tp : Fin a → M₂.T) (ζ' : Fin a → Bool) :
    (splice₂ M₁ M₂ α β C_bg C₂).writeBits (seqE₂ M₁ M₂ α β ∘ tp) ζ' =
      (splice₂ M₁ M₂ α β C_bg { C₂ with cont := C₂.writeBits tp ζ' }).cont := by
  have hfold : ∀ (l : List (Fin a)) (acc : M₂.T → ℤ → Sym),
      l.foldl (fun f i => Function.update f (seqE₂ M₁ M₂ α β (tp i))
          (Function.update (f (seqE₂ M₁ M₂ α β (tp i)))
            ((splice₂ M₁ M₂ α β C_bg C₂).head (seqE₂ M₁ M₂ α β (tp i))) (Sym.ofBit (ζ' i))))
        (splice₂ M₁ M₂ α β C_bg { C₂ with cont := acc }).cont =
      (splice₂ M₁ M₂ α β C_bg { C₂ with
        cont := l.foldl (fun f i => Function.update f (tp i)
          (Function.update (f (tp i)) (C₂.head (tp i)) (Sym.ofBit (ζ' i)))) acc }).cont := by
    intro l
    induction l with
    | nil => intro acc; rfl
    | cons i l ih =>
        intro acc
        let acc' := Function.update acc (tp i) (Function.update (acc (tp i)) (C₂.head (tp i)) (Sym.ofBit (ζ' i)))
        have hstep :
            Function.update (splice₂ M₁ M₂ α β C_bg { C₂ with cont := acc }).cont (seqE₂ M₁ M₂ α β (tp i))
              (Function.update ((splice₂ M₁ M₂ α β C_bg { C₂ with cont := acc }).cont (seqE₂ M₁ M₂ α β (tp i)))
                ((splice₂ M₁ M₂ α β C_bg C₂).head (seqE₂ M₁ M₂ α β (tp i))) (Sym.ofBit (ζ' i))) =
            (splice₂ M₁ M₂ α β C_bg { C₂ with cont := acc' }).cont := by
          funext t z
          by_cases ht : t = seqE₂ M₁ M₂ α β (tp i)
          · subst ht
            refine (congr_fun (Function.update_self (seqE₂ M₁ M₂ α β (tp i) : (seqMachine M₁ M₂ α β).T) _ _) z).trans ?_
            simp [splice₂, seqP₂_seqE₂, acc']
          · rw [Function.update_of_ne ht]; dsimp only [splice₂, acc']
            rcases hp : seqP₂ M₁ M₂ α β t with _ | s
            · rfl
            · have hs : s ≠ tp i := fun h => ht (by rw [(seqP₂_eq_some_iff t s).mp hp, h])
              simp [Function.update_of_ne hs]
        exact (congrArg (fun g => l.foldl (fun f i => Function.update f (seqE₂ M₁ M₂ α β (tp i))
          (Function.update (f (seqE₂ M₁ M₂ α β (tp i)))
            ((splice₂ M₁ M₂ α β C_bg C₂).head (seqE₂ M₁ M₂ α β (tp i))) (Sym.ofBit (ζ' i)))) g) hstep).trans (ih acc')
  exact hfold (List.finRange a) C₂.cont

lemma splice₂_stepBasis (C_bg : (seqMachine M₁ M₂ α β).Config) {C₂ : M₂.Config}
    (hq : M₂.isFinal C₂.state = false) :
    (splice₂ M₁ M₂ α β C_bg C₂).stepBasis = C₂.stepBasis.mapDomain (splice₂ M₁ M₂ α β C_bg) := by
  have hst : (splice₂ M₁ M₂ α β C_bg C₂).state = Sum.inr (Sum.inr (Sum.inl ⟨C₂.state, hq⟩)) := dif_pos hq
  have hsf : (seqMachine M₁ M₂ α β).isFinal (splice₂ M₁ M₂ α β C_bg C₂).state = false := by rw [hst]; rfl
  have hsg : (seqMachine M₁ M₂ α β).isGate (splice₂ M₁ M₂ α β C_bg C₂).state = M₂.isGate C₂.state := by rw [hst]; rfl
  have hsf' : ¬((seqMachine M₁ M₂ α β).isFinal (splice₂ M₁ M₂ α β C_bg C₂).state = true) := by simp [hsf]
  have hq' : ¬(M₂.isFinal C₂.state = true) := by simp [hq]
  unfold Machine.Config.stepBasis
  rw [if_neg hsf', if_neg hq', hsg]
  by_cases hg : M₂.isGate C₂.state = true
  · rw [if_pos hg, if_pos hg]; dsimp only [Machine.Config.gateImage]; rw [hst]
    have hsc : ∀ i : Fin (M₂.gate C₂.state).arity,
        (splice₂ M₁ M₂ α β C_bg C₂).scanned (seqE₂ M₁ M₂ α β (M₂.gtapes C₂.state i)) =
        C₂.scanned (M₂.gtapes C₂.state i) := by
      intro i
      change (splice₂ M₁ M₂ α β C_bg C₂).cont (seqE₂ M₁ M₂ α β (M₂.gtapes C₂.state i))
        ((splice₂ M₁ M₂ α β C_bg C₂).head (seqE₂ M₁ M₂ α β (M₂.gtapes C₂.state i))) = _
      rw [splice₂_cont_seqE₂, splice₂_head_seqE₂]; rfl
    have hmv_eq : ∀ (c : M₂.T → ℤ → Sym),
        ({ state := (seqMachine M₁ M₂ α β).gnext (Sum.inr (Sum.inr (Sum.inl ⟨C₂.state, hq⟩))),
           cont := (splice₂ M₁ M₂ α β C_bg ({ C₂ with cont := c })).cont,
           head := fun t => (splice₂ M₁ M₂ α β C_bg C₂).head t +
             ((seqMachine M₁ M₂ α β).gmove (Sum.inr (Sum.inr (Sum.inl ⟨C₂.state, hq⟩))) t).toInt } :
          (seqMachine M₁ M₂ α β).Config) =
        splice₂ M₁ M₂ α β C_bg ({ state := M₂.gnext C₂.state, cont := c, head := fun s => C₂.head s + (M₂.gmove C₂.state s).toInt } : M₂.Config) := by
      intro c; apply config_ext
      · rfl
      · intro _ _; rfl
      · intro t; dsimp only [splice₂, seqMachine]; cases seqP₂ M₁ M₂ α β t <;> simp [Move.toInt]
    by_cases hb : ∀ i, C₂.scanned (M₂.gtapes C₂.state i) = Sym.b0 ∨
        C₂.scanned (M₂.gtapes C₂.state i) = Sym.b1
    · have hb' : ∀ i : Fin (M₂.gate C₂.state).arity,
          (splice₂ M₁ M₂ α β C_bg C₂).scanned (seqE₂ M₁ M₂ α β (M₂.gtapes C₂.state i)) = Sym.b0 ∨
          (splice₂ M₁ M₂ α β C_bg C₂).scanned (seqE₂ M₁ M₂ α β (M₂.gtapes C₂.state i)) = Sym.b1 := by
        intro i; rw [hsc]; exact hb i
      change (if ∀ i, (splice₂ M₁ M₂ α β C_bg C₂).scanned (seqE₂ M₁ M₂ α β (M₂.gtapes C₂.state i)) = Sym.b0 ∨
          (splice₂ M₁ M₂ α β C_bg C₂).scanned (seqE₂ M₁ M₂ α β (M₂.gtapes C₂.state i)) = Sym.b1 then _ else _) = _
      rw [if_pos hb', if_pos hb, Finsupp.mapDomain_finsetSum]
      refine Finset.sum_congr rfl fun ζ' _ => ?_
      rw [Finsupp.mapDomain_single]; congr 1
      rw [← hmv_eq (C₂.writeBits (M₂.gtapes C₂.state) ζ')]
      apply config_ext
      · rfl
      · intro t j; exact congr_fun (congr_fun (splice₂_writeBits C_bg C₂ (M₂.gtapes C₂.state) ζ') t) j
      · intro _; rfl
    · have hb' : ¬(∀ i : Fin (M₂.gate C₂.state).arity,
          (splice₂ M₁ M₂ α β C_bg C₂).scanned (seqE₂ M₁ M₂ α β (M₂.gtapes C₂.state i)) = Sym.b0 ∨
          (splice₂ M₁ M₂ α β C_bg C₂).scanned (seqE₂ M₁ M₂ α β (M₂.gtapes C₂.state i)) = Sym.b1) := by
        intro h; apply hb; intro i; rw [← hsc]; exact h i
      change (if ∀ i, (splice₂ M₁ M₂ α β C_bg C₂).scanned (seqE₂ M₁ M₂ α β (M₂.gtapes C₂.state i)) = Sym.b0 ∨
          (splice₂ M₁ M₂ α β C_bg C₂).scanned (seqE₂ M₁ M₂ α β (M₂.gtapes C₂.state i)) = Sym.b1 then _ else _) = _
      rw [if_neg hb', if_neg hb, Finsupp.mapDomain_single]; congr 1; exact hmv_eq C₂.cont
  · rw [if_neg hg, if_neg hg, Finsupp.mapDomain_single, splice₂_classicalNext C_bg hq]

lemma liftRec₂_inj_on_nonfinal {r₁ r₂ : M₂.Record} {C₁ C₂ : M₂.Config}
    (hf₁ : M₂.isFinal C₁.state = false) (hf₂ : M₂.isFinal C₂.state = false)
    (hr₁ : C₁.record = r₁) (hr₂ : C₂.record = r₂)
    (heq : liftRec₂ M₁ M₂ α β r₁ = liftRec₂ M₁ M₂ α β r₂) : r₁ = r₂ := by
  have hf₁' : ¬(M₂.isFinal C₁.state = true) := by simp [hf₁]
  have hf₂' : ¬(M₂.isFinal C₂.state = true) := by simp [hf₂]
  rw [← hr₁, ← hr₂] at heq ⊢
  unfold Machine.Config.record at heq ⊢
  rw [if_neg hf₁', if_neg hf₂'] at heq ⊢
  by_cases hg₁ : M₂.isGate C₁.state = true <;> by_cases hg₂ : M₂.isGate C₂.state = true
  · rw [if_pos hg₁, if_pos hg₂] at heq ⊢
    simp only [liftRec₂, dif_pos hf₁, dif_pos hf₂] at heq
    injection heq with h1; injection h1 with h2; injection h2 with h3; injection h3 with h4
    exact congrArg Machine.Record.gt (congrArg Subtype.val h4)
  · rw [if_pos hg₁, if_neg hg₂] at heq; simp only [liftRec₂, dif_pos hf₁, dif_pos hf₂] at heq; cases heq
  · rw [if_neg hg₁, if_pos hg₂] at heq; simp only [liftRec₂, dif_pos hf₁, dif_pos hf₂] at heq; cases heq
  · rw [if_neg hg₁, if_neg hg₂] at heq ⊢
    simp only [liftRec₂, dif_pos hf₁, dif_pos hf₂] at heq
    injection heq with hq hσ; injection hq with hq1; injection hq1 with hq2; injection hq2 with hq3
    have hst : C₁.state = C₂.state := congrArg Subtype.val hq3
    congr 1; funext s
    have hs := congr_fun hσ (seqE₂ M₁ M₂ α β s); simp only [seqP₂_seqE₂] at hs
    by_cases hact : s ∈ M₂.act C₁.state
    · have hact₂ : s ∈ M₂.act C₂.state := hst ▸ hact; simpa [hact, hact₂] using hs
    · have hact₂ : s ∉ M₂.act C₂.state := hst ▸ hact; simp [Machine.mask, hact, hact₂]

lemma seq_step_proj_tensor₂ {v_bg : (seqMachine M₁ M₂ α β).Config →₀ ℂ} {v₂ : M₂.Config →₀ ℂ}
    (hbg_agree : ∀ C ∈ v_bg.support, ∀ C' ∈ v_bg.support,
      C.state = C'.state ∧
      ∀ s, C.cont (seqE₂ M₁ M₂ α β s) = C'.cont (seqE₂ M₁ M₂ α β s) ∧
        C.head (seqE₂ M₁ M₂ α β s) = C'.head (seqE₂ M₁ M₂ α β s))
    (hnonfin : ∀ C₂ ∈ v₂.support, M₂.isFinal C₂.state = false)
    (h2_agree : ∀ C₂ ∈ v₂.support, ∀ C₂' ∈ v₂.support, C₂.state = C₂'.state)
    {r₂ : M₂.Record}
    (hr₂_nf : ∀ C₂ ∈ v₂.support, liftRec₂ M₁ M₂ α β C₂.record = liftRec₂ M₁ M₂ α β r₂ → C₂.record = r₂) :
    (seqMachine M₁ M₂ α β).step
      ((seqMachine M₁ M₂ α β).proj (liftRec₂ M₁ M₂ α β r₂) (tensor₂ M₁ M₂ α β v_bg v₂)) =
    tensor₂ M₁ M₂ α β v_bg (M₂.step (M₂.proj r₂ v₂)) := by
  have hproj : (seqMachine M₁ M₂ α β).proj (liftRec₂ M₁ M₂ α β r₂) (tensor₂ M₁ M₂ α β v_bg v₂) =
      tensor₂ M₁ M₂ α β v_bg (M₂.proj r₂ v₂) := by
    have h2_proj_agree : ∀ C₂ ∈ (M₂.proj r₂ v₂).support, ∀ C₂' ∈ (M₂.proj r₂ v₂).support,
        C₂.state = C₂'.state :=
      fun C₂ hC₂ C₂' hC₂' => h2_agree C₂ (mem_support_proj hC₂).1 C₂' (mem_support_proj hC₂').1
    ext C
    change (if C.record = liftRec₂ M₁ M₂ α β r₂ then tensor₂ M₁ M₂ α β v_bg v₂ C else 0) =
      tensor₂ M₁ M₂ α β v_bg (M₂.proj r₂ v₂) C
    by_cases hC : ∃ C_bg ∈ v_bg.support, ∃ C₂ ∈ v₂.support, splice₂ M₁ M₂ α β C_bg C₂ = C
    · rcases hC with ⟨C_bg, hbg, C₂, h2, rfl⟩
      rw [tensor₂_apply_splice₂ hbg_agree h2_agree hbg h2, splice₂_record C_bg (hnonfin C₂ h2)]
      by_cases hrec : C₂.record = r₂
      · rw [if_pos (congrArg (liftRec₂ M₁ M₂ α β) hrec)]
        have h2p : C₂ ∈ (M₂.proj r₂ v₂).support := by
          simp [Machine.proj, Finsupp.mem_support_iff, hrec, Finsupp.mem_support_iff.mp h2]
        rw [tensor₂_apply_splice₂ hbg_agree h2_proj_agree hbg h2p]; simp [Machine.proj, hrec]
      · rw [if_neg (fun heq => hrec (hr₂_nf C₂ h2 heq))]
        symm; by_contra hne
        obtain ⟨D_bg, hDbg, D₂, hD2, heq⟩ := mem_support_tensor₂_exists (Finsupp.mem_support_iff.mpr hne)
        have hD2v := mem_support_proj hD2
        have hbg' := hbg_agree C_bg hbg D_bg hDbg
        exact hrec ((splice₂_inj hbg'.1 hbg'.2 (h2_agree C₂ h2 D₂ hD2v.1) heq).2 ▸ hD2v.2)
    · push Not at hC
      have h1 : tensor₂ M₁ M₂ α β v_bg v₂ C = 0 := by
        by_contra hne
        obtain ⟨C_bg, hbg, C₂, h2, heq⟩ := mem_support_tensor₂_exists (Finsupp.mem_support_iff.mpr hne)
        exact hC C_bg hbg C₂ h2 heq.symm
      have h2 : tensor₂ M₁ M₂ α β v_bg (M₂.proj r₂ v₂) C = 0 := by
        by_contra hne
        obtain ⟨C_bg, hbg, C₂, h2, heq⟩ := mem_support_tensor₂_exists (Finsupp.mem_support_iff.mpr hne)
        exact hC C_bg hbg C₂ (mem_support_proj h2).1 heq.symm
      rw [h1, h2, ite_self]
  rw [hproj]; unfold tensor₂; rw [Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun C_bg _ => ?_
  dsimp only; rw [Finsupp.sum, map_sum]
  have hstep2 : M₂.step (M₂.proj r₂ v₂) =
      ∑ C₂ ∈ (M₂.proj r₂ v₂).support, (M₂.proj r₂ v₂) C₂ • C₂.stepBasis := by
    simp [Machine.step, Finsupp.linearCombination_apply, Finsupp.sum]
  have hsum_step : ∀ (w : M₂.Config →₀ ℂ),
      (w.sum fun C₂ b => Finsupp.single (splice₂ M₁ M₂ α β C_bg C₂) (v_bg C_bg * b)) =
      v_bg C_bg • w.mapDomain (splice₂ M₁ M₂ α β C_bg) := by
    intro w; unfold Finsupp.mapDomain Finsupp.sum; rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun C₂ _ => by rw [Finsupp.smul_single, smul_eq_mul]
  rw [hsum_step (M₂.step (M₂.proj r₂ v₂)), hstep2, Finsupp.mapDomain_finsetSum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun C₂ hC₂ => ?_
  rw [Finsupp.mapDomain_smul, smul_smul, Machine.step, Finsupp.linearCombination_single]
  rw [splice₂_stepBasis C_bg (hnonfin C₂ (mem_support_proj hC₂).1)]

lemma seq_branch_phase3 (h₂ : RunSafe M₂) (y : List Bool)
    {v_bg : (seqMachine M₁ M₂ α β).Config →₀ ℂ}
    (hbg_init : ∀ C ∈ v_bg.support, C.state = seqν₂ M₁ M₂ α β M₂.init ∧
      ∀ s, C.cont (seqE₂ M₁ M₂ α β s) = (M₂.initConfig y).cont s ∧
        C.head (seqE₂ M₁ M₂ α β s) = 0)
    (ρ₂ : List M₂.Record) (hne : M₂.branch y ρ₂ ≠ 0)
    (hpref : ∀ j < ρ₂.length, ∀ C₂ ∈ (M₂.branch y (ρ₂.take j)).support, M₂.isFinal C₂.state = false) :
    (ρ₂.map (liftRec₂ M₁ M₂ α β)).foldl
      (fun w rec => (seqMachine M₁ M₂ α β).step ((seqMachine M₁ M₂ α β).proj rec w)) v_bg =
    tensor₂ M₁ M₂ α β v_bg (M₂.branch y ρ₂) := by
  have hbg_agree : ∀ C ∈ v_bg.support, ∀ C' ∈ v_bg.support,
      C.state = C'.state ∧
      ∀ s, C.cont (seqE₂ M₁ M₂ α β s) = C'.cont (seqE₂ M₁ M₂ α β s) ∧
        C.head (seqE₂ M₁ M₂ α β s) = C'.head (seqE₂ M₁ M₂ α β s) := by
    intro C hC C' hC'
    rcases hbg_init C hC with ⟨hs, ht⟩; rcases hbg_init C' hC' with ⟨hs', ht'⟩
    exact ⟨hs.trans hs'.symm, fun s => ⟨(ht s).1.trans (ht' s).1.symm, (ht s).2.trans (ht' s).2.symm⟩⟩
  induction ρ₂ using List.reverseRecOn with
  | nil =>
      simp only [List.map_nil, List.foldl_nil, Machine.branch]
      exact (tensor₂_single_right hbg_init).symm
  | append_singleton ρ₂ r₂ ih =>
      have hne_prev : M₂.branch y ρ₂ ≠ 0 := by
        intro h0; rw [branch_append_singleton, h0] at hne; simp [Machine.proj, Finsupp.filter_zero] at hne
      have hpref' : ∀ j < ρ₂.length, ∀ C₂ ∈ (M₂.branch y (ρ₂.take j)).support, M₂.isFinal C₂.state = false := by
        intro j hj C₂ hC₂
        have htake : (ρ₂ ++ [r₂]).take j = ρ₂.take j := List.take_append_of_le_length (le_of_lt hj)
        exact hpref j (by simp; omega) C₂ (by rwa [htake])
      have hnonfin : ∀ C₂ ∈ (M₂.branch y ρ₂).support, M₂.isFinal C₂.state = false := by
        intro C₂ hC₂
        have htake : (ρ₂ ++ [r₂]).take ρ₂.length = ρ₂ := by simp
        exact hpref ρ₂.length (by simp) C₂ (by rwa [htake])
      have hex : ∃ D₂ ∈ (M₂.branch y ρ₂).support, D₂.record = r₂ := by
        have hproj_ne : M₂.proj r₂ (M₂.branch y ρ₂) ≠ 0 := by
          intro h0; rw [branch_append_singleton, h0, map_zero] at hne; exact hne rfl
        obtain ⟨D₂, hD₂⟩ := Finsupp.support_nonempty_iff.mpr hproj_ne
        exact ⟨D₂, mem_support_proj hD₂⟩
      rcases hex with ⟨D₂, hD₂, hDr⟩
      rw [List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil,
          ih hne_prev hpref', branch_append_singleton]
      refine seq_step_proj_tensor₂ hbg_agree hnonfin
        (fun C₂ hC₂ C₂' hC₂' => (branch_classicalAgree h₂.toGateSafe y ρ₂ C₂ hC₂ C₂' hC₂').1) ?_
      intro C₂ hC₂ heq
      exact liftRec₂_inj_on_nonfinal (hnonfin C₂ hC₂) (hnonfin D₂ hD₂) rfl hDr heq

end Phase3

/-! ## Section 7: Four-Phase Trace Composition, Lower Bound, and Lemma 3.9 -/

section MainProof

lemma extSeqs_length {M : Machine} (x : List Bool) (ρ₀ : List M.Record) (u : ℕ) :
    ∀ ν ∈ M.extSeqs x ρ₀ u, ν.length = u := by
  induction u with
  | zero => intro ν hν; simp [Machine.extSeqs] at hν; simp [hν]
  | succ u ih =>
      intro ν hν
      simp only [Machine.extSeqs, Finset.mem_biUnion, Finset.mem_image] at hν
      rcases hν with ⟨μ, hμ, r, _, rfl⟩
      simp [ih μ hμ]

lemma recSeqs_length {M : Machine} {x : List Bool} {s : ℕ} {ρ : List M.Record}
    (hρ : ρ ∈ M.recSeqs x s) : ρ.length = s :=
  extSeqs_length x [] s ρ hρ

lemma mem_stringsUpTo_iff {n : ℕ} {w : List Bool} :
    w ∈ stringsUpTo n ↔ w.length ≤ n := by
  simp only [stringsUpTo, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, hk, f, rfl⟩; simp; omega
  · intro hle
    refine ⟨w.length, Nat.lt_succ_of_le hle, fun i => w[i.1], ?_⟩
    apply List.ext_getElem (by simp)
    intro i h1 h2; simp

lemma config_output_eq_of_cont_eq {M : Machine} {C₁ C₂ : M.Config}
    (h : C₁.cont M.outT = C₂.cont M.outT) : C₁.output = C₂.output := by
  have hlen : C₁.outLen = C₂.outLen := by simp only [Machine.Config.outLen, h]
  apply List.ext_getElem (by simp [Machine.Config.output, hlen])
  intro i h1 h2; simp [Machine.Config.output, h]

lemma outputProb_eq_sum_branches {M : Machine} (hM : GateSafe M)
    (hout : M.kind M.outT = TapeKind.classical) (x : List Bool) {s : ℕ} (hs : 1 ≤ s) (w : List Bool) :
    M.outputProb x s w =
      ∑ ρ ∈ (M.recSeqs x s).filter (fun ρ => M.branch x ρ ≠ 0 ∧
          ∀ C ∈ (M.branch x ρ).support, M.isFinal C.state = true ∧ C.output = w),
        M.sqNorm (M.branch x ρ) := by
  have hs0 : s ≠ 0 := by omega
  unfold Machine.outputProb
  rw [if_neg hs0, Finset.sum_filter]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  by_cases hne : M.branch x ρ = 0
  · simp [hne]
  · obtain ⟨C₀, hC₀⟩ := Finsupp.support_nonempty_iff.mpr hne
    have hagree := branch_classicalAgree hM x ρ
    have hall_eq : ∀ C ∈ (M.branch x ρ).support,
        C.state = C₀.state ∧ C.output = C₀.output := by
      intro C hC
      rcases hagree C hC C₀ hC₀ with ⟨hst, _, hcl⟩
      exact ⟨hst, config_output_eq_of_cont_eq (hcl M.outT hout)⟩
    by_cases hp : M.isFinal C₀.state = true ∧ C₀.output = w
    · have hall : ∀ C ∈ (M.branch x ρ).support, M.isFinal C.state = true ∧ C.output = w := by
        intro C hC; rcases hall_eq C hC with ⟨hs1, ho1⟩; rw [hs1, ho1]; exact hp
      rw [if_pos ⟨hne, hall⟩, Finset.filter_true_of_mem (fun C hC => hall C hC)]
      rfl
    · have hnot : ¬(M.branch x ρ ≠ 0 ∧ ∀ C ∈ (M.branch x ρ).support,
          M.isFinal C.state = true ∧ C.output = w) :=
        fun h => hp (h.2 C₀ hC₀)
      rw [if_neg hnot]
      refine Finset.sum_eq_zero fun C hC => ?_
      rcases Finset.mem_filter.mp hC with ⟨hCs, hCp⟩
      rcases hall_eq C hCs with ⟨hs1, ho1⟩
      exact absurd (hs1 ▸ ho1 ▸ hCp) hp

lemma sum_outputProb_finset_le {M : Machine} (hM : GateSafe M)
    (hout : M.kind M.outT = TapeKind.classical) (x : List Bool) {s : ℕ} (hs : 1 ≤ s)
    (W : Finset (List Bool)) :
    ∑ w ∈ W, M.outputProb x s w ≤
      ∑ ρ ∈ (M.recSeqs x s).filter (fun ρ => ∀ C ∈ (M.branch x ρ).support, M.isFinal C.state = true),
        M.sqNorm (M.branch x ρ) := by
  let F : List Bool → Finset (List M.Record) := fun w =>
    (M.recSeqs x s).filter (fun ρ => M.branch x ρ ≠ 0 ∧
      ∀ C ∈ (M.branch x ρ).support, M.isFinal C.state = true ∧ C.output = w)
  have hdisj : Set.PairwiseDisjoint (W : Set (List Bool)) F := by
    intro w₁ _ w₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro ρ h1 h2
    rcases (Finset.mem_filter.mp h1).2 with ⟨hbn, hall1⟩
    rcases (Finset.mem_filter.mp h2).2 with ⟨_, hall2⟩
    obtain ⟨C, hC⟩ := Finsupp.support_nonempty_iff.mpr hbn
    exact hne ((hall1 C hC).2.symm.trans (hall2 C hC).2)
  have hsub : W.biUnion F ⊆
      (M.recSeqs x s).filter (fun ρ => ∀ C ∈ (M.branch x ρ).support, M.isFinal C.state = true) := by
    intro ρ hρ
    rcases Finset.mem_biUnion.mp hρ with ⟨w, _, hmem⟩
    rcases Finset.mem_filter.mp hmem with ⟨hrec, _, hall⟩
    exact Finset.mem_filter.mpr ⟨hrec, fun C hC => (hall C hC).1⟩
  calc
    ∑ w ∈ W, M.outputProb x s w
        = ∑ w ∈ W, ∑ ρ ∈ F w, M.sqNorm (M.branch x ρ) :=
          Finset.sum_congr rfl fun w _ => outputProb_eq_sum_branches hM hout x hs w
    _ = ∑ ρ ∈ W.biUnion F, M.sqNorm (M.branch x ρ) := (Finset.sum_biUnion hdisj).symm
    _ ≤ ∑ ρ ∈ (M.recSeqs x s).filter (fun ρ => ∀ C ∈ (M.branch x ρ).support, M.isFinal C.state = true),
          M.sqNorm (M.branch x ρ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sqNorm_nonneg _

lemma sum_outputProb_stringsUpTo_eq_one {M : Machine} (hM : RunSafe M) (x : List Bool)
    {s : ℕ} (hs : 1 ≤ s) (hhalt : M.HaltsWithin x s) :
    ∑ w ∈ stringsUpTo s, M.outputProb x s w = 1 := by
  let F : List Bool → Finset (List M.Record) := fun w =>
    (M.recSeqs x s).filter (fun ρ => M.branch x ρ ≠ 0 ∧
      ∀ C ∈ (M.branch x ρ).support, M.isFinal C.state = true ∧ C.output = w)
  have hdisj : Set.PairwiseDisjoint (stringsUpTo s : Set (List Bool)) F := by
    intro w₁ _ w₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro ρ h1 h2
    rcases (Finset.mem_filter.mp h1).2 with ⟨hbn, hall1⟩
    rcases (Finset.mem_filter.mp h2).2 with ⟨_, hall2⟩
    obtain ⟨C, hC⟩ := Finsupp.support_nonempty_iff.mpr hbn
    exact hne ((hall1 C hC).2.symm.trans (hall2 C hC).2)
  have heq_set : (stringsUpTo s).biUnion F = (M.recSeqs x s).filter (fun ρ => M.branch x ρ ≠ 0) := by
    ext ρ
    simp only [Finset.mem_biUnion, Finset.mem_filter, F]
    constructor
    · rintro ⟨_, _, hrec, hne, _⟩; exact ⟨hrec, hne⟩
    · rintro ⟨hrec, hne⟩
      obtain ⟨C₀, hC₀⟩ := Finsupp.support_nonempty_iff.mpr hne
      have hlen : ρ.length = s := recSeqs_length hrec
      have hout_ok : OutTapeOK s (C₀.cont M.outT) := hlen ▸ (hM.reach_ok x ρ C₀ hC₀).2.2.2.1
      have hw_mem : C₀.output ∈ stringsUpTo s :=
        mem_stringsUpTo_iff.mpr (outTapeOK_output_props C₀ hout_ok).1
      refine ⟨C₀.output, hw_mem, hrec, hne, fun C hC => ⟨hhalt ρ hrec C hC, ?_⟩⟩
      exact config_output_eq_of_cont_eq ((branch_classicalAgree hM.toGateSafe x ρ C hC C₀ hC₀).2.2 M.outT hM.out_kind)
  calc
    ∑ w ∈ stringsUpTo s, M.outputProb x s w
        = ∑ w ∈ stringsUpTo s, ∑ ρ ∈ F w, M.sqNorm (M.branch x ρ) :=
          Finset.sum_congr rfl fun w _ => outputProb_eq_sum_branches hM.toGateSafe hM.out_kind x hs w
    _ = ∑ ρ ∈ (stringsUpTo s).biUnion F, M.sqNorm (M.branch x ρ) := (Finset.sum_biUnion hdisj).symm
    _ = ∑ ρ ∈ (M.recSeqs x s).filter (fun ρ => M.branch x ρ ≠ 0), M.sqNorm (M.branch x ρ) := by rw [heq_set]
    _ = ∑ ρ ∈ M.recSeqs x s, M.sqNorm (M.branch x ρ) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun ρ _ => ?_
          split_ifs with hne
          · rfl
          · push Not at hne; simp [hne, Machine.sqNorm]
    _ = 1 := sum_sqNorm_recSeqs hM.toGateSafe x s

def isPhase1Rec {M₁ M₂ : Machine} {α : Routine 2} {β : Routine 3}
    (r : (seqMachine M₁ M₂ α β).Record) : Bool :=
  match r with
  | .cl (Sum.inl _) _ => true
  | .gt (Sum.inl _) => true
  | _ => false

def isPhase3Rec {M₁ M₂ : Machine} {α : Routine 2} {β : Routine 3}
    (r : (seqMachine M₁ M₂ α β).Record) : Bool :=
  match r with
  | .cl (Sum.inr (Sum.inr (Sum.inl _))) _ => true
  | .gt (Sum.inr (Sum.inr (Sum.inl _))) => true
  | _ => false

lemma isPhase1Rec_liftRec₁ {M₁ M₂ : Machine} {α : Routine 2} {β : Routine 3}
    {C₁ : M₁.Config} (hf : M₁.isFinal C₁.state = false) :
    isPhase1Rec (liftRec₁ M₁ M₂ α β C₁.record) = true := by
  unfold Machine.Config.record
  rw [if_neg (by simp [hf])]
  split_ifs <;> simp [liftRec₁, hf, isPhase1Rec]

lemma isPhase3Rec_liftRec₁ {M₁ M₂ : Machine} {α : Routine 2} {β : Routine 3}
    {C₁ : M₁.Config} (hf : M₁.isFinal C₁.state = false) :
    isPhase3Rec (liftRec₁ M₁ M₂ α β C₁.record) = false := by
  unfold Machine.Config.record
  rw [if_neg (by simp [hf])]
  split_ifs <;> simp [liftRec₁, hf, isPhase3Rec]

lemma isPhase3Rec_liftRec₂ {M₁ M₂ : Machine} {α : Routine 2} {β : Routine 3}
    {C₂ : M₂.Config} (hf : M₂.isFinal C₂.state = false) :
    isPhase3Rec (liftRec₂ M₁ M₂ α β C₂.record) = true := by
  unfold Machine.Config.record
  rw [if_neg (by simp [hf])]
  split_ifs <;> simp [liftRec₂, hf, isPhase3Rec]

lemma isPhase1Rec_liftRec₂ {M₁ M₂ : Machine} {α : Routine 2} {β : Routine 3}
    {C₂ : M₂.Config} (hf : M₂.isFinal C₂.state = false) :
    isPhase1Rec (liftRec₂ M₁ M₂ α β C₂.record) = false := by
  unfold Machine.Config.record
  rw [if_neg (by simp [hf])]
  split_ifs <;> simp [liftRec₂, hf, isPhase1Rec]

lemma map_liftRec_inj {M : Machine} {β : Type} (f : M.Record → β)
    (hinj : ∀ {r₁ r₂ : M.Record} {C₁ C₂ : M.Config},
      M.isFinal C₁.state = false → M.isFinal C₂.state = false →
      C₁.record = r₁ → C₂.record = r₂ → f r₁ = f r₂ → r₁ = r₂)
    (x : List Bool) {ρ ρ' : List M.Record}
    (hne : M.branch x ρ ≠ 0) (hne' : M.branch x ρ' ≠ 0)
    (hpref : ∀ j < ρ.length, ∀ C ∈ (M.branch x (ρ.take j)).support, M.isFinal C.state = false)
    (hpref' : ∀ j < ρ'.length, ∀ C ∈ (M.branch x (ρ'.take j)).support, M.isFinal C.state = false)
    (heq : ρ.map f = ρ'.map f) : ρ = ρ' := by
  have hlen : ρ.length = ρ'.length := by have := congrArg List.length heq; simpa using this
  induction ρ using List.reverseRecOn generalizing ρ' with
  | nil => cases ρ' with | nil => rfl | cons _ _ => simp at hlen
  | append_singleton p r ih =>
      induction ρ' using List.reverseRecOn with
      | nil => simp at hlen
      | append_singleton p' r' _ =>
          have hlen_p : p.length = p'.length := by simp at hlen; omega
          simp only [List.map_append, List.map_singleton] at heq
          rcases List.append_inj heq (by simp [hlen_p]) with ⟨heq_p, heq_r_list⟩
          have heq_r : f r = f r' := (List.cons.inj heq_r_list).1
          have hne_p : M.branch x p ≠ 0 := by
            intro h0; rw [branch_append_singleton, h0] at hne; simp [Machine.proj, Finsupp.filter_zero] at hne
          have hne_p' : M.branch x p' ≠ 0 := by
            intro h0; rw [branch_append_singleton, h0] at hne'; simp [Machine.proj, Finsupp.filter_zero] at hne'
          have hpref_p : ∀ j < p.length, ∀ C ∈ (M.branch x (p.take j)).support, M.isFinal C.state = false := by
            intro j hj C hC
            have htake : (p ++ [r]).take j = p.take j := List.take_append_of_le_length (le_of_lt hj)
            exact hpref j (by simp; omega) C (by rwa [htake])
          have hpref_p' : ∀ j < p'.length, ∀ C ∈ (M.branch x (p'.take j)).support, M.isFinal C.state = false := by
            intro j hj C hC
            have htake : (p' ++ [r']).take j = p'.take j := List.take_append_of_le_length (le_of_lt hj)
            exact hpref' j (by simp; omega) C (by rwa [htake])
          have hp_eq : p = p' := ih hne_p hne_p' hpref_p hpref_p' heq_p hlen_p
          subst hp_eq
          have hex1 : ∃ D₁ ∈ (M.branch x p).support, D₁.record = r := by
            have hproj : M.proj r (M.branch x p) ≠ 0 := by
              intro h0; rw [branch_append_singleton, h0, map_zero] at hne; exact hne rfl
            obtain ⟨D₁, hD₁⟩ := Finsupp.support_nonempty_iff.mpr hproj
            exact ⟨D₁, mem_support_proj hD₁⟩
          have hex2 : ∃ D₂ ∈ (M.branch x p).support, D₂.record = r' := by
            have hproj : M.proj r' (M.branch x p) ≠ 0 := by
              intro h0; rw [branch_append_singleton, h0, map_zero] at hne'; exact hne' rfl
            obtain ⟨D₂, hD₂⟩ := Finsupp.support_nonempty_iff.mpr hproj
            exact ⟨D₂, mem_support_proj hD₂⟩
          rcases hex1 with ⟨D₁, hD₁, hDr₁⟩; rcases hex2 with ⟨D₂, hD₂, hDr₂⟩
          have hf₁ : M.isFinal D₁.state = false := hpref p.length (by simp) D₁ (by simpa using hD₁)
          have hf₂ : M.isFinal D₂.state = false := hpref p.length (by simp) D₂ (by simpa using hD₂)
          rw [hinj hf₁ hf₂ hDr₁ hDr₂ heq_r]

private lemma seqEα_ne_seqE₂_of_ne {M₁ M₂ : Machine} {α : Routine 2} {β : Routine 3}
    {s : M₂.T} (hs : s ≠ M₂.inT) (t : RTape 2 α.nWork) :
    seqEα M₁ M₂ α β t ≠ seqE₂ M₁ M₂ α β s := by
  cases t with
  | src i =>
      fin_cases i
      · intro h; cases h
      · exact seqE₁_ne_seqE₂ M₁.outT s
  | tgt => intro h; exact hs (seqE₂_inj h).symm
  | wk i => intro h; cases h

private lemma seqEα_ne_out {M₁ M₂ : Machine} {α : Routine 2} {β : Routine 3}
    (hio₁ : M₁.inT ≠ M₁.outT) (t : RTape 2 α.nWork) :
    seqEα M₁ M₂ α β t ≠ SeqT.out := by
  cases t with
  | src i =>
      fin_cases i
      · intro h; cases h
      · change seqE₁ M₁ M₂ α β M₁.outT ≠ SeqT.out
        simp [seqE₁, SeqT.out, hio₁.symm]
  | tgt => intro h; cases h
  | wk i => intro h; cases h

private lemma seqEα_ne_seqEβ_wk {M₁ M₂ : Machine} {α : Routine 2} {β : Routine 3}
    (hio₁ : M₁.inT ≠ M₁.outT) (i : Fin β.nWork) (t : RTape 2 α.nWork) :
    seqEα M₁ M₂ α β t ≠ seqEβ M₁ M₂ α β (RTape.wk i) := by
  cases t with
  | src j =>
      fin_cases j
      · intro h; cases h
      · change seqE₁ M₁ M₂ α β M₁.outT ≠ seqEβ M₁ M₂ α β (RTape.wk i)
        simp [seqE₁, seqEβ, hio₁.symm]
  | tgt => intro h; cases h
  | wk j => intro h; cases h

private lemma filter_eq_self_of_forall {α : Type*} (p : α → Bool) (l : List α)
    (h : ∀ a ∈ l, p a = true) : l.filter p = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [List.filter_cons, h a (List.mem_cons_self ..), ↓reduceIte]
      exact congrArg (a :: ·) (ih fun b hb => h b (List.mem_cons_of_mem a hb))

private lemma filter_eq_nil_of_forall {α : Type*} (p : α → Bool) (l : List α)
    (h : ∀ a ∈ l, p a = false) : l.filter p = [] := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [List.filter_cons, h a (List.mem_cons_self ..), Bool.false_eq_true, ↓reduceIte]
      exact ih fun b hb => h b (List.mem_cons_of_mem a hb)

private lemma combineSeq_exists (G : GlueRoutines) (hG : G.Admissible)
    {M₁ M₂ : Machine} (h₁ : RunSafe M₁) (h₂ : RunSafe M₂) (g : Glue)
    (x : List Bool) {t₁ t₂ : ℝ} (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂)
    {u : List Bool} (hu : u ∈ stringsUpTo ⌊t₁⌋₊)
    {ρ₁ : List M₁.Record} (hρ₁_mem : ρ₁ ∈ M₁.recSeqs x ⌊t₁⌋₊)
    (hρ₁_ne : M₁.branch x ρ₁ ≠ 0)
    (hρ₁_fin : ∀ C₁ ∈ (M₁.branch x ρ₁).support, M₁.isFinal C₁.state = true ∧ C₁.output = u)
    {v : List Bool} (hv : v ∈ stringsUpTo ⌊t₂⌋₊)
    {ρ₂ : List M₂.Record} (hρ₂_mem : ρ₂ ∈ M₂.recSeqs (g.alpha x u) ⌊t₂⌋₊)
    (hρ₂_ne : M₂.branch (g.alpha x u) ρ₂ ≠ 0)
    (hρ₂_fin : ∀ C₂ ∈ (M₂.branch (g.alpha x u) ρ₂).support, M₂.isFinal C₂.state = true ∧ C₂.output = v) :
    let α := G.α g
    let β := G.β g
    let S := seqMachine M₁ M₂ α β
    let sT := ⌊t₁ + t₂ + 4 * (G.c0 : ℝ) * (x.length + t₁ + t₂ + 1)⌋₊
    ∃ ρ_S : List S.Record,
      ρ_S ∈ S.recSeqs x sT ∧
      S.branch x ρ_S ≠ 0 ∧
      (∀ C ∈ (S.branch x ρ_S).support, S.isFinal C.state = true ∧ C.output = g.beta x u v) ∧
      S.sqNorm (S.branch x ρ_S) = M₁.sqNorm (M₁.branch x ρ₁) * M₂.sqNorm (M₂.branch (g.alpha x u) ρ₂) ∧
      ρ_S.filter isPhase1Rec = (trimHalting M₁ x ρ₁).map (liftRec₁ M₁ M₂ α β) ∧
      ρ_S.filter isPhase3Rec = (trimHalting M₂ (g.alpha x u) ρ₂).map (liftRec₂ M₁ M₂ α β) := by
  set α := G.α g
  set β := G.β g
  set S := seqMachine M₁ M₂ α β
  set s₁ := ⌊t₁⌋₊
  set s₂ := ⌊t₂⌋₊
  set T : ℝ := t₁ + t₂ + 4 * (G.c0 : ℝ) * (x.length + t₁ + t₂ + 1)
  set sT := ⌊T⌋₊
  set y := g.alpha x u
  have hS_gs : GateSafe S := seqMachine_gateSafe h₁ h₂
  have hρ₁_len : ρ₁.length = s₁ := recSeqs_length hρ₁_mem
  have hρ₂_len : ρ₂.length = s₂ := recSeqs_length hρ₂_mem
  have hu_len : u.length ≤ s₁ := mem_stringsUpTo_iff.mp hu
  have hv_len : v.length ≤ s₂ := mem_stringsUpTo_iff.mp hv
  -- Phase 1: trim ρ₁ and lift
  set ρ₁₀ := trimHalting M₁ x ρ₁
  obtain ⟨hρ₁₀_le, hρ₁₀_br, hρ₁₀_fin, hρ₁₀_pref, _⟩ :=
    trimHalting_props h₁.toGateSafe x ρ₁ hρ₁_ne (fun C hC => (hρ₁_fin C hC).1)
  have hρ₁₀_ne : M₁.branch x ρ₁₀ ≠ 0 := by rw [hρ₁₀_br]; exact hρ₁_ne
  have hphase1 : S.branch x (ρ₁₀.map (liftRec₁ M₁ M₂ α β)) = (M₁.branch x ρ₁₀).mapDomain (lift₁ M₁ M₂ α β) :=
    seq_branch_phase1 h₁ x ρ₁₀ hρ₁₀_ne hρ₁₀_pref
  set v₁ := S.branch x (ρ₁₀.map (liftRec₁ M₁ M₂ α β))
  have hv₁_norm : S.sqNorm v₁ = M₁.sqNorm (M₁.branch x ρ₁) := by
    rw [show v₁ = (M₁.branch x ρ₁₀).mapDomain (lift₁ M₁ M₂ α β) from hphase1,
        seq_sqNorm_mapDomain_lift₁ h₁ x ρ₁₀, hρ₁₀_br]
  have hv₁_ne : v₁ ≠ 0 := by
    intro h0; rw [← sqNorm_eq_zero_iff, hv₁_norm, sqNorm_eq_zero_iff] at h0; exact hρ₁_ne h0
  obtain ⟨C₁₀, hC₁₀⟩ := Finsupp.support_nonempty_iff.mpr hρ₁₀_ne
  have hC₁₀_reach := h₁.reach_ok x ρ₁₀ C₁₀ hC₁₀
  have hC₁₀_out_eq : C₁₀.output = u := (hρ₁_fin C₁₀ (hρ₁₀_br ▸ hC₁₀)).2
  have hC₁₀_out_shaped : OutputShaped u (C₁₀.cont M₁.outT) :=
    hC₁₀_out_eq ▸ (outTapeOK_output_props C₁₀ hC₁₀_reach.2.2.2.1).2
  -- Phase 2 setup: routine α
  let csα : Fin 2 → ℤ → Sym := ![stringTape x, C₁₀.cont M₁.outT]
  let hsα : Fin 2 → ℤ := ![C₁₀.head M₁.inT, C₁₀.head M₁.outT]
  let c₀α : RTape 2 α.nWork → ℤ → Sym := fun t =>
    match t with
    | .src i => csα i
    | _ => fun j => if j = 0 then Sym.mark else Sym.blank
  let h₀α : RTape 2 α.nWork → ℤ := fun t =>
    match t with
    | .src i => hsα i
    | _ => 0
  have hv₁_match : ∀ C ∈ v₁.support, C.state = Sum.inr (Sum.inl α.start) ∧
      ∀ t : RTape 2 α.nWork, C.cont (seqEα M₁ M₂ α β t) = c₀α t ∧ C.head (seqEα M₁ M₂ α β t) = h₀α t := by
    intro C hC
    rw [show v₁ = (M₁.branch x ρ₁₀).mapDomain (lift₁ M₁ M₂ α β) from hphase1] at hC
    rcases Finset.mem_image.mp (Finsupp.mapDomain_support hC) with ⟨C₁, hC₁, rfl⟩
    have hfin1 : M₁.isFinal C₁.state = true := hρ₁₀_fin C₁ hC₁
    have hagree1 := branch_classicalAgree h₁.toGateSafe x ρ₁₀ C₁ hC₁ C₁₀ hC₁₀
    have hC₁_reach := h₁.reach_ok x ρ₁₀ C₁ hC₁
    refine ⟨by change seqν₁ M₁ M₂ α β C₁.state = _; exact dif_neg (by simp [hfin1]), fun t => ?_⟩
    cases t with
    | src i =>
        fin_cases i
        · dsimp only [seqEα, c₀α, h₀α, csα, hsα]
          change (lift₁ M₁ M₂ α β C₁).cont SeqT.inp = stringTape x ∧
                 (lift₁ M₁ M₂ α β C₁).head SeqT.inp = C₁₀.head M₁.inT
          have h_inT : seqE₁ M₁ M₂ α β M₁.inT = SeqT.inp := dif_pos rfl
          rw [← h_inT, lift₁_cont_seqE₁, lift₁_head_seqE₁]
          exact ⟨hC₁_reach.1, congr_fun hagree1.2.1 M₁.inT⟩
        · dsimp only [seqEα, c₀α, h₀α, csα, hsα]
          change (lift₁ M₁ M₂ α β C₁).cont (seqE₁ M₁ M₂ α β M₁.outT) = C₁₀.cont M₁.outT ∧
                 (lift₁ M₁ M₂ α β C₁).head (seqE₁ M₁ M₂ α β M₁.outT) = C₁₀.head M₁.outT
          rw [lift₁_cont_seqE₁, lift₁_head_seqE₁]
          exact ⟨hagree1.2.2 M₁.outT h₁.out_kind, congr_fun hagree1.2.1 M₁.outT⟩
    | tgt =>
        have hp : seqP₁ M₁ M₂ α β (seqEα M₁ M₂ α β RTape.tgt) = none := rfl
        have hbl : S.blankOf (seqEα M₁ M₂ α β RTape.tgt) = Sym.blank := by
          unfold Machine.blankOf
          change (if seqKind M₁ M₂ α β (seqE₂ M₁ M₂ α β M₂.inT) = TapeKind.qubit then Sym.b0 else Sym.blank) = Sym.blank
          rw [seqKind_seqE₂, h₂.in_kind]; simp
        simp [lift₁, hp, hbl, c₀α, h₀α]
    | wk i =>
        have hp : seqP₁ M₁ M₂ α β (seqEα M₁ M₂ α β (RTape.wk i)) = none := rfl
        have hbl : S.blankOf (seqEα M₁ M₂ α β (RTape.wk i)) = Sym.blank := rfl
        simp [lift₁, hp, hbl, c₀α, h₀α]
  have hα_corr := (hG.2 g).2.2.1 x u s₁ csα rfl
    (fun i hi => by fin_cases i; exact absurd rfl hi; exact hC₁₀_out_shaped)
    hsα (fun i => by
      fin_cases i
      · exact ⟨hC₁₀_reach.2.1, le_trans hC₁₀_reach.2.2.1 (Int.ofNat_le.mpr (le_trans hρ₁₀_le hρ₁_len.le))⟩
      · exact ⟨hC₁₀_reach.2.2.2.2.1, le_trans hC₁₀_reach.2.2.2.2.2 (Int.ofNat_le.mpr (le_trans hρ₁₀_le hρ₁_len.le))⟩)
  set N_α := G.c0 * ((∑ i : Fin 2, (![x, u] i).length) + s₁ + 1)
  have hα_c1 : (α.rstep^[N_α] (some α.start, c₀α, h₀α)).1 = none := by
    convert hα_corr.1
    · cases ‹RTape 2 α.nWork› <;> simp [c₀α]
    · cases ‹RTape 2 α.nWork› <;> simp [h₀α]
  have hα_c2 : (α.rstep^[N_α] (some α.start, c₀α, h₀α)).2.1 RTape.tgt = stringTape y := by
    convert hα_corr.2.1
    · cases ‹RTape 2 α.nWork› <;> simp [c₀α]
    · cases ‹RTape 2 α.nWork› <;> simp [h₀α]
  have hα_c3 : ∀ t, (α.rstep^[N_α] (some α.start, c₀α, h₀α)).2.2 t = 0 := by
    intro t; convert hα_corr.2.2.1 t
    · cases ‹RTape 2 α.nWork› <;> simp [c₀α]
    · cases ‹RTape 2 α.nWork› <;> simp [h₀α]
  have hα_c4 : ∀ i, (α.rstep^[N_α] (some α.start, c₀α, h₀α)).2.1 (RTape.src i) = csα i := by
    intro i; convert hα_corr.2.2.2 i
    · cases ‹RTape 2 α.nWork› <;> simp [c₀α]
    · cases ‹RTape 2 α.nWork› <;> simp [h₀α]
  have hex_α : ∃ k, (α.rstep^[k] (some α.start, c₀α, h₀α)).1 = none := ⟨N_α, hα_c1⟩
  set k_α := Nat.find hex_α
  have hk_α_spec : (α.rstep^[k_α] (some α.start, c₀α, h₀α)).1 = none := Nat.find_spec hex_α
  have hk_α_le : k_α ≤ N_α := Nat.find_min' hex_α hα_c1
  have hα_fin_eq : α.rstep^[k_α] (some α.start, c₀α, h₀α) = α.rstep^[N_α] (some α.start, c₀α, h₀α) :=
    (rstep_eq_of_none α _ hk_α_spec hk_α_le).symm
  obtain ⟨ρ_α, hρ_α_len, hρ_α_recs, hv₂_norm, hv₂_agree, hv₂_supp⟩ :=
    routine_exec_iterate hS_gs α (seqEα M₁ M₂ α β) (seqEα_inj h₁.io_ne)
      (fun r' => Sum.inr (Sum.inl r')) (seqν₂ M₁ M₂ α β M₂.init)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
      (seqKind_seqEα h₁ h₂) hv₁_ne (branch_classicalAgree hS_gs x _) c₀α h₀α hv₁_match
      k_α (fun j hj => Nat.find_min hex_α hj)
  set v₂ := ρ_α.foldl (fun w rec => S.step (S.proj rec w)) v₁
  have hv₂_init : ∀ C ∈ v₂.support, C.state = seqν₂ M₁ M₂ α β M₂.init ∧
      ∀ s : M₂.T, C.cont (seqE₂ M₁ M₂ α β s) = (M₂.initConfig y).cont s ∧
        C.head (seqE₂ M₁ M₂ α β s) = 0 := by
    intro C hC
    rcases hv₂_supp C hC with ⟨hCs, hCt, hCu⟩
    rw [hk_α_spec] at hCs
    refine ⟨hCs, fun s => ?_⟩
    by_cases hs : s = M₂.inT
    · subst hs
      rcases hCt RTape.tgt with ⟨hc, hh⟩
      rw [hα_fin_eq] at hc hh
      refine ⟨?_, hh.trans (hα_c3 RTape.tgt)⟩
      change C.cont (seqEα M₁ M₂ α β RTape.tgt) = _
      rw [hc, hα_c2]
      funext z; simp only [stringTape, Machine.initConfig, Machine.blankOf, h₂.in_kind, true_and,
        reduceCtorEq, ↓reduceIte]
    · obtain ⟨C₀, hC₀, hCuc, hCucl, hCuq⟩ := hCu (seqE₂ M₁ M₂ α β s) (seqEα_ne_seqE₂_of_ne hs)
      have hC₀_lift : ∃ C₁ ∈ (M₁.branch x ρ₁₀).support, lift₁ M₁ M₂ α β C₁ = C₀ := by
        rw [show v₁ = (M₁.branch x ρ₁₀).mapDomain (lift₁ M₁ M₂ α β) from hphase1] at hC₀
        exact Finset.mem_image.mp (Finsupp.mapDomain_support hC₀)
      rcases hC₀_lift with ⟨C₁, _, rfl⟩
      have hC₀_head0 : (lift₁ M₁ M₂ α β C₁).head (seqE₂ M₁ M₂ α β s) = 0 := by
        simp [lift₁, seqP₁_seqE₂]
      refine ⟨?_, ?_⟩
      · rw [hCuc]; funext z
        simp only [lift₁, seqP₁_seqE₂, Machine.initConfig, hs, false_and, ↓reduceIte]
        have hbl : S.blankOf (seqE₂ M₁ M₂ α β s) = M₂.blankOf s := by
          unfold Machine.blankOf; change (if seqKind M₁ M₂ α β (seqE₂ M₁ M₂ α β s) = TapeKind.qubit then _ else _) = _
          rw [seqKind_seqE₂]
        rw [hbl]
      · cases hk : M₂.kind s with
        | classical =>
            have hsk : S.kind (seqE₂ M₁ M₂ α β s) = TapeKind.classical := by
              change seqKind M₁ M₂ α β (seqE₂ M₁ M₂ α β s) = _; rw [seqKind_seqE₂, hk]
            rw [hCucl hsk, hC₀_head0]
        | qubit =>
            have hsk : S.kind (seqE₂ M₁ M₂ α β s) = TapeKind.qubit := by
              change seqKind M₁ M₂ α β (seqE₂ M₁ M₂ α β s) = _; rw [seqKind_seqE₂, hk]
            by_cases hcmp : M₂.companion s = M₂.inT
            · have hcomp_eq : seqEα M₁ M₂ α β RTape.tgt = S.companion (seqE₂ M₁ M₂ α β s) := by
                change seqE₂ M₁ M₂ α β M₂.inT = seqE₂ M₁ M₂ α β (M₂.companion s); rw [hcmp]
              have hdiff := (hCuq hsk).1 RTape.tgt hcomp_eq
              have hC_tgt : C.head (seqEα M₁ M₂ α β RTape.tgt) = 0 := by
                rw [(hCt RTape.tgt).2, hα_fin_eq]; exact hα_c3 RTape.tgt
              have hC₀_tgt : (lift₁ M₁ M₂ α β C₁).head (seqEα M₁ M₂ α β RTape.tgt) = 0 :=
                (hv₁_match _ hC₀).2 RTape.tgt |>.2
              linarith
            · have hnotc : ∀ t : RTape 2 α.nWork, seqEα M₁ M₂ α β t ≠ S.companion (seqE₂ M₁ M₂ α β s) :=
                seqEα_ne_seqE₂_of_ne hcmp
              rw [(hCuq hsk).2 hnotc, hC₀_head0]
  -- Phase 3: trim ρ₂ and lift via tensor₂
  set ρ₂₀ := trimHalting M₂ y ρ₂
  obtain ⟨hρ₂₀_le, hρ₂₀_br, hρ₂₀_fin, hρ₂₀_pref, _⟩ :=
    trimHalting_props h₂.toGateSafe y ρ₂ hρ₂_ne (fun C hC => (hρ₂_fin C hC).1)
  have hρ₂₀_ne : M₂.branch y ρ₂₀ ≠ 0 := by rw [hρ₂₀_br]; exact hρ₂_ne
  have hphase3 : (ρ₂₀.map (liftRec₂ M₁ M₂ α β)).foldl (fun w rec => S.step (S.proj rec w)) v₂ =
      tensor₂ M₁ M₂ α β v₂ (M₂.branch y ρ₂₀) :=
    seq_branch_phase3 h₂ y hv₂_init ρ₂₀ hρ₂₀_ne hρ₂₀_pref
  set v₃ := (ρ₂₀.map (liftRec₂ M₁ M₂ α β)).foldl (fun w rec => S.step (S.proj rec w)) v₂
  have hv₂_bg_agree : ∀ C ∈ v₂.support, ∀ C' ∈ v₂.support,
      C.state = C'.state ∧
      ∀ s, C.cont (seqE₂ M₁ M₂ α β s) = C'.cont (seqE₂ M₁ M₂ α β s) ∧
        C.head (seqE₂ M₁ M₂ α β s) = C'.head (seqE₂ M₁ M₂ α β s) := by
    intro C hC C' hC'
    rcases hv₂_init C hC with ⟨hs, ht⟩; rcases hv₂_init C' hC' with ⟨hs', ht'⟩
    exact ⟨hs.trans hs'.symm, fun s => ⟨(ht s).1.trans (ht' s).1.symm, (ht s).2.trans (ht' s).2.symm⟩⟩
  have hv₃_norm : S.sqNorm v₃ = M₁.sqNorm (M₁.branch x ρ₁) * M₂.sqNorm (M₂.branch y ρ₂) := by
    rw [show v₃ = tensor₂ M₁ M₂ α β v₂ (M₂.branch y ρ₂₀) from hphase3,
        sqNorm_tensor₂ hv₂_bg_agree (fun C₂ hC₂ C₂' hC₂' => (branch_classicalAgree h₂.toGateSafe y ρ₂₀ C₂ hC₂ C₂' hC₂').1),
        hv₂_norm, hv₁_norm, hρ₂₀_br]
  have hv₃_ne : v₃ ≠ 0 := by
    intro h0; rw [← sqNorm_eq_zero_iff, hv₃_norm] at h0
    rcases mul_eq_zero.mp h0 with h1 | h2
    · exact hρ₁_ne ((sqNorm_eq_zero_iff _).mp h1)
    · exact hρ₂_ne ((sqNorm_eq_zero_iff _).mp h2)
  obtain ⟨C₂₀, hC₂₀⟩ := Finsupp.support_nonempty_iff.mpr hρ₂₀_ne
  have hC₂₀_reach := h₂.reach_ok y ρ₂₀ C₂₀ hC₂₀
  have hC₂₀_out_eq : C₂₀.output = v := (hρ₂_fin C₂₀ (hρ₂₀_br ▸ hC₂₀)).2
  have hC₂₀_out_shaped : OutputShaped v (C₂₀.cont M₂.outT) :=
    hC₂₀_out_eq ▸ (outTapeOK_output_props C₂₀ hC₂₀_reach.2.2.2.1).2
  -- Phase 4 setup: routine β
  let csβ : Fin 3 → ℤ → Sym := ![stringTape x, C₁₀.cont M₁.outT, C₂₀.cont M₂.outT]
  let hsβ : Fin 3 → ℤ := ![0, 0, C₂₀.head M₂.outT]
  let c₀β : RTape 3 β.nWork → ℤ → Sym := fun t =>
    match t with
    | .src i => csβ i
    | _ => fun j => if j = 0 then Sym.mark else Sym.blank
  let h₀β : RTape 3 β.nWork → ℤ := fun t =>
    match t with
    | .src i => hsβ i
    | _ => 0
  have hv₃_match : ∀ C ∈ v₃.support, C.state = Sum.inr (Sum.inr (Sum.inr (Sum.inl β.start))) ∧
      ∀ t : RTape 3 β.nWork, C.cont (seqEβ M₁ M₂ α β t) = c₀β t ∧ C.head (seqEβ M₁ M₂ α β t) = h₀β t := by
    intro C hC
    rw [show v₃ = tensor₂ M₁ M₂ α β v₂ (M₂.branch y ρ₂₀) from hphase3] at hC
    obtain ⟨C_bg, hbg, C₂, hC₂, rfl⟩ := mem_support_tensor₂_exists hC
    have hfin2 : M₂.isFinal C₂.state = true := hρ₂₀_fin C₂ hC₂
    have hagree2 := branch_classicalAgree h₂.toGateSafe y ρ₂₀ C₂ hC₂ C₂₀ hC₂₀
    rcases hv₂_supp C_bg hbg with ⟨_, hbg_t, hbg_u⟩
    refine ⟨by change seqν₂ M₁ M₂ α β C₂.state = _; exact dif_neg (by simp [hfin2]), fun t => ?_⟩
    cases t with
    | src i =>
        fin_cases i
        · have hp : seqP₂ M₁ M₂ α β (seqEβ M₁ M₂ α β (RTape.src 0)) = none := rfl
          change (splice₂ M₁ M₂ α β C_bg C₂).cont (seqEβ M₁ M₂ α β (RTape.src 0)) = csβ 0 ∧
                 (splice₂ M₁ M₂ α β C_bg C₂).head (seqEβ M₁ M₂ α β (RTape.src 0)) = hsβ 0
          rw [splice₂_cont_of_none _ _ hp, splice₂_head_of_none _ _ hp]
          change C_bg.cont (seqEα M₁ M₂ α β (RTape.src 0)) = csβ 0 ∧
                 C_bg.head (seqEα M₁ M₂ α β (RTape.src 0)) = hsβ 0
          rw [(hbg_t (RTape.src 0)).1, (hbg_t (RTape.src 0)).2, hα_fin_eq, hα_c4 0, hα_c3]
          exact ⟨rfl, rfl⟩
        · have hp : seqP₂ M₁ M₂ α β (seqEβ M₁ M₂ α β (RTape.src 1)) = none := seqP₂_seqE₁ M₁.outT
          change (splice₂ M₁ M₂ α β C_bg C₂).cont (seqEβ M₁ M₂ α β (RTape.src 1)) = csβ 1 ∧
                 (splice₂ M₁ M₂ α β C_bg C₂).head (seqEβ M₁ M₂ α β (RTape.src 1)) = hsβ 1
          rw [splice₂_cont_of_none _ _ hp, splice₂_head_of_none _ _ hp]
          change C_bg.cont (seqEα M₁ M₂ α β (RTape.src 1)) = csβ 1 ∧
                 C_bg.head (seqEα M₁ M₂ α β (RTape.src 1)) = hsβ 1
          rw [(hbg_t (RTape.src 1)).1, (hbg_t (RTape.src 1)).2, hα_fin_eq, hα_c4 1, hα_c3]
          exact ⟨rfl, rfl⟩
        · change (splice₂ M₁ M₂ α β C_bg C₂).cont (seqE₂ M₁ M₂ α β M₂.outT) = _ ∧
                 (splice₂ M₁ M₂ α β C_bg C₂).head (seqE₂ M₁ M₂ α β M₂.outT) = _
          rw [splice₂_cont_seqE₂, splice₂_head_seqE₂]
          exact ⟨hagree2.2.2 M₂.outT h₂.out_kind, congr_fun hagree2.2.1 M₂.outT⟩
    | tgt =>
        have hp : seqP₂ M₁ M₂ α β (seqEβ M₁ M₂ α β RTape.tgt) = none := rfl
        rw [splice₂_cont_of_none _ _ hp, splice₂_head_of_none _ _ hp]
        obtain ⟨C₀, hC₀, hCuc, hCucl, _⟩ := hbg_u SeqT.out (seqEα_ne_out h₁.io_ne)
        have hC₀_lift : ∃ C₁ ∈ (M₁.branch x ρ₁₀).support, lift₁ M₁ M₂ α β C₁ = C₀ := by
          rw [show v₁ = (M₁.branch x ρ₁₀).mapDomain (lift₁ M₁ M₂ α β) from hphase1] at hC₀
          exact Finset.mem_image.mp (Finsupp.mapDomain_support hC₀)
        rcases hC₀_lift with ⟨C₁, _, rfl⟩
        have hsk : S.kind SeqT.out = TapeKind.classical := rfl
        have hp1 : seqP₁ M₁ M₂ α β SeqT.out = none := rfl
        have hbl : S.blankOf SeqT.out = Sym.blank := rfl
        change C_bg.cont SeqT.out = _ ∧ C_bg.head SeqT.out = _
        rw [hCuc, hCucl hsk]; simp [lift₁, hp1, hbl, c₀β, h₀β]
    | wk i =>
        have hp : seqP₂ M₁ M₂ α β (seqEβ M₁ M₂ α β (RTape.wk i)) = none := rfl
        rw [splice₂_cont_of_none _ _ hp, splice₂_head_of_none _ _ hp]
        obtain ⟨C₀, hC₀, hCuc, hCucl, _⟩ := hbg_u (seqEβ M₁ M₂ α β (RTape.wk i)) (seqEα_ne_seqEβ_wk h₁.io_ne i)
        have hC₀_lift : ∃ C₁ ∈ (M₁.branch x ρ₁₀).support, lift₁ M₁ M₂ α β C₁ = C₀ := by
          rw [show v₁ = (M₁.branch x ρ₁₀).mapDomain (lift₁ M₁ M₂ α β) from hphase1] at hC₀
          exact Finset.mem_image.mp (Finsupp.mapDomain_support hC₀)
        rcases hC₀_lift with ⟨C₁, _, rfl⟩
        have hsk : S.kind (seqEβ M₁ M₂ α β (RTape.wk i)) = TapeKind.classical := rfl
        have hp1 : seqP₁ M₁ M₂ α β (seqEβ M₁ M₂ α β (RTape.wk i)) = none := rfl
        have hbl : S.blankOf (seqEβ M₁ M₂ α β (RTape.wk i)) = Sym.blank := rfl
        rw [hCuc, hCucl hsk]; simp [lift₁, hp1, hbl, c₀β, h₀β]
  have hβ_corr := (hG.2 g).2.2.2 x u v s₂ csβ rfl
    (fun i hi => by
      fin_cases i
      · exact absurd rfl hi
      · exact hC₁₀_out_shaped
      · exact hC₂₀_out_shaped)
    hsβ (fun i => by
      fin_cases i
      · exact ⟨le_rfl, Int.natCast_nonneg _⟩
      · exact ⟨le_rfl, Int.natCast_nonneg _⟩
      · exact ⟨hC₂₀_reach.2.2.2.2.1, le_trans hC₂₀_reach.2.2.2.2.2 (Int.ofNat_le.mpr (le_trans hρ₂₀_le hρ₂_len.le))⟩)
  set N_β := G.c0 * ((∑ i : Fin 3, (![x, u, v] i).length) + s₂ + 1)
  have hβ_c1 : (β.rstep^[N_β] (some β.start, c₀β, h₀β)).1 = none := by
    convert hβ_corr.1
    · cases ‹RTape 3 β.nWork› <;> simp [c₀β]
    · cases ‹RTape 3 β.nWork› <;> simp [h₀β]
  have hβ_c2 : (β.rstep^[N_β] (some β.start, c₀β, h₀β)).2.1 RTape.tgt = stringTape (g.beta x u v) := by
    convert hβ_corr.2.1
    · cases ‹RTape 3 β.nWork› <;> simp [c₀β]
    · cases ‹RTape 3 β.nWork› <;> simp [h₀β]
  have hex_β : ∃ k, (β.rstep^[k] (some β.start, c₀β, h₀β)).1 = none := ⟨N_β, hβ_c1⟩
  set k_β := Nat.find hex_β
  have hk_β_spec : (β.rstep^[k_β] (some β.start, c₀β, h₀β)).1 = none := Nat.find_spec hex_β
  have hk_β_le : k_β ≤ N_β := Nat.find_min' hex_β hβ_c1
  have hβ_fin_eq : β.rstep^[k_β] (some β.start, c₀β, h₀β) = β.rstep^[N_β] (some β.start, c₀β, h₀β) :=
    (rstep_eq_of_none β _ hk_β_spec hk_β_le).symm
  have hv₃_eq_branch : v₃ = S.branch x (ρ₁₀.map (liftRec₁ M₁ M₂ α β) ++ ρ_α ++ ρ₂₀.map (liftRec₂ M₁ M₂ α β)) := by
    simp [v₃, v₂, v₁, branch_append]
  have hv₃_agree : ClassicalAgree v₃ := hv₃_eq_branch ▸ branch_classicalAgree hS_gs x _
  set finQ : S.Q := Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))
  obtain ⟨ρ_β, hρ_β_len, hρ_β_recs, hv₄_norm, _, hv₄_supp⟩ :=
    routine_exec_iterate hS_gs β (seqEβ M₁ M₂ α β) (seqEβ_inj h₁.io_ne)
      (fun r' => Sum.inr (Sum.inr (Sum.inr (Sum.inl r')))) finQ
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
      (seqKind_seqEβ h₁ h₂) hv₃_ne hv₃_agree c₀β h₀β hv₃_match
      k_β (fun j hj => Nat.find_min hex_β hj)
  set v₄ := ρ_β.foldl (fun w rec => S.step (S.proj rec w)) v₃
  set ρ_core := ρ₁₀.map (liftRec₁ M₁ M₂ α β) ++ ρ_α ++ ρ₂₀.map (liftRec₂ M₁ M₂ α β) ++ ρ_β
  have hv₄_branch : S.branch x ρ_core = v₄ := by
    simp [ρ_core, v₄, v₃, v₂, v₁, branch_append]
  have hv₄_fin_out : ∀ C ∈ v₄.support, C.state = finQ ∧ C.output = g.beta x u v := by
    intro C hC
    rcases hv₄_supp C hC with ⟨hCs, hCt, _⟩
    rw [hk_β_spec] at hCs
    refine ⟨hCs, config_output_of_stringTape C (g.beta x u v) ?_⟩
    have hc := (hCt RTape.tgt).1
    rw [hβ_fin_eq, hβ_c2] at hc
    exact hc
  -- Time bound: ρ_core.length ≤ sT
  have hsum2 : (∑ i : Fin 2, (![x, u] i).length) = x.length + u.length := by
    simp [Fin.sum_univ_two]
  have hsum3 : (∑ i : Fin 3, (![x, u, v] i).length) = x.length + u.length + v.length := by
    simp [Fin.sum_univ_three, add_assoc]
  have hcore_le_nat : ρ_core.length ≤ s₁ + s₂ + 4 * G.c0 * (x.length + s₁ + s₂ + 1) := by
    have hlen_c : ρ_core.length = ρ₁₀.length + k_α + ρ₂₀.length + k_β := by
      simp [ρ_core, hρ_α_len, hρ_β_len, add_assoc]
    have h1 : ρ₁₀.length ≤ s₁ := le_trans hρ₁₀_le hρ₁_len.le
    have h2 : ρ₂₀.length ≤ s₂ := le_trans hρ₂₀_le hρ₂_len.le
    have hNα : N_α ≤ G.c0 * (x.length + 2 * s₁ + 1) := by
      simp only [N_α, hsum2]; exact Nat.mul_le_mul_left G.c0 (by omega)
    have hNβ : N_β ≤ G.c0 * (x.length + s₁ + 2 * s₂ + 1) := by
      simp only [N_β, hsum3]; exact Nat.mul_le_mul_left G.c0 (by omega)
    have hNsum : N_α + N_β ≤ 4 * G.c0 * (x.length + s₁ + s₂ + 1) := by
      have hsub : (x.length + 2 * s₁ + 1) + (x.length + s₁ + 2 * s₂ + 1) ≤ 4 * (x.length + s₁ + s₂ + 1) := by omega
      calc N_α + N_β ≤ G.c0 * (x.length + 2 * s₁ + 1) + G.c0 * (x.length + s₁ + 2 * s₂ + 1) := Nat.add_le_add hNα hNβ
        _ = G.c0 * ((x.length + 2 * s₁ + 1) + (x.length + s₁ + 2 * s₂ + 1)) := (Nat.mul_add ..).symm
        _ ≤ G.c0 * (4 * (x.length + s₁ + s₂ + 1)) := Nat.mul_le_mul_left G.c0 hsub
        _ = 4 * G.c0 * (x.length + s₁ + s₂ + 1) := by ring
    omega
  have hcore_le : ρ_core.length ≤ sT := by
    apply Nat.le_floor
    have hs₁_le : (s₁ : ℝ) ≤ t₁ := Nat.floor_le (by linarith)
    have hs₂_le : (s₂ : ℝ) ≤ t₂ := Nat.floor_le (by linarith)
    have hcast : (ρ_core.length : ℝ) ≤ (s₁ : ℝ) + (s₂ : ℝ) + 4 * (G.c0 : ℝ) * (x.length + (s₁ : ℝ) + (s₂ : ℝ) + 1) := by
      exact_mod_cast hcore_le_nat
    have hc0_nn : (0 : ℝ) ≤ 4 * (G.c0 : ℝ) := by positivity
    nlinarith
  -- Pad to length sT with Record.fn finQ
  set ρ_S := ρ_core ++ List.replicate (sT - ρ_core.length) (Machine.Record.fn finQ)
  have hpad_step : ∀ m : ℕ,
      (List.replicate m (Machine.Record.fn finQ)).foldl (fun w rec => S.step (S.proj rec w)) v₄ = v₄ := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
        simp only [List.replicate_succ, List.foldl_cons]
        rw [step_proj_fn_of_final (q := finQ) rfl (fun C hC => (hv₄_fin_out C hC).1)]
        exact ih
  have hS_br : S.branch x ρ_S = v₄ := by
    rw [show ρ_S = ρ_core ++ List.replicate (sT - ρ_core.length) (Machine.Record.fn finQ) from rfl,
        branch_append, hv₄_branch, hpad_step]
  have hS_norm : S.sqNorm (S.branch x ρ_S) = M₁.sqNorm (M₁.branch x ρ₁) * M₂.sqNorm (M₂.branch y ρ₂) := by
    rw [hS_br, hv₄_norm, hv₃_norm]
  have hS_ne : S.branch x ρ_S ≠ 0 := by rw [hS_br]; intro h0; rw [← sqNorm_eq_zero_iff, hv₄_norm, sqNorm_eq_zero_iff] at h0; exact hv₃_ne h0
  have hS_len : ρ_S.length = sT := by simp [ρ_S]; omega
  -- Phase-1 & Phase-3 filter identities
  have hρ₁₀_recs : ∀ r ∈ ρ₁₀, ∃ C₁ : M₁.Config, M₁.isFinal C₁.state = false ∧ C₁.record = r := by
    intro r hr
    rcases List.mem_iff_getElem.mp hr with ⟨j, hj, rfl⟩
    have hne_j : M₁.branch x (ρ₁₀.take (j + 1)) ≠ 0 := by
      intro h0
      have : M₁.branch x ρ₁₀ = 0 := by
        rw [← List.take_append_drop (j + 1) ρ₁₀, branch_append, h0]; exact foldl_step_proj_zero _
      exact hρ₁₀_ne this
    have htake : ρ₁₀.take (j + 1) = ρ₁₀.take j ++ [ρ₁₀[j]] := List.take_succ_eq_append_getElem hj
    rw [htake, branch_append_singleton] at hne_j
    have hproj_ne : M₁.proj ρ₁₀[j] (M₁.branch x (ρ₁₀.take j)) ≠ 0 := by
      intro h0; rw [h0, map_zero] at hne_j; exact hne_j rfl
    obtain ⟨C₁, hC₁⟩ := Finsupp.support_nonempty_iff.mpr hproj_ne
    obtain ⟨hC₁s, hC₁r⟩ := mem_support_proj hC₁
    exact ⟨C₁, hρ₁₀_pref j hj C₁ hC₁s, hC₁r⟩
  have hρ₂₀_recs : ∀ r ∈ ρ₂₀, ∃ C₂ : M₂.Config, M₂.isFinal C₂.state = false ∧ C₂.record = r := by
    intro r hr
    rcases List.mem_iff_getElem.mp hr with ⟨j, hj, rfl⟩
    have hne_j : M₂.branch y (ρ₂₀.take (j + 1)) ≠ 0 := by
      intro h0
      have : M₂.branch y ρ₂₀ = 0 := by
        rw [← List.take_append_drop (j + 1) ρ₂₀, branch_append, h0]; exact foldl_step_proj_zero _
      exact hρ₂₀_ne this
    have htake : ρ₂₀.take (j + 1) = ρ₂₀.take j ++ [ρ₂₀[j]] := List.take_succ_eq_append_getElem hj
    rw [htake, branch_append_singleton] at hne_j
    have hproj_ne : M₂.proj ρ₂₀[j] (M₂.branch y (ρ₂₀.take j)) ≠ 0 := by
      intro h0; rw [h0, map_zero] at hne_j; exact hne_j rfl
    obtain ⟨C₂, hC₂⟩ := Finsupp.support_nonempty_iff.mpr hproj_ne
    obtain ⟨hC₂s, hC₂r⟩ := mem_support_proj hC₂
    exact ⟨C₂, hρ₂₀_pref j hj C₂ hC₂s, hC₂r⟩
  have hf1_p1 : (ρ₁₀.map (liftRec₁ M₁ M₂ α β)).filter isPhase1Rec = ρ₁₀.map (liftRec₁ M₁ M₂ α β) := by
    apply filter_eq_self_of_forall; intro rec hrec
    rcases List.mem_map.mp hrec with ⟨r, hr, rfl⟩
    rcases hρ₁₀_recs r hr with ⟨C₁, hf, rfl⟩
    exact isPhase1Rec_liftRec₁ hf
  have hf3_p1 : (ρ₁₀.map (liftRec₁ M₁ M₂ α β)).filter isPhase3Rec = [] := by
    apply filter_eq_nil_of_forall; intro rec hrec
    rcases List.mem_map.mp hrec with ⟨r, hr, rfl⟩
    rcases hρ₁₀_recs r hr with ⟨C₁, hf, rfl⟩
    exact isPhase3Rec_liftRec₁ hf
  have hf1_p3 : (ρ₂₀.map (liftRec₂ M₁ M₂ α β)).filter isPhase1Rec = [] := by
    apply filter_eq_nil_of_forall; intro rec hrec
    rcases List.mem_map.mp hrec with ⟨r, hr, rfl⟩
    rcases hρ₂₀_recs r hr with ⟨C₂, hf, rfl⟩
    exact isPhase1Rec_liftRec₂ hf
  have hf3_p3 : (ρ₂₀.map (liftRec₂ M₁ M₂ α β)).filter isPhase3Rec = ρ₂₀.map (liftRec₂ M₁ M₂ α β) := by
    apply filter_eq_self_of_forall; intro rec hrec
    rcases List.mem_map.mp hrec with ⟨r, hr, rfl⟩
    rcases hρ₂₀_recs r hr with ⟨C₂, hf, rfl⟩
    exact isPhase3Rec_liftRec₂ hf
  have hf1_α : ρ_α.filter isPhase1Rec = [] := by
    apply filter_eq_nil_of_forall; intro rec hrec
    rcases hρ_α_recs rec hrec with ⟨r, σ, rfl⟩; rfl
  have hf3_α : ρ_α.filter isPhase3Rec = [] := by
    apply filter_eq_nil_of_forall; intro rec hrec
    rcases hρ_α_recs rec hrec with ⟨r, σ, rfl⟩; rfl
  have hf1_β : ρ_β.filter isPhase1Rec = [] := by
    apply filter_eq_nil_of_forall; intro rec hrec
    rcases hρ_β_recs rec hrec with ⟨r, σ, rfl⟩; rfl
  have hf3_β : ρ_β.filter isPhase3Rec = [] := by
    apply filter_eq_nil_of_forall; intro rec hrec
    rcases hρ_β_recs rec hrec with ⟨r, σ, rfl⟩; rfl
  have hf1_pad : (List.replicate (sT - ρ_core.length) (Machine.Record.fn finQ)).filter isPhase1Rec = [] := by
    apply filter_eq_nil_of_forall; intro rec hrec
    rw [List.eq_of_mem_replicate hrec]; rfl
  have hf3_pad : (List.replicate (sT - ρ_core.length) (Machine.Record.fn finQ)).filter isPhase3Rec = [] := by
    apply filter_eq_nil_of_forall; intro rec hrec
    rw [List.eq_of_mem_replicate hrec]; rfl
  refine ⟨ρ_S, hS_len ▸ mem_recSeqs_of_branch_ne_zero x ρ_S hS_ne, hS_ne, ?_, hS_norm, ?_, ?_⟩
  · intro C hC
    rw [hS_br] at hC
    rcases hv₄_fin_out C hC with ⟨hCs, hCo⟩
    exact ⟨by rw [hCs]; rfl, hCo⟩
  · simp only [ρ_S, ρ_core, List.filter_append, hf1_p1, hf1_α, hf1_p3, hf1_β, hf1_pad, List.append_nil]
  · simp only [ρ_S, ρ_core, List.filter_append, hf3_p1, hf3_α, hf3_p3, hf3_β, hf3_pad, List.nil_append, List.append_nil]

private noncomputable def goodBranches (M : Machine) (x : List Bool) (s : ℕ) (u : List Bool) :
    Finset (List M.Record) :=
  (M.recSeqs x s).filter (fun ρ => M.branch x ρ ≠ 0 ∧
    ∀ C ∈ (M.branch x ρ).support, M.isFinal C.state = true ∧ C.output = u)

private lemma seq_lower_bound (G : GlueRoutines) (hG : G.Admissible)
    {M₁ M₂ : Machine} (h₁ : RunSafe M₁) (h₂ : RunSafe M₂) (g : Glue)
    (x : List Bool) {t₁ t₂ : ℝ} (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) (w : List Bool) :
    let s₁ := ⌊t₁⌋₊
    let s₂ := ⌊t₂⌋₊
    let sT := ⌊t₁ + t₂ + 4 * (G.c0 : ℝ) * (x.length + t₁ + t₂ + 1)⌋₊
    ∑ u ∈ stringsUpTo s₁, ∑ v ∈ stringsUpTo s₂ with g.beta x u v = w,
        M₁.outputProb x s₁ u * M₂.outputProb (g.alpha x u) s₂ v ≤
      (seqMachine M₁ M₂ (G.α g) (G.β g)).outputProb x sT w := by
  set α := G.α g
  set β := G.β g
  set S := seqMachine M₁ M₂ α β
  have hS_gs : GateSafe S := seqMachine_gateSafe h₁ h₂
  have hS_out : S.kind S.outT = TapeKind.classical := rfl
  set s₁ := ⌊t₁⌋₊
  set s₂ := ⌊t₂⌋₊
  set sT := ⌊t₁ + t₂ + 4 * (G.c0 : ℝ) * (x.length + t₁ + t₂ + 1)⌋₊
  have hs₁ : 1 ≤ s₁ := Nat.le_floor (by norm_cast)
  have hs₂ : 1 ≤ s₂ := Nat.le_floor (by norm_cast)
  have hsT : 1 ≤ sT := Nat.le_floor (by
    have hnn : (0 : ℝ) ≤ 4 * (G.c0 : ℝ) * (x.length + t₁ + t₂ + 1) := by positivity
    push_cast; linarith)
  set B₁ : List Bool → Finset (List M₁.Record) := goodBranches M₁ x s₁
  set B₂ : List Bool → List Bool → Finset (List M₂.Record) := fun u => goodBranches M₂ (g.alpha x u) s₂
  set BS : Finset (List S.Record) := goodBranches S x sT w
  set I : Finset ((List Bool × List M₁.Record) × (List Bool × List M₂.Record)) :=
    (stringsUpTo s₁).biUnion fun u =>
      (B₁ u).biUnion fun ρ₁ =>
        ((stringsUpTo s₂).filter (fun v => g.beta x u v = w)).biUnion fun v =>
          (B₂ u v).image fun ρ₂ => ((u, ρ₁), (v, ρ₂))
  have hI_mem : ∀ p ∈ I,
      p.1.1 ∈ stringsUpTo s₁ ∧ p.1.2 ∈ B₁ p.1.1 ∧
      p.2.1 ∈ stringsUpTo s₂ ∧ g.beta x p.1.1 p.2.1 = w ∧ p.2.2 ∈ B₂ p.1.1 p.2.1 := by
    intro p hp
    simp only [I, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image] at hp
    rcases hp with ⟨u, hu, ρ₁, hρ₁, v, ⟨hv, hbw⟩, ρ₂, hρ₂, rfl⟩
    exact ⟨hu, hρ₁, hv, hbw, hρ₂⟩
  have hφ_exists : ∃ φ : ((List Bool × List M₁.Record) × (List Bool × List M₂.Record)) → List S.Record,
      ∀ p ∈ I,
        φ p ∈ BS ∧
        S.sqNorm (S.branch x (φ p)) =
          M₁.sqNorm (M₁.branch x p.1.2) * M₂.sqNorm (M₂.branch (g.alpha x p.1.1) p.2.2) ∧
        (φ p).filter isPhase1Rec = (trimHalting M₁ x p.1.2).map (liftRec₁ M₁ M₂ α β) ∧
        (φ p).filter isPhase3Rec = (trimHalting M₂ (g.alpha x p.1.1) p.2.2).map (liftRec₂ M₁ M₂ α β) := by
    have hpoint : ∀ p, ∃ ρ_S : List S.Record, p ∈ I →
        ρ_S ∈ BS ∧
        S.sqNorm (S.branch x ρ_S) =
          M₁.sqNorm (M₁.branch x p.1.2) * M₂.sqNorm (M₂.branch (g.alpha x p.1.1) p.2.2) ∧
        ρ_S.filter isPhase1Rec = (trimHalting M₁ x p.1.2).map (liftRec₁ M₁ M₂ α β) ∧
        ρ_S.filter isPhase3Rec = (trimHalting M₂ (g.alpha x p.1.1) p.2.2).map (liftRec₂ M₁ M₂ α β) := by
      intro p
      by_cases hp : p ∈ I
      · rcases hI_mem p hp with ⟨hu, hpB1, hv, hbw, hpB2⟩
        rcases Finset.mem_filter.mp hpB1 with ⟨hp1m, hp1ne, hp1f⟩
        rcases Finset.mem_filter.mp hpB2 with ⟨hp2m, hp2ne, hp2f⟩
        obtain ⟨ρ_S, hm, hne, hfin, hnorm, hf1, hf3⟩ :=
          combineSeq_exists G hG h₁ h₂ g x ht₁ ht₂ hu hp1m hp1ne hp1f hv hp2m hp2ne hp2f
        refine ⟨ρ_S, fun _ => ⟨Finset.mem_filter.mpr ⟨hm, hne, fun C hC => ?_⟩, hnorm, hf1, hf3⟩⟩
        exact ⟨(hfin C hC).1, (hfin C hC).2.trans hbw⟩
      · exact ⟨[], fun h => absurd h hp⟩
    choose φ hφ using hpoint
    exact ⟨φ, fun p hp => hφ p hp⟩
  rcases hφ_exists with ⟨φ, hφ_spec⟩
  have hφ_inj : Set.InjOn φ (I : Set _) := by
    intro p hp q hq heq
    rcases hI_mem p hp with ⟨_, hpB1, _, _, hpB2⟩
    rcases hI_mem q hq with ⟨_, hqB1, _, _, hqB2⟩
    rcases Finset.mem_filter.mp hpB1 with ⟨hp1m, hp1ne, hp1f⟩
    rcases Finset.mem_filter.mp hqB1 with ⟨hq1m, hq1ne, hq1f⟩
    rcases Finset.mem_filter.mp hpB2 with ⟨hp2m, hp2ne, hp2f⟩
    rcases Finset.mem_filter.mp hqB2 with ⟨hq2m, hq2ne, hq2f⟩
    have hf1 : (trimHalting M₁ x p.1.2).map (liftRec₁ M₁ M₂ α β) =
        (trimHalting M₁ x q.1.2).map (liftRec₁ M₁ M₂ α β) := by
      rw [← (hφ_spec p hp).2.2.1, ← (hφ_spec q hq).2.2.1, heq]
    obtain ⟨_, hp1_br, _, hp1_pref, _⟩ := trimHalting_props h₁.toGateSafe x p.1.2 hp1ne (fun C hC => (hp1f C hC).1)
    obtain ⟨_, hq1_br, _, hq1_pref, _⟩ := trimHalting_props h₁.toGateSafe x q.1.2 hq1ne (fun C hC => (hq1f C hC).1)
    have htrim1 : trimHalting M₁ x p.1.2 = trimHalting M₁ x q.1.2 :=
      map_liftRec_inj (liftRec₁ M₁ M₂ α β) liftRec₁_inj_on_nonfinal x (hp1_br.symm ▸ hp1ne) (hq1_br.symm ▸ hq1ne) hp1_pref hq1_pref hf1
    have hρ₁_eq : p.1.2 = q.1.2 :=
      trimHalting_inj h₁.toGateSafe x s₁ (recSeqs_length hp1m) (recSeqs_length hq1m)
        hp1ne hq1ne (fun C hC => (hp1f C hC).1) (fun C hC => (hq1f C hC).1) htrim1
    have hu_eq : p.1.1 = q.1.1 := by
      obtain ⟨C, hC⟩ := Finsupp.support_nonempty_iff.mpr hp1ne
      exact (hp1f C hC).2.symm.trans (hq1f C (hρ₁_eq ▸ hC)).2
    have hf3 : (trimHalting M₂ (g.alpha x p.1.1) p.2.2).map (liftRec₂ M₁ M₂ α β) =
        (trimHalting M₂ (g.alpha x p.1.1) q.2.2).map (liftRec₂ M₁ M₂ α β) := by
      have h := (hφ_spec p hp).2.2.2.symm.trans (congrArg (List.filter isPhase3Rec) heq) |>.trans (hφ_spec q hq).2.2.2
      simpa [hu_eq] using h
    have hq2m' : q.2.2 ∈ M₂.recSeqs (g.alpha x p.1.1) s₂ := hu_eq ▸ hq2m
    have hq2ne' : M₂.branch (g.alpha x p.1.1) q.2.2 ≠ 0 := hu_eq ▸ hq2ne
    have hq2f' : ∀ C₂ ∈ (M₂.branch (g.alpha x p.1.1) q.2.2).support,
        M₂.isFinal C₂.state = true ∧ C₂.output = q.2.1 := hu_eq ▸ hq2f
    obtain ⟨_, hp2_br, _, hp2_pref, _⟩ := trimHalting_props h₂.toGateSafe (g.alpha x p.1.1) p.2.2 hp2ne (fun C hC => (hp2f C hC).1)
    obtain ⟨_, hq2_br, _, hq2_pref, _⟩ := trimHalting_props h₂.toGateSafe (g.alpha x p.1.1) q.2.2 hq2ne' (fun C hC => (hq2f' C hC).1)
    have htrim2 : trimHalting M₂ (g.alpha x p.1.1) p.2.2 = trimHalting M₂ (g.alpha x p.1.1) q.2.2 :=
      map_liftRec_inj (liftRec₂ M₁ M₂ α β) liftRec₂_inj_on_nonfinal (g.alpha x p.1.1) (hp2_br.symm ▸ hp2ne) (hq2_br.symm ▸ hq2ne') hp2_pref hq2_pref hf3
    have hρ₂_eq : p.2.2 = q.2.2 :=
      trimHalting_inj h₂.toGateSafe (g.alpha x p.1.1) s₂ (recSeqs_length hp2m) (recSeqs_length hq2m')
        hp2ne hq2ne' (fun C hC => (hp2f C hC).1) (fun C hC => (hq2f' C hC).1) htrim2
    have hv_eq : p.2.1 = q.2.1 := by
      obtain ⟨C, hC⟩ := Finsupp.support_nonempty_iff.mpr hp2ne
      exact (hp2f C hC).2.symm.trans (hq2f' C (hρ₂_eq ▸ hC)).2
    exact Prod.ext (Prod.ext hu_eq hρ₁_eq) (Prod.ext hv_eq hρ₂_eq)
  have hsum_I : ∑ p ∈ I, M₁.sqNorm (M₁.branch x p.1.2) * M₂.sqNorm (M₂.branch (g.alpha x p.1.1) p.2.2) =
      ∑ u ∈ stringsUpTo s₁, ∑ v ∈ stringsUpTo s₂ with g.beta x u v = w,
        M₁.outputProb x s₁ u * M₂.outputProb (g.alpha x u) s₂ v := by
    simp only [I]
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_biUnion]
      · have hinner : ∀ ρ₁ ∈ B₁ u,
            (∑ p ∈ ((stringsUpTo s₂).filter (fun v => g.beta x u v = w)).biUnion (fun v => (B₂ u v).image fun ρ₂ => ((u, ρ₁), (v, ρ₂))),
              M₁.sqNorm (M₁.branch x p.1.2) * M₂.sqNorm (M₂.branch (g.alpha x p.1.1) p.2.2)) =
            M₁.sqNorm (M₁.branch x ρ₁) *
              ∑ v ∈ stringsUpTo s₂ with g.beta x u v = w, M₂.outputProb (g.alpha x u) s₂ v := by
          intro ρ₁ _
          rw [Finset.sum_biUnion]
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [Finset.sum_image (by intro a _ b _ h; exact (Prod.mk.inj (Prod.mk.inj h).2).2)]
            dsimp only
            rw [← Finset.mul_sum, outputProb_eq_sum_branches h₂.toGateSafe h₂.out_kind (g.alpha x u) hs₂ v]
            rfl
          · intro v₁ _ v₂ _ hne
            simp only [Function.onFun, Finset.disjoint_left]; intro p h1 h2
            rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
            rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
            exact hne (Prod.mk.inj (Prod.mk.inj h).2).1.symm
        rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul]
        have hB1 : ∑ i ∈ B₁ u, M₁.sqNorm (M₁.branch x i) = M₁.outputProb x s₁ u :=
          (outputProb_eq_sum_branches h₁.toGateSafe h₁.out_kind x hs₁ u).symm
        rw [hB1, Finset.mul_sum]
      · intro ρ₁ _ ρ₁' _ hne
        simp only [Function.onFun, Finset.disjoint_left]; intro p h1 h2
        simp only [Finset.mem_biUnion, Finset.mem_image] at h1 h2
        rcases h1 with ⟨_, _, _, _, rfl⟩
        rcases h2 with ⟨_, _, _, _, h⟩
        exact hne (Prod.mk.inj (Prod.mk.inj h).1).2.symm
    · intro u₁ _ u₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]; intro p h1 h2
      simp only [Finset.mem_biUnion, Finset.mem_image] at h1 h2
      rcases h1 with ⟨_, _, _, _, _, _, rfl⟩
      rcases h2 with ⟨_, _, _, _, _, _, h⟩
      exact hne (Prod.mk.inj (Prod.mk.inj h).1).1.symm
  dsimp only
  rw [outputProb_eq_sum_branches hS_gs hS_out x hsT w, ← hsum_I]
  calc
    ∑ p ∈ I, M₁.sqNorm (M₁.branch x p.1.2) * M₂.sqNorm (M₂.branch (g.alpha x p.1.1) p.2.2)
        = ∑ p ∈ I, S.sqNorm (S.branch x (φ p)) :=
          Finset.sum_congr rfl fun p hp => (hφ_spec p hp).2.1.symm
    _ = ∑ ρ_S ∈ I.image φ, S.sqNorm (S.branch x ρ_S) :=
          (Finset.sum_image (f := fun ρ_S => S.sqNorm (S.branch x ρ_S)) (fun a ha b hb h => hφ_inj ha hb h)).symm
    _ ≤ ∑ ρ_S ∈ BS, S.sqNorm (S.branch x ρ_S) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sqNorm_nonneg _)
          intro ρ_S hmem; rcases Finset.mem_image.mp hmem with ⟨p, hp, rfl⟩; exact (hφ_spec p hp).1

lemma lemma_3_9_main (G : GlueRoutines) (hG : G.Admissible) (e₁ e₂ : Desc) (g : Glue)
    (x : List Bool) (t₁ t₂ : ℝ) (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) :
    let T : ℝ := t₁ + t₂ + 4 * G.c0 * (x.length + t₁ + t₂ + 1)
    (∀ w : List Bool,
        ∑ u ∈ stringsUpTo ⌊t₁⌋₊, ∑ v ∈ stringsUpTo ⌊t₂⌋₊ with g.beta x u v = w,
            e₁.probR G x t₁ u * e₂.probR G (g.alpha x u) t₂ v ≤
          (Desc.seq g e₁ e₂).probR G x T w) ∧
      ((e₁.machine G).HaltsWithin x ⌊t₁⌋₊ →
        (∀ u, 0 < e₁.probR G x t₁ u → (e₂.machine G).HaltsWithin (g.alpha x u) ⌊t₂⌋₊) →
        ((Desc.seq g e₁ e₂).machine G).HaltsWithin x ⌊T⌋₊ ∧
          ∀ w : List Bool, (Desc.seq g e₁ e₂).probR G x T w =
            ∑ u ∈ stringsUpTo ⌊t₁⌋₊, ∑ v ∈ stringsUpTo ⌊t₂⌋₊ with g.beta x u v = w,
              e₁.probR G x t₁ u * e₂.probR G (g.alpha x u) t₂ v) := by
  set M₁ := e₁.machine G
  set M₂ := e₂.machine G
  set S := seqMachine M₁ M₂ (G.α g) (G.β g)
  have h₁ : RunSafe M₁ := desc_runSafe G hG e₁
  have h₂ : RunSafe M₂ := desc_runSafe G hG e₂
  have hS_gs : GateSafe S := seqMachine_gateSafe h₁ h₂
  have hS_out : S.kind S.outT = TapeKind.classical := rfl
  set s₁ := ⌊t₁⌋₊
  set s₂ := ⌊t₂⌋₊
  set T : ℝ := t₁ + t₂ + 4 * (G.c0 : ℝ) * (x.length + t₁ + t₂ + 1)
  set sT := ⌊T⌋₊
  have hs₁ : 1 ≤ s₁ := Nat.le_floor (by norm_cast)
  have hs₂ : 1 ≤ s₂ := Nat.le_floor (by norm_cast)
  have hsT : 1 ≤ sT := Nat.le_floor (by
    have hnn : (0 : ℝ) ≤ 4 * (G.c0 : ℝ) * (x.length + t₁ + t₂ + 1) := by positivity
    push_cast; linarith)
  have hlb : ∀ w : List Bool,
      ∑ u ∈ stringsUpTo s₁, ∑ v ∈ stringsUpTo s₂ with g.beta x u v = w,
          M₁.outputProb x s₁ u * M₂.outputProb (g.alpha x u) s₂ v ≤ S.outputProb x sT w :=
    fun w => seq_lower_bound G hG h₁ h₂ g x ht₁ ht₂ w
  refine ⟨fun w => by simpa [Desc.probR, Desc.machine, Machine.outputProbR] using hlb w, ?_⟩
  intro hhalt1 hhalt2
  -- Total sum of lower bounds over W equals 1
  let W : Finset (List Bool) := (stringsUpTo s₁ ×ˢ stringsUpTo s₂).image fun p => g.beta x p.1 p.2
  let RHS : List Bool → ℝ := fun w =>
    ∑ u ∈ stringsUpTo s₁, ∑ v ∈ stringsUpTo s₂ with g.beta x u v = w,
      M₁.outputProb x s₁ u * M₂.outputProb (g.alpha x u) s₂ v
  have hRHS_sum : ∑ w ∈ W, RHS w = 1 := by
    have hswap : ∑ w ∈ W, RHS w =
        ∑ u ∈ stringsUpTo s₁, ∑ v ∈ stringsUpTo s₂,
          M₁.outputProb x s₁ u * M₂.outputProb (g.alpha x u) s₂ v := by
      calc
        ∑ w ∈ W, RHS w
            = ∑ u ∈ stringsUpTo s₁, ∑ w ∈ W, ∑ v ∈ stringsUpTo s₂ with g.beta x u v = w,
                M₁.outputProb x s₁ u * M₂.outputProb (g.alpha x u) s₂ v := Finset.sum_comm
        _ = ∑ u ∈ stringsUpTo s₁, ∑ v ∈ stringsUpTo s₂,
                M₁.outputProb x s₁ u * M₂.outputProb (g.alpha x u) s₂ v := by
              refine Finset.sum_congr rfl fun u hu => ?_
              exact Finset.sum_fiberwise_of_maps_to
                (fun v hv => Finset.mem_image.mpr ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩, rfl⟩) _
    rw [hswap]
    have hinner : ∀ u ∈ stringsUpTo s₁,
        (∑ v ∈ stringsUpTo s₂, M₁.outputProb x s₁ u * M₂.outputProb (g.alpha x u) s₂ v) =
        M₁.outputProb x s₁ u := by
      intro u _
      rw [← Finset.mul_sum]
      by_cases hpos : 0 < M₁.outputProb x s₁ u
      · rw [sum_outputProb_stringsUpTo_eq_one h₂ (g.alpha x u) hs₂ (hhalt2 u hpos), mul_one]
      · have hnn : 0 ≤ M₁.outputProb x s₁ u := by
          rw [outputProb_eq_sum_branches h₁.toGateSafe h₁.out_kind x hs₁ u]
          exact Finset.sum_nonneg fun _ _ => sqNorm_nonneg _
        have hzero : M₁.outputProb x s₁ u = 0 := le_antisymm (not_lt.mp hpos) hnn
        simp [hzero]
    rw [Finset.sum_congr rfl hinner]
    exact sum_outputProb_stringsUpTo_eq_one h₁ x hs₁ hhalt1
  have hW_le_fin : ∑ w ∈ W, S.outputProb x sT w ≤
      ∑ ρ ∈ (S.recSeqs x sT).filter (fun ρ => ∀ C ∈ (S.branch x ρ).support, S.isFinal C.state = true),
        S.sqNorm (S.branch x ρ) := sum_outputProb_finset_le hS_gs hS_out x hsT W
  have hfin_le_one :
      (∑ ρ ∈ (S.recSeqs x sT).filter (fun ρ => ∀ C ∈ (S.branch x ρ).support, S.isFinal C.state = true),
        S.sqNorm (S.branch x ρ)) ≤ 1 := by
    rw [← sum_sqNorm_recSeqs hS_gs x sT]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sqNorm_nonneg _
  have hW_le_S : ∑ w ∈ W, RHS w ≤ ∑ w ∈ W, S.outputProb x sT w :=
    Finset.sum_le_sum fun w _ => hlb w
  have hS_W_eq : ∑ w ∈ W, S.outputProb x sT w = 1 := by linarith
  have hfin_eq_one :
      (∑ ρ ∈ (S.recSeqs x sT).filter (fun ρ => ∀ C ∈ (S.branch x ρ).support, S.isFinal C.state = true),
        S.sqNorm (S.branch x ρ)) = 1 := by linarith
  constructor
  · -- S.HaltsWithin x sT
    intro ρ hρ C hC
    by_contra hnf
    have hnot : ¬(∀ D ∈ (S.branch x ρ).support, S.isFinal D.state = true) := fun h => hnf (h C hC)
    have hsplit := Finset.sum_filter_add_sum_filter_not (S.recSeqs x sT)
      (fun ρ => ∀ D ∈ (S.branch x ρ).support, S.isFinal D.state = true)
      (fun ρ => S.sqNorm (S.branch x ρ))
    rw [hfin_eq_one, sum_sqNorm_recSeqs hS_gs x sT] at hsplit
    have hzero_sum : ∑ ρ ∈ (S.recSeqs x sT).filter (fun ρ => ¬∀ D ∈ (S.branch x ρ).support, S.isFinal D.state = true),
        S.sqNorm (S.branch x ρ) = 0 := by linarith
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sqNorm_nonneg _)).mp hzero_sum ρ
      (Finset.mem_filter.mpr ⟨hρ, hnot⟩)
    have hb0 : S.branch x ρ = 0 := (sqNorm_eq_zero_iff _).mp hzero
    change C ∈ (S.branch x ρ).support at hC
    rw [hb0, Finsupp.support_zero] at hC
    exact Finset.notMem_empty C hC
  · -- Exact equality for every w
    intro w
    change S.outputProb x sT w = RHS w
    by_cases hw : w ∈ W
    · have hdiff_sum : ∑ w' ∈ W, (S.outputProb x sT w' - RHS w') = 0 := by
        rw [Finset.sum_sub_distrib, hS_W_eq, hRHS_sum, sub_self]
      have hdiff0 := (Finset.sum_eq_zero_iff_of_nonneg (fun w' _ => sub_nonneg.mpr (hlb w'))).mp hdiff_sum w hw
      linarith
    · have hRHS0 : RHS w = 0 := by
        refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => ?_
        rcases Finset.mem_filter.mp hv with ⟨hv', hbw⟩
        exfalso; exact hw (Finset.mem_image.mpr ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv'⟩, hbw⟩)
      have hins_le : ∑ w' ∈ insert w W, S.outputProb x sT w' ≤ 1 :=
        le_trans (sum_outputProb_finset_le hS_gs hS_out x hsT (insert w W)) hfin_le_one
      rw [Finset.sum_insert hw, hS_W_eq] at hins_le
      have hnn : 0 ≤ S.outputProb x sT w := by
        rw [outputProb_eq_sum_branches hS_gs hS_out x hsT w]
        exact Finset.sum_nonneg fun _ _ => sqNorm_nonneg _
      linarith

end MainProof

end QuantumKtSoI_Lemma39_Aux

open QuantumKtSoI_Lemma39_Aux

theorem solution (G : GlueRoutines) (hG : G.Admissible) (e₁ e₂ : Desc) (g : Glue)
    (x : List Bool) (t₁ t₂ : ℝ) (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) :
    let T : ℝ := t₁ + t₂ + 4 * G.c0 * (x.length + t₁ + t₂ + 1)
    (∀ w : List Bool,
        ∑ u ∈ stringsUpTo ⌊t₁⌋₊, ∑ v ∈ stringsUpTo ⌊t₂⌋₊ with g.beta x u v = w,
            e₁.probR G x t₁ u * e₂.probR G (g.alpha x u) t₂ v ≤
          (Desc.seq g e₁ e₂).probR G x T w) ∧
      ((e₁.machine G).HaltsWithin x ⌊t₁⌋₊ →
        (∀ u, 0 < e₁.probR G x t₁ u → (e₂.machine G).HaltsWithin (g.alpha x u) ⌊t₂⌋₊) →
        ((Desc.seq g e₁ e₂).machine G).HaltsWithin x ⌊T⌋₊ ∧
          ∀ w : List Bool, (Desc.seq g e₁ e₂).probR G x T w =
            ∑ u ∈ stringsUpTo ⌊t₁⌋₊, ∑ v ∈ stringsUpTo ⌊t₂⌋₊ with g.beta x u v = w,
              e₁.probR G x t₁ u * e₂.probR G (g.alpha x u) t₂ v) :=
  lemma_3_9_main G hG e₁ e₂ g x t₁ t₂ ht₁ ht₂

