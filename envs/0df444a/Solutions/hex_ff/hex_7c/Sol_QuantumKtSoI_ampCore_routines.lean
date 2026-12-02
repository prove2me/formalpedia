-- Prove2me | solution 1 for QuantumKtSoI.ampCore_routines
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-01T19:34:26.184961+00:00
-- url     : https://prove2.me/submissions/2d86c645-4c4f-48f4-a8d2-87e31262c2ad

import Mathlib
import Definitions.hex_1e.hex_e3.Def_QuantumKtSoI_Desc
import Definitions.hex_1c.hex_fc.Def_QuantumKtSoI_RunSafe
import Definitions.hex_7a.hex_6a.Def_QuantumKtSoI_AmpTensor
import Theorems.hex_3e.hex_40.Thm_QuantumKtSoI_gateSafe_record_law

open Classical
open QuantumKtSoI

namespace QuantumKtSoI_AmpRoutines_Aux

section Helpers

variable {M : Machine} {r : ℕ+}

lemma sqNorm_step_proj (hM : GateSafe M) (φ : M.Config →₀ ℂ) (rec : M.Record) :
    M.sqNorm (M.step (M.proj rec φ)) = M.sqNorm (M.proj rec φ) :=
  (gateSafe_record_law hM).1 φ rec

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

lemma sqNorm_ne_zero_iff (v : M.Config →₀ ℂ) : M.sqNorm v ≠ 0 ↔ v ≠ 0 :=
  (sqNorm_eq_zero_iff v).ne

lemma branch_append_singleton (x : List Bool) (ρ : List M.Record) (rec : M.Record) :
    M.branch x (ρ ++ [rec]) = M.step (M.proj rec (M.branch x ρ)) := by
  simp [Machine.branch, List.foldl_append]

lemma config_ext {C₁ C₂ : M.Config}
    (hs : C₁.state = C₂.state) (hc : ∀ t j, C₁.cont t j = C₂.cont t j)
    (hh : ∀ t, C₁.head t = C₂.head t) : C₁ = C₂ := by
  cases C₁; cases C₂; simp only at hs hc hh; subst hs
  congr 1
  · funext t j; exact hc t j
  · funext t; exact hh t

lemma mask_apply_of_mem {q : M.Q} {σ : M.T → Sym} {t : M.T} (h : t ∈ M.act q) :
    M.mask q σ t = σ t := if_pos h

lemma classicalNext_eq_of_δ {C : M.Config} {q' : M.Q} {w' : M.T → Sym} {mv : M.T → Move}
    (hδ : M.δ C.state (M.mask C.state C.scanned) = (q', w', mv)) :
    C.classicalNext =
      { state := q'
        cont := fun t => if t ∈ M.act C.state then Function.update (C.cont t) (C.head t) (w' t) else C.cont t
        head := fun t => C.head t + (mv t).toInt } := by
  unfold Machine.Config.classicalNext; dsimp only; rw [hδ]

lemma classicalNext_eq_of_δ_id {C : M.Config} {q' : M.Q} {mv : M.T → Move}
    (hδ : M.δ C.state (M.mask C.state C.scanned) = (q', M.mask C.state C.scanned, mv)) :
    C.classicalNext =
      { state := q'
        cont := C.cont
        head := fun t => C.head t + (mv t).toInt } := by
  rw [classicalNext_eq_of_δ hδ]
  apply config_ext
  · rfl
  · intro t z; dsimp only
    by_cases ht : t ∈ M.act C.state
    · rw [if_pos ht, mask_apply_of_mem ht]
      by_cases hz : z = C.head t
      · subst hz; rw [Function.update_self]; rfl
      · rw [Function.update_of_ne hz]
    · rw [if_neg ht]
  · intro t; rfl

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

lemma ampSplice_inj {q : (ampCore M r).Q} {x : List Bool} {C C' : Fin r → M.Config}
    (hs : ∀ i, (C i).state = (C' i).state)
    (heq : ampSplice M r q x C = ampSplice M r q x C') : C = C' := by
  funext i
  apply config_ext (hs i)
  · intro s z
    exact congr_fun (congr_fun (congrArg Machine.Config.cont heq) (ampCp M r i s)) z
  · intro s
    exact congr_fun (congrArg Machine.Config.head heq) (ampCp M r i s)

lemma ampTensor_apply_splice {q : (ampCore M r).Q} {x : List Bool}
    {V : Fin r → (M.Config →₀ ℂ)} {cs : Fin r → M.Q}
    (hV_st : ∀ i, ∀ D ∈ (V i).support, D.state = cs i)
    {C : Fin r → M.Config} (hC : ∀ i, C i ∈ (V i).support) :
    ampTensor M r q x V (ampSplice M r q x C) = ∏ i : Fin r, V i (C i) := by
  unfold ampTensor
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single C]
  · simp
  · intro D hD hne
    rw [Finsupp.single_apply, if_neg]
    intro heq
    have hD' : ∀ i, D i ∈ (V i).support := Fintype.mem_piFinset.mp hD
    exact hne (ampSplice_inj (fun i => (hV_st i (D i) (hD' i)).trans (hV_st i (C i) (hC i)).symm) heq)
  · intro hnot; exact absurd (Fintype.mem_piFinset.mpr hC) hnot

lemma mem_support_ampTensor_iff {q : (ampCore M r).Q} {x : List Bool}
    {V : Fin r → (M.Config →₀ ℂ)} {cs : Fin r → M.Q}
    (hV_st : ∀ i, ∀ D ∈ (V i).support, D.state = cs i)
    (C_A : (ampCore M r).Config) :
    C_A ∈ (ampTensor M r q x V).support ↔
      ∃ C : Fin r → M.Config, (∀ i, C i ∈ (V i).support) ∧ ampSplice M r q x C = C_A := by
  constructor
  · intro hmem
    have hne := Finsupp.mem_support_iff.mp hmem
    unfold ampTensor at hne
    rw [Finsupp.finsetSum_apply] at hne
    obtain ⟨C, hC, hCne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    refine ⟨C, Fintype.mem_piFinset.mp hC, ?_⟩
    by_contra hneq; exact hCne (by simp [hneq])
  · rintro ⟨C, hC, rfl⟩
    rw [Finsupp.mem_support_iff, ampTensor_apply_splice hV_st hC]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => Finsupp.mem_support_iff.mp (hC i)

lemma ampTensor_single (q : (ampCore M r).Q) (x : List Bool) (C : Fin r → M.Config) :
    ampTensor M r q x (fun i => Finsupp.single (C i) 1) =
      Finsupp.single (ampSplice M r q x C) 1 := by
  unfold ampTensor
  have hpi : Fintype.piFinset (fun i => (Finsupp.single (C i) (1 : ℂ)).support) = {C} := by
    ext D; simp only [Fintype.mem_piFinset, Finset.mem_singleton, Finsupp.mem_support_iff, Finsupp.single_apply]
    constructor
    · intro h; funext i; by_contra hne; exact h i (if_neg (Ne.symm hne))
    · rintro rfl i; simp
  rw [hpi, Finset.sum_singleton]; simp

/-- Shift the `M.outT` head and every qubit tape whose companion is `M.outT` by `δ`. -/
def shiftOutHead (M : Machine) (δ : ℤ) (C : M.Config) : M.Config where
  state := C.state
  cont := C.cont
  head := fun t =>
    if t = M.outT ∨ (M.kind t = TapeKind.qubit ∧ M.companion t = M.outT)
    then C.head t + δ else C.head t

lemma shiftOutHead_invol (δ : ℤ) (C : M.Config) :
    shiftOutHead M (-δ) (shiftOutHead M δ C) = C := by
  apply config_ext
  · rfl
  · intro _ _; rfl
  · intro t; dsimp only [shiftOutHead]; split_ifs <;> ring

lemma shiftOutHead_inj (δ : ℤ) : Function.Injective (shiftOutHead M δ) :=
  fun _ _ h => by have := congrArg (shiftOutHead M (-δ)) h; simpa [shiftOutHead_invol] using this

lemma shiftOutHead_zero (C : M.Config) : shiftOutHead M 0 C = C := by
  apply config_ext
  · rfl
  · intro _ _; rfl
  · intro t; dsimp only [shiftOutHead]; split_ifs <;> simp

lemma shiftOutHead_add (δ₁ δ₂ : ℤ) (C : M.Config) :
    shiftOutHead M δ₂ (shiftOutHead M δ₁ C) = shiftOutHead M (δ₁ + δ₂) C := by
  apply config_ext
  · rfl
  · intro _ _; rfl
  · intro t; dsimp only [shiftOutHead]; split_ifs <;> ring

lemma mapDomain_shiftOutHead_zero (v : M.Config →₀ ℂ) :
    v.mapDomain (shiftOutHead M 0) = v := by
  have h : shiftOutHead M 0 = id := funext shiftOutHead_zero
  rw [h, Finsupp.mapDomain_id]

lemma mapDomain_shiftOutHead_comp (δ₁ δ₂ : ℤ) (v : M.Config →₀ ℂ) :
    (v.mapDomain (shiftOutHead M δ₁)).mapDomain (shiftOutHead M δ₂) =
      v.mapDomain (shiftOutHead M (δ₁ + δ₂)) := by
  rw [← Finsupp.mapDomain_comp]
  congr 1; funext C; exact shiftOutHead_add δ₁ δ₂ C

lemma sqNorm_mapDomain_shiftOutHead (δ : ℤ) (v : M.Config →₀ ℂ) :
    M.sqNorm (v.mapDomain (shiftOutHead M δ)) = M.sqNorm v := by
  have hinj := shiftOutHead_inj (M := M) δ
  have happly : ∀ C, (v.mapDomain (shiftOutHead M δ)) (shiftOutHead M δ C) = v C :=
    fun C => Finsupp.mapDomain_apply hinj v C
  have hsup : (v.mapDomain (shiftOutHead M δ)).support = v.support.image (shiftOutHead M δ) := by
    ext D; simp only [Finset.mem_image]
    constructor
    · intro hD; exact Finset.mem_image.mp (Finsupp.mapDomain_support hD)
    · rintro ⟨C, hC, rfl⟩; rw [Finsupp.mem_support_iff, happly]; exact Finsupp.mem_support_iff.mp hC
  unfold Machine.sqNorm Finsupp.sum
  rw [hsup, Finset.sum_image (fun _ _ _ _ h => hinj h)]
  exact Finset.sum_congr rfl fun C _ => by rw [happly]

lemma ampTensor_mapDomain_shift (q q' : (ampCore M r).Q) (x : List Bool)
    (V : Fin r → (M.Config →₀ ℂ)) (δ : Fin r → ℤ) :
    (ampTensor M r q x V).mapDomain (fun C_A =>
      { state := q'
        cont := C_A.cont
        head := fun t => match t with
          | Sum.inr (Sum.inr (i, s)) =>
              if s = M.outT ∨ (M.kind s = TapeKind.qubit ∧ M.companion s = M.outT)
              then C_A.head t + δ i else C_A.head t
          | _ => C_A.head t }) =
    ampTensor M r q' x (fun i => (V i).mapDomain (shiftOutHead M (δ i))) := by
  unfold ampTensor
  rw [Finsupp.mapDomain_finsetSum]
  have hsup : ∀ i, ((V i).mapDomain (shiftOutHead M (δ i))).support = (V i).support.image (shiftOutHead M (δ i)) := by
    intro i; ext D; simp only [Finset.mem_image]
    constructor
    · intro hD; exact Finset.mem_image.mp (Finsupp.mapDomain_support hD)
    · rintro ⟨C, hC, rfl⟩
      rw [Finsupp.mem_support_iff, Finsupp.mapDomain_apply (shiftOutHead_inj (δ i))]
      exact Finsupp.mem_support_iff.mp hC
  refine Finset.sum_bij (fun C _ i => shiftOutHead M (δ i) (C i)) ?_ ?_ ?_ ?_
  · intro C hC
    refine Fintype.mem_piFinset.mpr fun i => ?_
    rw [hsup i]; exact Finset.mem_image_of_mem _ (Fintype.mem_piFinset.mp hC i)
  · intro C₁ _ C₂ _ h
    funext i; exact shiftOutHead_inj (δ i) (congr_fun h i)
  · intro D hD
    have hD' : ∀ i, ∃ C_i ∈ (V i).support, shiftOutHead M (δ i) C_i = D i := by
      intro i; have hi := Fintype.mem_piFinset.mp hD i; rw [hsup i] at hi
      exact Finset.mem_image.mp hi
    choose C hC_mem hC_eq using hD'
    exact ⟨C, Fintype.mem_piFinset.mpr hC_mem, funext hC_eq⟩
  · intro C _
    rw [Finsupp.mapDomain_single]
    congr 1
    · apply config_ext
      · rfl
      · intro t z; rcases t with ⟨⟩ | ⟨⟩ | ⟨i, s⟩ <;> rfl
      · intro t; rcases t with ⟨⟩ | ⟨⟩ | ⟨i, s⟩ <;> rfl
    · refine Finset.prod_congr rfl fun i _ => ?_
      exact (Finsupp.mapDomain_apply (shiftOutHead_inj (δ i)) (V i) (C i)).symm

lemma amp_det_classical_step {v : (ampCore M r).Config →₀ ℂ}
    {q : (ampCore M r).Q} (hnf : (ampCore M r).isFinal q = false)
    (hng : (ampCore M r).isGate q = false)
    {σ₀ : (ampCore M r).T → Sym}
    (hall : ∀ C ∈ v.support, C.state = q ∧ (ampCore M r).mask q C.scanned = σ₀) :
    let r₀ := Machine.Record.cl q σ₀
    (∀ C ∈ v.support, C.record = r₀) ∧
    (ampCore M r).step ((ampCore M r).proj r₀ v) = v.mapDomain Machine.Config.classicalNext := by
  have hrec : ∀ C ∈ v.support, C.record = Machine.Record.cl q σ₀ := by
    intro C hC; rcases hall C hC with ⟨hs, hm⟩
    unfold Machine.Config.record
    rw [hs, if_neg (by simp [hnf]), if_neg (by simp [hng]), hm]
  refine ⟨hrec, ?_⟩
  have hproj : (ampCore M r).proj (Machine.Record.cl q σ₀) v = v := by
    ext C; simp only [Machine.proj, Finsupp.filter_apply]
    by_cases hC : C ∈ v.support
    · rw [if_pos (hrec C hC)]
    · simp [Finsupp.notMem_support_iff.mp hC]
  rw [hproj]
  have hstep : (ampCore M r).step v = ∑ C ∈ v.support, v C • C.stepBasis := by
    simp [Machine.step, Finsupp.linearCombination_apply, Finsupp.sum]
  rw [hstep]; unfold Finsupp.mapDomain Finsupp.sum
  refine Finset.sum_congr rfl fun C hC => ?_
  have hs := (hall C hC).1
  unfold Machine.Config.stepBasis
  rw [hs, if_neg (by simp [hnf]), if_neg (by simp [hng]), Finsupp.smul_single, smul_eq_mul, mul_one]

/-! ### 1. Loading Phase (`2 * |x| + 3` deterministic steps) -/

def loadCfg (M : Machine) (r : ℕ+) (x : List Bool) (k : Fin 3) (pos : ℤ) (written : ℕ) :
    (ampCore M r).Config where
  state := Sum.inl k
  cont := fun t =>
    match t with
    | Sum.inl () => stringTape x
    | Sum.inr (Sum.inl ()) => ampBlankTape
    | Sum.inr (Sum.inr (_, s)) =>
        if s = M.inT then
          fun z => if z = 0 then Sym.mark
            else if 1 ≤ z ∧ z ≤ written then Sym.ofBit (x.getD (z - 1).toNat false)
            else Sym.blank
        else fun z => if z = 0 then Sym.mark else M.blankOf s
  head := fun t =>
    match t with
    | Sum.inl () => pos
    | Sum.inr (Sum.inl ()) => 0
    | Sum.inr (Sum.inr (_, s)) =>
        if s = M.inT ∨ (M.kind s = TapeKind.qubit ∧ M.companion s = M.inT) then pos else 0

lemma loadCfg_head_shift (hM : RunSafe M) (x : List Bool) (k k' : Fin 3) (pos : ℤ) (w w' : ℕ)
    (mv : Move) (t : (ampCore M r).T) :
    (loadCfg M r x k pos w).head t +
      (ampMoves M r (fun t => if t = ampIn M r ∨ ∃ i, t = ampCp M r i M.inT then mv else Move.N) t).toInt =
    (loadCfg M r x k' (pos + mv.toInt) w').head t := by
  rcases t with ⟨⟩ | ⟨⟩ | ⟨i, s⟩
  · simp [loadCfg, ampMoves, ampIn]
  · simp [loadCfg, ampMoves, ampIn, ampCp, Move.toInt]
  · dsimp only [loadCfg, ampMoves]
    by_cases hq : M.kind s = TapeKind.qubit
    · rw [if_pos hq]
      have hsne : s ≠ M.inT := fun h => by rw [h, hM.in_kind] at hq; cases hq
      by_cases hc : M.companion s = M.inT
      · simp [hsne, hq, hc, ampCp, ampIn]
      · have hnot : ¬(ampCp M r i (M.companion s) = ampIn M r ∨ ∃ j, ampCp M r i (M.companion s) = ampCp M r j M.inT) := by
          rintro (h | ⟨j, h⟩)
          · cases h
          · unfold ampCp at h; injection h with h1; injection h1 with h2
            exact hc (Prod.mk.inj h2).2
        simp [hsne, hq, hc, hnot, Move.toInt]
    · rw [if_neg hq]
      by_cases hs : s = M.inT
      · subst hs; simp [hq, ampCp]
      · have hnot : ¬(ampCp M r i s = ampIn M r ∨ ∃ j, ampCp M r i s = ampCp M r j M.inT) := by
          rintro (h | ⟨j, h⟩)
          · cases h
          · unfold ampCp at h; injection h with h1; injection h1 with h2
            exact hs (Prod.mk.inj h2).2
        simp [hs, hq, hnot, Move.toInt]

lemma loadCfg_init (hM : RunSafe M) (x : List Bool) :
    (ampCore M r).initConfig x = loadCfg M r x 0 0 0 := by
  apply config_ext
  · rfl
  · intro t z
    rcases t with ⟨⟩ | ⟨⟩ | ⟨i, s⟩
    · simp [Machine.initConfig, loadCfg, ampCore, ampIn, stringTape, Machine.blankOf]
    · simp [Machine.initConfig, loadCfg, ampCore, ampIn, ampBlankTape, Machine.blankOf]
    · dsimp only [Machine.initConfig, loadCfg, ampCore, ampIn]
      have hne : (Sum.inr (Sum.inr (i, s)) : AmpT M r) ≠ Sum.inl () := by intro h; cases h
      simp only [hne, false_and, ↓reduceIte]
      by_cases hs : s = M.inT
      · subst hs; rw [if_pos rfl]
        have hbl : M.blankOf M.inT = Sym.blank := by simp [Machine.blankOf, hM.in_kind]
        change (if z = 0 then Sym.mark else M.blankOf M.inT) = _
        rw [hbl]; split_ifs with h0 h1
        · rfl
        · omega
        · rfl
      · rw [if_neg hs]; rfl
  · intro t; rcases t with ⟨⟩ | ⟨⟩ | ⟨i, s⟩ <;> simp [Machine.initConfig, loadCfg]

lemma loadCfg_step_zero (hM : RunSafe M) (x : List Bool) :
    (loadCfg M r x 0 0 0).classicalNext = loadCfg M r x 1 1 0 := by
  have hδ : (ampCore M r).δ (loadCfg M r x 0 0 0).state
      ((ampCore M r).mask (loadCfg M r x 0 0 0).state (loadCfg M r x 0 0 0).scanned) =
      ((Sum.inl 1 : (ampCore M r).Q),
        (ampCore M r).mask (loadCfg M r x 0 0 0).state (loadCfg M r x 0 0 0).scanned,
        ampMoves M r (fun t => if t = ampIn M r ∨ ∃ i, t = ampCp M r i M.inT then Move.R else Move.N)) := rfl
  rw [classicalNext_eq_of_δ_id hδ]
  apply config_ext
  · rfl
  · intro _ _; rfl
  · intro t; exact loadCfg_head_shift hM x 0 1 0 0 0 Move.R t

lemma loadCfg_step_one_bit (hM : RunSafe M) (x : List Bool) {m : ℕ} (hm : m < x.length) :
    (loadCfg M r x 1 (m + 1) m).classicalNext = loadCfg M r x 1 (m + 2) (m + 1) := by
  let C := loadCfg M r x 1 (m + 1) m
  have hin : (ampIn M r : (ampCore M r).T) ∈ (ampCore M r).act C.state := Finset.mem_insert_self _ _
  have hscan_in : (ampCore M r).mask C.state C.scanned (ampIn M r) = Sym.ofBit (x.getD m false) := by
    rw [mask_apply_of_mem hin]
    change stringTape x (m + 1) = Sym.ofBit (x.getD m false)
    simp only [stringTape, show ((m : ℤ) + 1) ≠ 0 by omega, ↓reduceIte,
      show (1 : ℤ) ≤ m + 1 ∧ (m : ℤ) + 1 ≤ x.length by omega, and_self]
    congr 1; simp
  have hisbit : Sym.isBit ((ampCore M r).mask C.state C.scanned (ampIn M r)) = true := by
    rw [hscan_in]; cases x.getD m false <;> rfl
  have hδ_gen : ∀ σ : AmpT M r → Sym, σ (ampIn M r) = Sym.ofBit (x.getD m false) →
      ampRoutineδ M r (Sum.inl 1) σ =
        (Sum.inl 1, fun _ => Sym.ofBit (x.getD m false),
          ampMoves M r (fun t => if t = ampIn M r ∨ ∃ i, t = ampCp M r i M.inT then Move.R else Move.N)) := by
    intro σ hσ
    have hb : Sym.isBit (σ (ampIn M r)) = true := by rw [hσ]; cases x.getD m false <;> rfl
    unfold ampRoutineδ; dsimp only
    rw [if_neg (by decide), if_pos rfl, if_pos hb, hσ]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    dsimp only; funext t; by_cases ht : t = ampIn M r
    · subst ht; rw [if_pos rfl, hσ]
    · rw [if_neg ht]
  have hδ : (ampCore M r).δ C.state ((ampCore M r).mask C.state C.scanned) =
      ((Sum.inl 1 : (ampCore M r).Q),
        fun _ => Sym.ofBit (x.getD m false),
        ampMoves M r (fun t => if t = ampIn M r ∨ ∃ i, t = ampCp M r i M.inT then Move.R else Move.N)) :=
    hδ_gen _ hscan_in
  rw [classicalNext_eq_of_δ hδ]
  apply config_ext
  · rfl
  · intro t z; dsimp only
    by_cases hmem : t ∈ (ampCore M r).act C.state
    · rw [if_pos hmem]
      have ht_mem : (t : AmpT M r) = ampIn M r ∨ ∃ i : Fin r, (t : AmpT M r) = ampCp M r i M.inT := by
        change (t : AmpT M r) ∈ insert (ampIn M r) (Finset.univ.image fun i => ampCp M r i M.inT) at hmem
        rcases Finset.mem_insert.mp hmem with h1 | h2
        · exact Or.inl h1
        · rcases Finset.mem_image.mp h2 with ⟨i, _, hi⟩
          exact Or.inr ⟨i, hi.symm⟩
      rcases ht_mem with h1 | ⟨i, hi⟩
      · have hhd : C.head t = (m : ℤ) + 1 := by
          change (loadCfg M r x 1 (m + 1) m).head t = _; rw [h1]; rfl
        have hct : C.cont t = stringTape x := by
          change (loadCfg M r x 1 (m + 1) m).cont t = _; rw [h1]; rfl
        have hct' : (loadCfg M r x 1 (m + 2) (m + 1)).cont t = stringTape x := by
          rw [h1]; rfl
        rw [hhd, hct, hct']
        by_cases hz : z = (m : ℤ) + 1
        · subst hz; rw [Function.update_self]
          simp only [stringTape, show ((m : ℤ) + 1) ≠ 0 by omega, ↓reduceIte,
            show (1 : ℤ) ≤ m + 1 ∧ (m : ℤ) + 1 ≤ x.length by omega, and_self]
          congr 1; simp
        · rw [Function.update_of_ne hz]
      · have hhd : C.head t = (m : ℤ) + 1 := by
          change (loadCfg M r x 1 (m + 1) m).head t = _; rw [hi]; simp [loadCfg, ampCp]
        have hct : C.cont t = fun z => if z = 0 then Sym.mark
            else if 1 ≤ z ∧ z ≤ (m : ℤ) then Sym.ofBit (x.getD (z - 1).toNat false) else Sym.blank := by
          change (loadCfg M r x 1 (m + 1) m).cont t = _; rw [hi]; simp [loadCfg, ampCp]
        have hct' : (loadCfg M r x 1 (m + 2) (m + 1)).cont t = fun z => if z = 0 then Sym.mark
            else if 1 ≤ z ∧ z ≤ ((m + 1 : ℕ) : ℤ) then Sym.ofBit (x.getD (z - 1).toNat false) else Sym.blank := by
          rw [hi]; simp [loadCfg, ampCp]
        rw [hhd, hct, hct']
        by_cases hz : z = (m : ℤ) + 1
        · subst hz; rw [Function.update_self]
          simp only [show ((m : ℤ) + 1) ≠ 0 by omega, ↓reduceIte,
            show (1 : ℤ) ≤ m + 1 ∧ (m : ℤ) + 1 ≤ ↑(m + 1) by omega, and_self]
          congr 1; simp
        · rw [Function.update_of_ne hz]
          by_cases h0 : z = 0
          · simp [h0]
          · have hiff : (1 ≤ z ∧ z ≤ (m : ℤ)) ↔ (1 ≤ z ∧ z ≤ ↑(m + 1)) := by omega
            simp [h0, hiff]
    · rw [if_neg hmem]
      change (loadCfg M r x 1 (m + 1) m).cont t z = (loadCfg M r x 1 (m + 2) (m + 1)).cont t z
      let t' : AmpT M r := t
      have hnot' : ∀ i : Fin r, t' ≠ ampCp M r i M.inT := by
        intro i hi
        apply hmem
        change t' ∈ insert (ampIn M r) (Finset.univ.image fun i => ampCp M r i M.inT)
        rw [hi]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      rcases t with ⟨⟩ | ⟨⟩ | ⟨i, s⟩
      · rfl
      · rfl
      · have hs : s ≠ M.inT := fun h => hnot' i (by change (Sum.inr (Sum.inr (i, s)) : AmpT M r) = _; rw [h]; rfl)
        simp [loadCfg, hs]
  · intro t
    have h := loadCfg_head_shift hM x 1 1 (m + 1) m (m + 1) Move.R t
    have hpos : ((m : ℤ) + 1) + Move.R.toInt = (m : ℤ) + 2 := by simp [Move.toInt]; ring
    rw [hpos] at h; exact h

lemma loadCfg_step_one_end (hM : RunSafe M) (x : List Bool) :
    (loadCfg M r x 1 (x.length + 1) x.length).classicalNext =
      loadCfg M r x 2 x.length x.length := by
  let C := loadCfg M r x 1 (x.length + 1) x.length
  have hin : (ampIn M r : (ampCore M r).T) ∈ (ampCore M r).act C.state := Finset.mem_insert_self _ _
  have hscan_in : (ampCore M r).mask C.state C.scanned (ampIn M r) = Sym.blank := by
    rw [mask_apply_of_mem hin]
    change stringTape x (x.length + 1) = Sym.blank
    simp [stringTape, show ((x.length : ℤ) + 1) ≠ 0 by omega]
  have hnotbit : ¬(Sym.isBit ((ampCore M r).mask C.state C.scanned (ampIn M r)) = true) := by
    rw [hscan_in]; decide
  have hδ : (ampCore M r).δ C.state ((ampCore M r).mask C.state C.scanned) =
      ((Sum.inl 2 : (ampCore M r).Q), (ampCore M r).mask C.state C.scanned,
        ampMoves M r (fun t => if t = ampIn M r ∨ ∃ i, t = ampCp M r i M.inT then Move.L else Move.N)) := by
    change ampRoutineδ M r (Sum.inl 1) _ = _
    unfold ampRoutineδ; dsimp only
    rw [if_neg (by decide), if_pos rfl, if_neg hnotbit]; rfl
  rw [classicalNext_eq_of_δ_id hδ]
  apply config_ext
  · rfl
  · intro _ _; rfl
  · intro t
    have h := loadCfg_head_shift hM x 1 2 (x.length + 1) x.length x.length Move.L t
    have hpos : ((x.length : ℤ) + 1) + Move.L.toInt = x.length := by simp [Move.toInt]
    rw [hpos] at h; exact h

lemma loadCfg_step_two_back (hM : RunSafe M) (x : List Bool) (d : ℕ) :
    (loadCfg M r x 2 (d + 1) x.length).classicalNext = loadCfg M r x 2 d x.length := by
  let C := loadCfg M r x 2 (d + 1) x.length
  have hin : (ampIn M r : (ampCore M r).T) ∈ (ampCore M r).act C.state := Finset.mem_insert_self _ _
  have hscan_in : (ampCore M r).mask C.state C.scanned (ampIn M r) ≠ Sym.mark := by
    rw [mask_apply_of_mem hin]
    change stringTape x (d + 1) ≠ Sym.mark
    simp only [stringTape, show ((d : ℤ) + 1) ≠ 0 by omega, ↓reduceIte]
    split_ifs
    · cases x.getD _ false <;> decide
    · decide
  have hδ : (ampCore M r).δ C.state ((ampCore M r).mask C.state C.scanned) =
      ((Sum.inl 2 : (ampCore M r).Q), (ampCore M r).mask C.state C.scanned,
        ampMoves M r (fun t => if t = ampIn M r ∨ ∃ i, t = ampCp M r i M.inT then Move.L else Move.N)) := by
    change ampRoutineδ M r (Sum.inl 2) _ = _
    unfold ampRoutineδ; dsimp only
    rw [if_neg (by decide), if_neg (by decide), if_neg hscan_in]; rfl
  rw [classicalNext_eq_of_δ_id hδ]
  apply config_ext
  · rfl
  · intro _ _; rfl
  · intro t
    have h := loadCfg_head_shift hM x 2 2 (d + 1) x.length x.length Move.L t
    have hpos : ((d : ℤ) + 1) + Move.L.toInt = d := by simp [Move.toInt]
    rw [hpos] at h; exact h

lemma loadCfg_step_two_done (hM : RunSafe M) (x : List Bool) :
    (loadCfg M r x 2 0 x.length).classicalNext =
      ampSplice M r (ampRun ⟨0, r.pos⟩ (fun _ => M.init) ∅) x (fun _ => M.initConfig x) := by
  let C := loadCfg M r x 2 0 x.length
  have hin : (ampIn M r : (ampCore M r).T) ∈ (ampCore M r).act C.state := Finset.mem_insert_self _ _
  have hscan_in : (ampCore M r).mask C.state C.scanned (ampIn M r) = Sym.mark := by
    rw [mask_apply_of_mem hin]; rfl
  have hδ : (ampCore M r).δ C.state ((ampCore M r).mask C.state C.scanned) =
      ((ampRun ⟨0, r.pos⟩ (fun _ => M.init) ∅ : (ampCore M r).Q),
        (ampCore M r).mask C.state C.scanned,
        fun _ => Move.N) := by
    change ampRoutineδ M r (Sum.inl 2) _ = _
    unfold ampRoutineδ; dsimp only
    rw [if_neg (by decide), if_neg (by decide), if_pos hscan_in]; rfl
  rw [classicalNext_eq_of_δ_id hδ]
  apply config_ext
  · rfl
  · intro t z
    rcases t with ⟨⟩ | ⟨⟩ | ⟨i, s⟩
    · rfl
    · rfl
    · dsimp only [C, loadCfg, ampSplice, Machine.initConfig]
      by_cases hs : s = M.inT
      · subst hs
        have hbl : M.blankOf M.inT = Sym.blank := by simp [Machine.blankOf, hM.in_kind]
        simp [hbl]
      · simp [hs]
  · intro t
    rcases t with ⟨⟩ | ⟨⟩ | ⟨i, s⟩ <;> simp [C, loadCfg, ampSplice, Machine.initConfig, Move.toInt]

lemma amp_load_run (hM : RunSafe M) (x : List Bool) :
    ∃ ρ_load : List (ampCore M r).Record,
      ρ_load.length = 2 * x.length + 3 ∧
      (∀ j (hj : j < ρ_load.length), (ampCore M r).branch x (ρ_load.take j) ≠ 0 ∧
        ∀ C ∈ ((ampCore M r).branch x (ρ_load.take j)).support, C.record = ρ_load[j]) ∧
      (ampCore M r).branch x ρ_load =
        ampTensor M r (ampRun ⟨0, r.pos⟩ (fun _ => M.init) ∅) x (fun _ => M.branch x []) := by
  have hsingle_step : ∀ (ρ : List (ampCore M r).Record) (C : (ampCore M r).Config)
      (hnf : (ampCore M r).isFinal C.state = false) (hng : (ampCore M r).isGate C.state = false),
      (ampCore M r).branch x ρ = Finsupp.single C 1 →
      (ampCore M r).branch x ρ ≠ 0 ∧
      (∀ D ∈ ((ampCore M r).branch x ρ).support, D.record = C.record) ∧
      (ampCore M r).branch x (ρ ++ [C.record]) = Finsupp.single C.classicalNext 1 := by
    intro ρ C hnf hng hbr
    refine ⟨by rw [hbr]; simp, fun D hD => by rw [hbr] at hD; simp at hD; rw [hD], ?_⟩
    rw [branch_append_singleton, hbr]
    have hproj : (ampCore M r).proj C.record (Finsupp.single C 1) = Finsupp.single C 1 := by
      ext D; simp only [Machine.proj, Finsupp.filter_apply, Finsupp.single_apply]
      by_cases hCD : C = D
      · subst hCD; simp
      · simp [hCD]
    rw [hproj, Machine.step, Finsupp.linearCombination_single, one_smul]
    unfold Machine.Config.stepBasis
    rw [if_neg (by simp [hnf]), if_neg (by simp [hng])]
  let N := 2 * x.length + 3
  let cfg : ℕ → (ampCore M r).Config := fun j =>
    if j = 0 then loadCfg M r x 0 0 0
    else if j ≤ x.length + 1 then loadCfg M r x 1 (j : ℤ) (j - 1)
    else if j ≤ 2 * x.length + 2 then loadCfg M r x 2 ((2 * x.length + 2 - j : ℕ) : ℤ) x.length
    else ampSplice M r (ampRun ⟨0, r.pos⟩ (fun _ => M.init) ∅) x (fun _ => M.initConfig x)
  let ρ_load : List (ampCore M r).Record := List.ofFn fun j : Fin N => (cfg j.val).record
  have hlen_load : ρ_load.length = N := List.length_ofFn
  have hget_load : ∀ j (hj : j < ρ_load.length), ρ_load[j] = (cfg j).record := by
    intro j hj; simp only [ρ_load, List.getElem_ofFn]
  have hbr_take : ∀ j ≤ N, (ampCore M r).branch x (ρ_load.take j) = Finsupp.single (cfg j) 1 := by
    intro j hj
    induction j with
    | zero =>
        simp only [List.take_zero, Machine.branch, List.foldl_nil, cfg, ↓reduceIte]
        rw [loadCfg_init hM x]
    | succ j ih =>
        have hjlt : j < N := by omega
        have htake : ρ_load.take (j + 1) = ρ_load.take j ++ [(cfg j).record] := by
          rw [List.take_succ_eq_append_getElem (by rw [hlen_load]; exact hjlt)]
          congr 2; exact hget_load j (by rw [hlen_load]; exact hjlt)
        rw [htake]
        have hjle2 : j ≤ 2 * x.length + 2 := by omega
        have hnf : (ampCore M r).isFinal (cfg j).state = false := by
          dsimp only [cfg]; split_ifs <;> rfl
        have hng : (ampCore M r).isGate (cfg j).state = false := by
          dsimp only [cfg]; split_ifs <;> rfl
        have hst := (hsingle_step (ρ_load.take j) (cfg j) hnf hng (ih (by omega))).2.2
        rw [hst]; congr 1
        by_cases h0 : j = 0
        · subst h0
          simp only [cfg, ↓reduceIte, show ¬(1 = 0) by omega, show (1 : ℕ) ≤ x.length + 1 by omega,
            Nat.sub_self]
          exact loadCfg_step_zero hM x
        · by_cases h1 : j ≤ x.length
          · have h1' : j ≤ x.length + 1 := by omega
            have h1'' : j + 1 ≤ x.length + 1 := by omega
            simp only [cfg, h0, ↓reduceIte, h1', h1'', show ¬(j + 1 = 0) by omega]
            have hm : j - 1 < x.length := by omega
            have hstep := loadCfg_step_one_bit (r := r) hM x hm
            have hcast1 : ((j - 1 : ℕ) : ℤ) + 1 = (j : ℤ) := by omega
            have hcast2 : ((j - 1 : ℕ) : ℤ) + 2 = ((j + 1 : ℕ) : ℤ) := by omega
            have hsub1 : (j - 1) + 1 = j := by omega
            have hsub2 : j + 1 - 1 = j := by omega
            rw [hcast1, hcast2, hsub1] at hstep
            simpa [hsub2] using hstep
          · by_cases h2 : j = x.length + 1
            · subst h2
              simp only [cfg, show ¬(x.length + 1 = 0) by omega, le_refl, ↓reduceIte,
                show ¬(x.length + 1 + 1 = 0) by omega, show ¬(x.length + 1 + 1 ≤ x.length + 1) by omega,
                show x.length + 1 + 1 ≤ 2 * x.length + 2 by omega]
              have hsub1 : x.length + 1 - 1 = x.length := by omega
              have hsub2 : 2 * x.length + 2 - (x.length + 1 + 1) = x.length := by omega
              rw [hsub1, hsub2]; push_cast
              exact loadCfg_step_one_end hM x
            · by_cases h3 : j < 2 * x.length + 2
              · simp only [cfg, h0, show ¬(j ≤ x.length + 1) by omega, show j ≤ 2 * x.length + 2 by omega,
                  ↓reduceIte, show ¬(j + 1 = 0) by omega, show ¬(j + 1 ≤ x.length + 1) by omega,
                  show j + 1 ≤ 2 * x.length + 2 by omega]
                set d := 2 * x.length + 2 - (j + 1)
                have hd : ((2 * x.length + 2 - j : ℕ) : ℤ) = (d : ℤ) + 1 := by omega
                rw [hd]; exact loadCfg_step_two_back hM x d
              · have hj_eq : j = 2 * x.length + 2 := by omega
                subst hj_eq
                simp only [cfg, show ¬(2 * x.length + 2 = 0) by omega,
                  show ¬(2 * x.length + 2 ≤ x.length + 1) by omega, le_refl, ↓reduceIte,
                  show ¬(2 * x.length + 2 + 1 = 0) by omega,
                  show ¬(2 * x.length + 2 + 1 ≤ x.length + 1) by omega,
                  show ¬(2 * x.length + 2 + 1 ≤ 2 * x.length + 2) by omega, Nat.sub_self, Nat.cast_zero]
                exact loadCfg_step_two_done hM x
  refine ⟨ρ_load, hlen_load, ?_, ?_⟩
  · intro j hj
    have hjN : j < N := hlen_load ▸ hj
    have hbr := hbr_take j (le_of_lt hjN)
    refine ⟨by rw [hbr]; simp, fun C hC => ?_⟩
    rw [hbr] at hC; simp at hC; rw [hC, hget_load j hj]
  · have hbr := hbr_take N le_rfl
    have htake : ρ_load.take N = ρ_load := List.take_of_length_le (le_of_eq hlen_load)
    rw [htake] at hbr
    have hcfgN : cfg N = ampSplice M r (ampRun ⟨0, r.pos⟩ (fun _ => M.init) ∅) x (fun _ => M.initConfig x) := by
      simp only [cfg, N, show ¬(2 * x.length + 3 = 0) by omega,
        show ¬(2 * x.length + 3 ≤ x.length + 1) by omega,
        show ¬(2 * x.length + 3 ≤ 2 * x.length + 2) by omega, ↓reduceIte]
    rw [hbr, hcfgN]
    exact (ampTensor_single (ampRun ⟨0, r.pos⟩ (fun _ => M.init) ∅) x (fun _ => M.initConfig x)).symm

/-! ### 2. Comparison Phase (`ampCmp` & `ampNextCmp`) -/

lemma amp_cmp_step_tensor (hM : RunSafe M) {i j : Fin r} (hij : i ≠ j)
    {q q' : (ampCore M r).Q} (hnf : (ampCore M r).isFinal q = false)
    (hng : (ampCore M r).isGate q = false)
    (hact : (ampCore M r).act q = {ampCp M r i M.outT, ampCp M r j M.outT})
    {x : List Bool} {ρ_A : List (ampCore M r).Record}
    {V : Fin r → (M.Config →₀ ℂ)} {cs : Fin r → M.Q}
    (hV_ne : ∀ k, V k ≠ 0)
    (hV_st : ∀ k, ∀ D ∈ (V k).support, D.state = cs k)
    (hbr : (ampCore M r).branch x ρ_A = ampTensor M r q x V)
    {a b : Sym}
    (hscan_i : ∀ D ∈ (V i).support, D.scanned M.outT = a)
    (hscan_j : ∀ D ∈ (V j).support, D.scanned M.outT = b)
    (di dj : Move)
    (hδ : ∀ σ : (ampCore M r).T → Sym,
      σ (ampCp M r i M.outT) = a → σ (ampCp M r j M.outT) = b →
      (ampCore M r).δ q σ =
        (q', σ, ampMoves M r fun t =>
          if t = ampCp M r i M.outT then di else if t = ampCp M r j M.outT then dj else Move.N)) :
    ∃ rec : (ampCore M r).Record,
      (ampCore M r).branch x ρ_A ≠ 0 ∧
      (∀ C ∈ ((ampCore M r).branch x ρ_A).support, C.record = rec) ∧
      (ampCore M r).branch x (ρ_A ++ [rec]) =
        ampTensor M r q' x (fun k =>
          (V k).mapDomain (shiftOutHead M (if k = i then di.toInt else if k = j then dj.toInt else 0))) := by
  let ti : (ampCore M r).T := ampCp M r i M.outT
  let tj : (ampCore M r).T := ampCp M r j M.outT
  have hti_ne_tj : ti ≠ tj := fun h => hij (by
    unfold ti tj ampCp at h; injection h with h1; injection h1 with h2; exact (Prod.mk.inj h2).1)
  let σ₀ : (ampCore M r).T → Sym := fun t =>
    if t = ti then a else if t = tj then b else Sym.blank
  have hall : ∀ C ∈ ((ampCore M r).branch x ρ_A).support,
      C.state = q ∧ (ampCore M r).mask q C.scanned = σ₀ := by
    intro C hC
    rw [hbr, mem_support_ampTensor_iff hV_st] at hC
    rcases hC with ⟨D, hD, rfl⟩
    refine ⟨rfl, ?_⟩
    funext t; unfold Machine.mask; rw [hact]
    change (if t ∈ ({ti, tj} : Finset (ampCore M r).T) then _ else Sym.blank) = _
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases ht1 : t = ti
    · subst ht1; simp only [true_or, ↓reduceIte, σ₀]; exact hscan_i (D i) (hD i)
    · by_cases ht2 : t = tj
      · subst ht2; simp only [or_true, ↓reduceIte, σ₀, ht1]; exact hscan_j (D j) (hD j)
      · simp only [ht1, ht2, or_self, ↓reduceIte, σ₀]
  have hne : (ampCore M r).branch x ρ_A ≠ 0 := by
    have hex : ∀ k : Fin r, ∃ D, D ∈ (V k).support := fun k => Finsupp.support_nonempty_iff.mpr (hV_ne k)
    choose D hD using hex
    intro h0
    have hmem : ampSplice M r q x D ∈ ((ampCore M r).branch x ρ_A).support := by
      rw [hbr, mem_support_ampTensor_iff hV_st]; exact ⟨D, hD, rfl⟩
    rw [h0] at hmem; simp at hmem
  obtain ⟨hrec, hstep⟩ := amp_det_classical_step hnf hng hall
  refine ⟨Machine.Record.cl q σ₀, hne, hrec, ?_⟩
  rw [branch_append_singleton, hstep, hbr]
  let δ : Fin r → ℤ := fun k => if k = i then di.toInt else if k = j then dj.toInt else 0
  rw [← ampTensor_mapDomain_shift q q' x V δ]
  unfold Finsupp.mapDomain Finsupp.sum
  refine Finset.sum_congr rfl fun C_A hC_A => ?_
  have hC_A' : C_A ∈ ((ampCore M r).branch x ρ_A).support := hbr.symm ▸ hC_A
  rcases hall C_A hC_A' with ⟨hCs, hCm⟩
  have hσa : σ₀ ti = a := by simp [σ₀]
  have hσb : σ₀ tj = b := by simp [σ₀, hti_ne_tj.symm]
  have hδC : (ampCore M r).δ C_A.state ((ampCore M r).mask C_A.state C_A.scanned) =
      (q', (ampCore M r).mask C_A.state C_A.scanned, ampMoves M r fun t =>
        if t = ampCp M r i M.outT then di else if t = ampCp M r j M.outT then dj else Move.N) := by
    rw [hCs, hCm]; exact hδ σ₀ hσa hσb
  dsimp only
  congr 1
  rw [classicalNext_eq_of_δ_id hδC]
  apply config_ext
  · rfl
  · intro _ _; rfl
  · intro t
    rcases t with ⟨⟩ | ⟨⟩ | ⟨k, s⟩
    · have h1 : (Sum.inl () : AmpT M r) ≠ ampCp M r i M.outT := by intro h; cases h
      have h2 : (Sum.inl () : AmpT M r) ≠ ampCp M r j M.outT := by intro h; cases h
      simp [ampMoves, h1, h2, Move.toInt]
    · have h1 : (Sum.inr (Sum.inl ()) : AmpT M r) ≠ ampCp M r i M.outT := by intro h; cases h
      have h2 : (Sum.inr (Sum.inl ()) : AmpT M r) ≠ ampCp M r j M.outT := by intro h; cases h
      simp [ampMoves, h1, h2, Move.toInt]
    · dsimp only [ampMoves, δ]
      by_cases hq : M.kind s = TapeKind.qubit
      · rw [if_pos hq]
        have hsne : s ≠ M.outT := fun h => by rw [h, hM.out_kind] at hq; cases hq
        by_cases hcmp : M.companion s = M.outT
        · simp only [hsne, hq, hcmp, false_or, and_self, ↓reduceIte]
          by_cases hki : k = i
          · subst hki; simp [ampCp]
          · by_cases hkj : k = j
            · subst hkj
              simp [hki, ampCp]
            · have hne1 : ampCp M r k M.outT ≠ ampCp M r i M.outT := fun h => hki (by
                unfold ampCp at h; injection h with h1; injection h1 with h2; exact (Prod.mk.inj h2).1)
              have hne2 : ampCp M r k M.outT ≠ ampCp M r j M.outT := fun h => hkj (by
                unfold ampCp at h; injection h with h1; injection h1 with h2; exact (Prod.mk.inj h2).1)
              simp [hki, hkj, hne1, hne2, Move.toInt]
        · have hne1 : ampCp M r k (M.companion s) ≠ ampCp M r i M.outT := fun h => hcmp (by
            unfold ampCp at h; injection h with h1; injection h1 with h2; exact (Prod.mk.inj h2).2)
          have hne2 : ampCp M r k (M.companion s) ≠ ampCp M r j M.outT := fun h => hcmp (by
            unfold ampCp at h; injection h with h1; injection h1 with h2; exact (Prod.mk.inj h2).2)
          simp [hsne, hq, hcmp, hne1, hne2, Move.toInt]
      · rw [if_neg hq]
        by_cases hs : s = M.outT
        · subst hs; simp only [true_or, ↓reduceIte]
          by_cases hki : k = i
          · subst hki; simp [ampCp]
          · by_cases hkj : k = j
            · subst hkj
              simp [hki, ampCp]
            · have hne1 : ampCp M r k M.outT ≠ ampCp M r i M.outT := fun h => hki (by
                unfold ampCp at h; injection h with h1; injection h1 with h2; exact (Prod.mk.inj h2).1)
              have hne2 : ampCp M r k M.outT ≠ ampCp M r j M.outT := fun h => hkj (by
                unfold ampCp at h; injection h with h1; injection h1 with h2; exact (Prod.mk.inj h2).1)
              simp [hki, hkj, hne1, hne2, Move.toInt]
        · have hne1 : ampCp M r k s ≠ ampCp M r i M.outT := fun h => hs (by
            unfold ampCp at h; injection h with h1; injection h1 with h2; exact (Prod.mk.inj h2).2)
          have hne2 : ampCp M r k s ≠ ampCp M r j M.outT := fun h => hs (by
            unfold ampCp at h; injection h with h1; injection h1 with h2; exact (Prod.mk.inj h2).2)
          simp [hs, hq, hne1, hne2, Move.toInt]

lemma outputShaped_sym_at {u : List Bool} {c : ℤ → Sym} (hu : OutputShaped u c) :
    c 0 = Sym.mark ∧
    (∀ z : ℤ, 0 < z → c z ≠ Sym.mark) ∧
    (∀ m : ℕ, m < u.length → c ((m : ℤ) + 1) = Sym.ofBit (u.getD m false) ∧ Sym.isBit (c ((m : ℤ) + 1)) = true) ∧
    (c ((u.length : ℤ) + 1) = Sym.blank ∧ Sym.isBit (c ((u.length : ℤ) + 1)) = false) := by
  refine ⟨hu.1, ?_, ?_, ⟨hu.2.2.1, by rw [hu.2.2.1]; rfl⟩⟩
  · intro z hz
    by_cases h1 : z ≤ (u.length : ℤ)
    · have hm : (z - 1).toNat < u.length := by omega
      have hcast : ((z - 1).toNat : ℤ) + 1 = z := by omega
      have h := hu.2.1 (z - 1).toNat hm
      rw [hcast] at h; rw [h]; cases u.getD _ false <;> decide
    · by_cases h2 : z = (u.length : ℤ) + 1
      · rw [h2, hu.2.2.1]; decide
      · rcases hu.2.2.2.1 z (by omega) with h | h | h <;> rw [h] <;> decide
  · intro m hm
    have h := hu.2.1 m hm
    refine ⟨h, ?_⟩
    rw [h]; cases u.getD m false <;> rfl

lemma mapDomain_shiftOutHead_props (δ : ℤ) {v : M.Config →₀ ℂ}
    (hv_ne : v ≠ 0) {q : M.Q} (hv_st : ∀ D ∈ v.support, D.state = q)
    {c_out : ℤ → Sym} {h_out : ℤ}
    (hv_out : ∀ D ∈ v.support, D.cont M.outT = c_out ∧ D.head M.outT = h_out) :
    v.mapDomain (shiftOutHead M δ) ≠ 0 ∧
    (∀ D ∈ (v.mapDomain (shiftOutHead M δ)).support, D.state = q) ∧
    (∀ D ∈ (v.mapDomain (shiftOutHead M δ)).support, D.cont M.outT = c_out ∧ D.head M.outT = h_out + δ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← sqNorm_ne_zero_iff, sqNorm_mapDomain_shiftOutHead, sqNorm_ne_zero_iff]; exact hv_ne
  · intro D hD
    rcases Finset.mem_image.mp (Finsupp.mapDomain_support hD) with ⟨C, hC, rfl⟩
    exact hv_st C hC
  · intro D hD
    rcases Finset.mem_image.mp (Finsupp.mapDomain_support hD) with ⟨C, hC, rfl⟩
    rcases hv_out C hC with ⟨hc, hh⟩
    exact ⟨hc, by simp [shiftOutHead, hh]⟩

lemma ampCmp_pair_run (hM : RunSafe M) {i j : Fin r} (hij : i ≠ j)
    (cs : Fin r → M.Q) (H : Finset (Fin r)) (cnt : ℕ) (hcnt : cnt + 1 ≤ (r : ℕ))
    (x : List Bool) (s : ℕ) (ρ_A : List (ampCore M r).Record)
    (V : Fin r → (M.Config →₀ ℂ))
    (hV_ne : ∀ k, V k ≠ 0)
    (hV_st : ∀ k, ∀ D ∈ (V k).support, D.state = cs k)
    (hbr : (ampCore M r).branch x ρ_A = ampTensor M r (ampCmp i cs H j cnt true 0) x V)
    {u_i u_j : List Bool} {c_i c_j : ℤ → Sym} {h_i h_j : ℕ}
    (hui_len : u_i.length ≤ s) (huj_len : u_j.length ≤ s)
    (hui : OutputShaped u_i c_i) (huj : OutputShaped u_j c_j)
    (hhi_le : h_i ≤ s) (hhj_le : h_j ≤ s)
    (hVi_out : ∀ D ∈ (V i).support, D.cont M.outT = c_i ∧ D.head M.outT = h_i)
    (hVj_out : ∀ D ∈ (V j).support, D.cont M.outT = c_j ∧ D.head M.outT = h_j) :
    let cnt' := cnt + if u_i = u_j then 1 else 0
    ∃ ρ_cmp : List (ampCore M r).Record,
      ρ_cmp.length ≤ 3 * s + 3 ∧
      (∀ k (hk : k < ρ_cmp.length), (ampCore M r).branch x (ρ_A ++ ρ_cmp.take k) ≠ 0 ∧
        ∀ C ∈ ((ampCore M r).branch x (ρ_A ++ ρ_cmp.take k)).support, C.record = ρ_cmp[k]) ∧
      (ampCore M r).branch x (ρ_A ++ ρ_cmp) =
        ampTensor M r (ampNextCmp i cs H (some j) cnt') x
          (fun k => (V k).mapDomain (shiftOutHead M
            (if k = i then -(h_i : ℤ) else if k = j then -(h_j : ℤ) else 0))) := by
  have hchain : ∀ {ρ₀ ρ₁ ρ₂ : List (ampCore M r).Record},
      (∀ k (hk : k < ρ₁.length), (ampCore M r).branch x (ρ₀ ++ ρ₁.take k) ≠ 0 ∧
        ∀ C ∈ ((ampCore M r).branch x (ρ₀ ++ ρ₁.take k)).support, C.record = ρ₁[k]) →
      (∀ k (hk : k < ρ₂.length), (ampCore M r).branch x ((ρ₀ ++ ρ₁) ++ ρ₂.take k) ≠ 0 ∧
        ∀ C ∈ ((ampCore M r).branch x ((ρ₀ ++ ρ₁) ++ ρ₂.take k)).support, C.record = ρ₂[k]) →
      (∀ k (hk : k < (ρ₁ ++ ρ₂).length), (ampCore M r).branch x (ρ₀ ++ (ρ₁ ++ ρ₂).take k) ≠ 0 ∧
        ∀ C ∈ ((ampCore M r).branch x (ρ₀ ++ (ρ₁ ++ ρ₂).take k)).support, C.record = (ρ₁ ++ ρ₂)[k]) := by
    intro ρ₀ ρ₁ ρ₂ h1 h2 k hk
    by_cases hlt : k < ρ₁.length
    · rw [List.take_append_of_le_length (le_of_lt hlt), List.getElem_append_left hlt]
      exact h1 k hlt
    · have hk2 : k - ρ₁.length < ρ₂.length := by simp at hk; omega
      rw [List.take_append, List.take_of_length_le (by omega), ← List.append_assoc,
          List.getElem_append_right (by omega)]
      exact h2 (k - ρ₁.length) hk2
  have hcnt_min : min cnt r = cnt := Nat.min_eq_left (by omega)
  have hph0_back : ∀ (m : ℕ) (a_i a_j : ℕ) (ha : max a_i a_j = m)
      (ρ₀ : List (ampCore M r).Record) (W : Fin r → (M.Config →₀ ℂ))
      (hW_ne : ∀ k, W k ≠ 0) (hW_st : ∀ k, ∀ D ∈ (W k).support, D.state = cs k)
      (hW_br : (ampCore M r).branch x ρ₀ = ampTensor M r (ampCmp i cs H j cnt true 0) x W)
      (hWi : ∀ D ∈ (W i).support, D.cont M.outT = c_i ∧ D.head M.outT = a_i)
      (hWj : ∀ D ∈ (W j).support, D.cont M.outT = c_j ∧ D.head M.outT = a_j),
      ∃ ρ₁ : List (ampCore M r).Record,
        ρ₁.length = m ∧
        (∀ k (hk : k < ρ₁.length), (ampCore M r).branch x (ρ₀ ++ ρ₁.take k) ≠ 0 ∧
          ∀ C ∈ ((ampCore M r).branch x (ρ₀ ++ ρ₁.take k)).support, C.record = ρ₁[k]) ∧
        (ampCore M r).branch x (ρ₀ ++ ρ₁) =
          ampTensor M r (ampCmp i cs H j cnt true 0) x
            (fun k => (W k).mapDomain (shiftOutHead M
              (if k = i then -(a_i : ℤ) else if k = j then -(a_j : ℤ) else 0))) := by
    intro m
    induction m with
    | zero =>
        intro a_i a_j ha ρ₀ W _ _ hW_br _ _
        have ha0 : a_i = 0 ∧ a_j = 0 := by omega
        refine ⟨[], rfl, fun k hk => absurd hk (Nat.not_lt_zero _), ?_⟩
        simp only [List.append_nil, hW_br]; congr 1; funext k
        have h0 : (if k = i then -(a_i : ℤ) else if k = j then -(a_j : ℤ) else 0) = 0 := by
          rw [ha0.1, ha0.2]; simp
        rw [h0, mapDomain_shiftOutHead_zero]
    | succ m ih =>
        intro a_i a_j ha ρ₀ W hW_ne hW_st hW_br hWi hWj
        let di : Move := if a_i = 0 then Move.N else Move.L
        let dj : Move := if a_j = 0 then Move.N else Move.L
        have hnot_both : ¬(c_i a_i = Sym.mark ∧ c_j a_j = Sym.mark) := by
          rintro ⟨h1, h2⟩
          by_cases hi0 : a_i = 0
          · exact (outputShaped_sym_at huj).2.1 a_j (by omega) h2
          · exact (outputShaped_sym_at hui).2.1 a_i (by omega) h1
        have hci_mark : (c_i a_i ≠ Sym.mark) ↔ a_i ≠ 0 := by
          constructor
          · intro h h0; subst h0; exact h hui.1
          · intro h; exact (outputShaped_sym_at hui).2.1 a_i (by omega)
        have hcj_mark : (c_j a_j ≠ Sym.mark) ↔ a_j ≠ 0 := by
          constructor
          · intro h h0; subst h0; exact h huj.1
          · intro h; exact (outputShaped_sym_at huj).2.1 a_j (by omega)
        obtain ⟨rec, hne0, hrec0, hbr1⟩ := amp_cmp_step_tensor hM hij
          (q := ampCmp i cs H j cnt true 0) (q' := ampCmp i cs H j cnt true 0)
          rfl rfl rfl hW_ne hW_st hW_br
          (a := c_i a_i) (b := c_j a_j)
          (fun D hD => by rcases hWi D hD with ⟨hc, hh⟩; unfold Machine.Config.scanned; rw [hc, hh])
          (fun D hD => by rcases hWj D hD with ⟨hc, hh⟩; unfold Machine.Config.scanned; rw [hc, hh])
          di dj (fun σ hσi hσj => by
            change ampRoutineδ M r (ampCmp i cs H j cnt true 0) σ = _
            unfold ampRoutineδ ampCmp; dsimp only
            rw [if_pos rfl, hσi, hσj, if_neg hnot_both]
            refine Prod.ext (by simp [hcnt_min]) (by
              dsimp only; refine Prod.ext rfl ?_; dsimp only
              congr 1; funext t
              by_cases ht1 : t = ampCp M r i M.outT
              · subst ht1
                have hti_ne_tj : ampCp M r i M.outT ≠ ampCp M r j M.outT := fun h => hij (by
                  unfold ampCp at h; injection h with h1; injection h1 with h2; exact (Prod.mk.inj h2).1)
                simp [di, hci_mark, hti_ne_tj]
              · by_cases ht2 : t = ampCp M r j M.outT
                · subst ht2; simp [ht1, dj, hcj_mark]
                · simp [ht1, ht2]))
        set W1 := fun k => (W k).mapDomain (shiftOutHead M (if k = i then di.toInt else if k = j then dj.toInt else 0))
        have hW1_ne : ∀ k, W1 k ≠ 0 := fun k => by
          rw [← sqNorm_ne_zero_iff, sqNorm_mapDomain_shiftOutHead, sqNorm_ne_zero_iff]; exact hW_ne k
        have hW1_st : ∀ k, ∀ D ∈ (W1 k).support, D.state = cs k := fun k D hD => by
          rcases Finset.mem_image.mp (Finsupp.mapDomain_support hD) with ⟨C, hC, rfl⟩
          exact hW_st k C hC
        have hW1_i : ∀ D ∈ (W1 i).support, D.cont M.outT = c_i ∧ D.head M.outT = ((a_i - 1 : ℕ) : ℤ) := by
          intro D hD
          have hp := (mapDomain_shiftOutHead_props (if i = i then di.toInt else if i = j then dj.toInt else 0)
            (hW_ne i) (hW_st i) hWi).2.2 D hD
          refine ⟨hp.1, ?_⟩
          rw [hp.2, if_pos rfl]; dsimp only [di]; split_ifs with h0
          · subst h0; simp [Move.toInt]
          · simp [Move.toInt]; omega
        have hW1_j : ∀ D ∈ (W1 j).support, D.cont M.outT = c_j ∧ D.head M.outT = ((a_j - 1 : ℕ) : ℤ) := by
          intro D hD
          have hp := (mapDomain_shiftOutHead_props (if j = i then di.toInt else if j = j then dj.toInt else 0)
            (hW_ne j) (hW_st j) hWj).2.2 D hD
          refine ⟨hp.1, ?_⟩
          rw [hp.2, if_neg hij.symm, if_pos rfl]; dsimp only [dj]; split_ifs with h0
          · subst h0; simp [Move.toInt]
          · simp [Move.toInt]; omega
        obtain ⟨ρ_rest, hlen_r, hdet_r, hbr_r⟩ := ih (a_i - 1) (a_j - 1) (by omega)
          (ρ₀ ++ [rec]) W1 hW1_ne hW1_st hbr1 hW1_i hW1_j
        refine ⟨[rec] ++ ρ_rest, by simp [hlen_r], hchain (fun k hk => by
          have hk0 : k = 0 := by simp at hk; omega
          subst hk0; simp only [List.take_zero, List.append_nil, List.getElem_singleton]; exact ⟨hne0, hrec0⟩) hdet_r, ?_⟩
        rw [← List.append_assoc, hbr_r]; congr 1; funext k
        dsimp only [W1]; rw [mapDomain_shiftOutHead_comp]; congr 2
        by_cases hki : k = i
        · subst hki; simp only [↓reduceIte, di]; split_ifs with h0
          · subst h0; simp [Move.toInt]
          · simp [Move.toInt]; omega
        · by_cases hkj : k = j
          · subst hkj; simp only [hki, ↓reduceIte, dj]; split_ifs with h0
            · subst h0; simp [Move.toInt]
            · simp [Move.toInt]; omega
          · simp [hki, hkj]
  obtain ⟨ρ_p0b, hlen_p0b, hdet_p0b, hbr_p0b⟩ := hph0_back (max h_i h_j) h_i h_j rfl ρ_A V hV_ne hV_st hbr hVi_out hVj_out
  set V0 := fun k => (V k).mapDomain (shiftOutHead M (if k = i then -(h_i : ℤ) else if k = j then -(h_j : ℤ) else 0))
  have hV0_ne : ∀ k, V0 k ≠ 0 := fun k => by
    rw [← sqNorm_ne_zero_iff, sqNorm_mapDomain_shiftOutHead, sqNorm_ne_zero_iff]; exact hV_ne k
  have hV0_st : ∀ k, ∀ D ∈ (V0 k).support, D.state = cs k := fun k D hD => by
    rcases Finset.mem_image.mp (Finsupp.mapDomain_support hD) with ⟨C, hC, rfl⟩; exact hV_st k C hC
  have hV0_i : ∀ D ∈ (V0 i).support, D.cont M.outT = c_i ∧ D.head M.outT = 0 := fun D hD => by
    have hp := (mapDomain_shiftOutHead_props _ (hV_ne i) (hV_st i) hVi_out).2.2 D hD
    exact ⟨hp.1, by rw [hp.2, if_pos rfl]; omega⟩
  have hV0_j : ∀ D ∈ (V0 j).support, D.cont M.outT = c_j ∧ D.head M.outT = 0 := fun D hD => by
    have hp := (mapDomain_shiftOutHead_props _ (hV_ne j) (hV_st j) hVj_out).2.2 D hD
    exact ⟨hp.1, by rw [hp.2, if_neg hij.symm, if_pos rfl]; omega⟩
  obtain ⟨rec_01, hne_01, hrec_01, hbr_01⟩ := amp_cmp_step_tensor hM hij
    (q := ampCmp i cs H j cnt true 0) (q' := ampCmp i cs H j cnt true 1)
    rfl rfl rfl hV0_ne hV0_st hbr_p0b
    (a := Sym.mark) (b := Sym.mark)
    (fun D hD => by rcases hV0_i D hD with ⟨hc, hh⟩; unfold Machine.Config.scanned; rw [hc, hh, hui.1])
    (fun D hD => by rcases hV0_j D hD with ⟨hc, hh⟩; unfold Machine.Config.scanned; rw [hc, hh, huj.1])
    Move.R Move.R (fun σ hσi hσj => by
      change ampRoutineδ M r (ampCmp i cs H j cnt true 0) σ = _
      unfold ampRoutineδ ampCmp; dsimp only
      rw [if_pos rfl, hσi, hσj, if_pos ⟨rfl, rfl⟩]
      refine Prod.ext (congrArg (fun c : Fin (r + 1) =>
          (Sum.inr (Sum.inr (Sum.inl (i, cs, H, j, c, true, (1 : Fin 3)))) : AmpQ M r))
          (Fin.ext (by dsimp only; rw [hcnt_min, hcnt_min]))) (by
        dsimp only; refine Prod.ext rfl ?_; dsimp only
        congr 1; funext t
        by_cases h1 : t = ampCp M r i M.outT
        · simp [h1]
        · by_cases h2 : t = ampCp M r j M.outT
          · simp [h2]
          · simp [h1, h2]))
  have hph1_scan : ∀ (m : ℕ) (hm : m ≤ min u_i.length u_j.length)
      (ρ₀ : List (ampCore M r).Record) (ag : Bool) (W : Fin r → (M.Config →₀ ℂ))
      (hW_ne : ∀ k, W k ≠ 0) (hW_st : ∀ k, ∀ D ∈ (W k).support, D.state = cs k)
      (hW_br : (ampCore M r).branch x ρ₀ = ampTensor M r (ampCmp i cs H j cnt ag 1) x W)
      (hWi : ∀ D ∈ (W i).support, D.cont M.outT = c_i ∧ D.head M.outT = ((min u_i.length u_j.length - m : ℕ) : ℤ) + 1)
      (hWj : ∀ D ∈ (W j).support, D.cont M.outT = c_j ∧ D.head M.outT = ((min u_i.length u_j.length - m : ℕ) : ℤ) + 1),
      let ag_end := ag && decide (∀ p, min u_i.length u_j.length - m ≤ p → p < min u_i.length u_j.length →
        u_i.getD p false = u_j.getD p false)
      ∃ ρ₁ : List (ampCore M r).Record,
        ρ₁.length = m ∧
        (∀ k (hk : k < ρ₁.length), (ampCore M r).branch x (ρ₀ ++ ρ₁.take k) ≠ 0 ∧
          ∀ C ∈ ((ampCore M r).branch x (ρ₀ ++ ρ₁.take k)).support, C.record = ρ₁[k]) ∧
        (ampCore M r).branch x (ρ₀ ++ ρ₁) =
          ampTensor M r (ampCmp i cs H j cnt ag_end 1) x
            (fun k => (W k).mapDomain (shiftOutHead M
              (if k = i then (m : ℤ) else if k = j then (m : ℤ) else 0))) := by
    intro m
    induction m with
    | zero =>
        intro hm ρ₀ ag W _ _ hW_br _ _
        refine ⟨[], rfl, fun k hk => absurd hk (Nat.not_lt_zero _), ?_⟩
        have hvac : ∀ p, min u_i.length u_j.length - 0 ≤ p → p < min u_i.length u_j.length →
            u_i.getD p false = u_j.getD p false := fun p h1 h2 => by omega
        have hag : (ag && decide (∀ p, min u_i.length u_j.length - 0 ≤ p → p < min u_i.length u_j.length →
            u_i.getD p false = u_j.getD p false)) = ag := by
          rw [decide_eq_true hvac, Bool.and_true]
        simp only [List.append_nil, hW_br, hag]; congr 1; funext k
        simp only [Nat.cast_zero, ite_self, mapDomain_shiftOutHead_zero]
    | succ m ih =>
        intro hm ρ₀ ag W hW_ne hW_st hW_br hWi hWj
        set idx := min u_i.length u_j.length - (m + 1)
        have hidx_i : idx < u_i.length := by omega
        have hidx_j : idx < u_j.length := by omega
        have hsym_i := (outputShaped_sym_at hui).2.2.1 idx hidx_i
        have hsym_j := (outputShaped_sym_at huj).2.2.1 idx hidx_j
        let ag1 := ag && decide (c_i ((idx : ℤ) + 1) = c_j ((idx : ℤ) + 1))
        obtain ⟨rec, hne0, hrec0, hbr1⟩ := amp_cmp_step_tensor hM hij
          (q := ampCmp i cs H j cnt ag 1) (q' := ampCmp i cs H j cnt ag1 1)
          rfl rfl rfl hW_ne hW_st hW_br
          (a := c_i ((idx : ℤ) + 1)) (b := c_j ((idx : ℤ) + 1))
          (fun D hD => by rcases hWi D hD with ⟨hc, hh⟩; unfold Machine.Config.scanned; rw [hc, hh])
          (fun D hD => by rcases hWj D hD with ⟨hc, hh⟩; unfold Machine.Config.scanned; rw [hc, hh])
          Move.R Move.R (fun σ hσi hσj => by
            change ampRoutineδ M r (ampCmp i cs H j cnt ag 1) σ = _
            unfold ampRoutineδ ampCmp; dsimp only
            rw [if_neg (by decide), if_pos rfl, hσi, hσj, if_pos ⟨hsym_i.2, hsym_j.2⟩]
            refine Prod.ext (congrArg (fun c : Fin (r + 1) =>
                (Sum.inr (Sum.inr (Sum.inl (i, cs, H, j, c, ag1, (1 : Fin 3)))) : AmpQ M r))
                (Fin.ext (by dsimp only; rw [hcnt_min, hcnt_min]))) (by
              dsimp only; refine Prod.ext rfl ?_; dsimp only
              congr 1; funext t
              by_cases h1 : t = ampCp M r i M.outT
              · simp [h1]
              · by_cases h2 : t = ampCp M r j M.outT
                · simp [h2]
                · simp [h1, h2]))
        set W1 := fun k => (W k).mapDomain (shiftOutHead M (if k = i then (1 : ℤ) else if k = j then 1 else 0))
        have hW1_ne : ∀ k, W1 k ≠ 0 := fun k => by
          rw [← sqNorm_ne_zero_iff, sqNorm_mapDomain_shiftOutHead, sqNorm_ne_zero_iff]; exact hW_ne k
        have hW1_st : ∀ k, ∀ D ∈ (W1 k).support, D.state = cs k := fun k D hD => by
          rcases Finset.mem_image.mp (Finsupp.mapDomain_support hD) with ⟨C, hC, rfl⟩; exact hW_st k C hC
        have hW1_i : ∀ D ∈ (W1 i).support, D.cont M.outT = c_i ∧ D.head M.outT = ((min u_i.length u_j.length - m : ℕ) : ℤ) + 1 := fun D hD => by
          have hp := (mapDomain_shiftOutHead_props _ (hW_ne i) (hW_st i) hWi).2.2 D hD
          refine ⟨hp.1, ?_⟩; rw [hp.2, if_pos rfl]; omega
        have hW1_j : ∀ D ∈ (W1 j).support, D.cont M.outT = c_j ∧ D.head M.outT = ((min u_i.length u_j.length - m : ℕ) : ℤ) + 1 := fun D hD => by
          have hp := (mapDomain_shiftOutHead_props _ (hW_ne j) (hW_st j) hWj).2.2 D hD
          refine ⟨hp.1, ?_⟩; rw [hp.2, if_neg hij.symm, if_pos rfl]; omega
        obtain ⟨ρ_rest, hlen_r, hdet_r, hbr_r⟩ := ih (by omega) (ρ₀ ++ [rec]) ag1 W1 hW1_ne hW1_st hbr1 hW1_i hW1_j
        have hbit_eq : (c_i ((idx : ℤ) + 1) = c_j ((idx : ℤ) + 1)) ↔ (u_i.getD idx false = u_j.getD idx false) := by
          rw [hsym_i.1, hsym_j.1]; cases u_i.getD idx false <;> cases u_j.getD idx false <;> simp [Sym.ofBit]
        have hag_eq :
            (ag1 && decide (∀ p, min u_i.length u_j.length - m ≤ p → p < min u_i.length u_j.length →
              u_i.getD p false = u_j.getD p false)) =
            (ag && decide (∀ p, idx ≤ p → p < min u_i.length u_j.length →
              u_i.getD p false = u_j.getD p false)) := by
          dsimp only [ag1]; rw [Bool.and_assoc]; congr 1
          by_cases h1 : u_i.getD idx false = u_j.getD idx false
          · have hc : c_i ((idx : ℤ) + 1) = c_j ((idx : ℤ) + 1) := hbit_eq.mpr h1
            simp only [hc, decide_true, Bool.true_and]
            congr 1; apply propext; constructor
            · intro hall p hp1 hp2
              by_cases hp : p = idx
              · subst hp; exact h1
              · exact hall p (by omega) hp2
            · intro hall p hp1 hp2; exact hall p (by omega) hp2
          · have hc : c_i ((idx : ℤ) + 1) ≠ c_j ((idx : ℤ) + 1) := mt hbit_eq.mp h1
            simp only [hc, decide_false, Bool.false_and]
            symm; rw [decide_eq_false_iff_not]; intro hall; exact h1 (hall idx le_rfl (by omega))
        refine ⟨[rec] ++ ρ_rest, by simp [hlen_r], hchain (fun k hk => by
          have hk0 : k = 0 := by simp at hk; omega
          subst hk0; simp only [List.take_zero, List.append_nil, List.getElem_singleton]; exact ⟨hne0, hrec0⟩) hdet_r, ?_⟩
        rw [← List.append_assoc, hbr_r, hag_eq]; congr 1; funext k
        dsimp only [W1]; rw [mapDomain_shiftOutHead_comp]; congr 2
        by_cases hki : k = i
        · subst hki; simp; omega
        · by_cases hkj : k = j
          · subst hkj; simp [hki]; omega
          · simp [hki, hkj]
  set m := min u_i.length u_j.length
  set V1 := fun k => (V0 k).mapDomain (shiftOutHead M (if k = i then (1 : ℤ) else if k = j then 1 else 0))
  have hV1_ne : ∀ k, V1 k ≠ 0 := fun k => by
    rw [← sqNorm_ne_zero_iff, sqNorm_mapDomain_shiftOutHead, sqNorm_ne_zero_iff]; exact hV0_ne k
  have hV1_st : ∀ k, ∀ D ∈ (V1 k).support, D.state = cs k := fun k D hD => by
    rcases Finset.mem_image.mp (Finsupp.mapDomain_support hD) with ⟨C, hC, rfl⟩; exact hV0_st k C hC
  have hV1_i : ∀ D ∈ (V1 i).support, D.cont M.outT = c_i ∧ D.head M.outT = ((m - m : ℕ) : ℤ) + 1 := fun D hD => by
    have hp := (mapDomain_shiftOutHead_props _ (hV0_ne i) (hV0_st i) hV0_i).2.2 D hD
    exact ⟨hp.1, by rw [hp.2, if_pos rfl]; simp⟩
  have hV1_j : ∀ D ∈ (V1 j).support, D.cont M.outT = c_j ∧ D.head M.outT = ((m - m : ℕ) : ℤ) + 1 := fun D hD => by
    have hp := (mapDomain_shiftOutHead_props _ (hV0_ne j) (hV0_st j) hV0_j).2.2 D hD
    exact ⟨hp.1, by rw [hp.2, if_neg hij.symm, if_pos rfl]; simp⟩
  obtain ⟨ρ_p1s, hlen_p1s, hdet_p1s, hbr_p1s⟩ := hph1_scan m le_rfl ((ρ_A ++ ρ_p0b) ++ [rec_01]) true V1 hV1_ne hV1_st hbr_01 hV1_i hV1_j
  set ag_end := true && decide (∀ p, m - m ≤ p → p < m → u_i.getD p false = u_j.getD p false)
  set V2 := fun k => (V1 k).mapDomain (shiftOutHead M (if k = i then (m : ℤ) else if k = j then (m : ℤ) else 0))
  have hV2_ne : ∀ k, V2 k ≠ 0 := fun k => by
    rw [← sqNorm_ne_zero_iff, sqNorm_mapDomain_shiftOutHead, sqNorm_ne_zero_iff]; exact hV1_ne k
  have hV2_st : ∀ k, ∀ D ∈ (V2 k).support, D.state = cs k := fun k D hD => by
    rcases Finset.mem_image.mp (Finsupp.mapDomain_support hD) with ⟨C, hC, rfl⟩; exact hV1_st k C hC
  have hV2_i : ∀ D ∈ (V2 i).support, D.cont M.outT = c_i ∧ D.head M.outT = (m : ℤ) + 1 := fun D hD => by
    have hp := (mapDomain_shiftOutHead_props _ (hV1_ne i) (hV1_st i) hV1_i).2.2 D hD
    exact ⟨hp.1, by rw [hp.2, if_pos rfl]; simp; ring⟩
  have hV2_j : ∀ D ∈ (V2 j).support, D.cont M.outT = c_j ∧ D.head M.outT = (m : ℤ) + 1 := fun D hD => by
    have hp := (mapDomain_shiftOutHead_props _ (hV1_ne j) (hV1_st j) hV1_j).2.2 D hD
    exact ⟨hp.1, by rw [hp.2, if_neg hij.symm, if_pos rfl]; simp; ring⟩
  have hnot_both_bits : ¬(Sym.isBit (c_i ((m : ℤ) + 1)) = true ∧ Sym.isBit (c_j ((m : ℤ) + 1)) = true) := by
    rintro ⟨h1, h2⟩
    rcases min_choice u_i.length u_j.length with hm_eq | hm_eq
    · have hb := (outputShaped_sym_at hui).2.2.2.2; rw [← hm_eq] at hb; rw [hb] at h1; cases h1
    · have hb := (outputShaped_sym_at huj).2.2.2.2; rw [← hm_eq] at hb; rw [hb] at h2; cases h2
  have heq_iff : (ag_end = true ∧ ¬Sym.isBit (c_i ((m : ℤ) + 1)) = true ∧ ¬Sym.isBit (c_j ((m : ℤ) + 1)) = true) ↔
      u_i = u_j := by
    constructor
    · rintro ⟨hag, hni, hnj⟩
      have hlen_eq : u_i.length = u_j.length := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hm_eq : m = u_i.length := min_eq_left (le_of_lt hlt)
          exact hnj ((outputShaped_sym_at huj).2.2.1 m (hm_eq ▸ hlt)).2
        · have hm_eq : m = u_j.length := min_eq_right (le_of_lt hgt)
          exact hni ((outputShaped_sym_at hui).2.2.1 m (hm_eq ▸ hgt)).2
      apply List.ext_getElem hlen_eq
      intro p hp1 hp2
      have hp : p < m := by omega
      have hget : u_i.getD p false = u_j.getD p false := by
        simp only [ag_end, Bool.true_and, decide_eq_true_eq] at hag
        exact hag p (by omega) hp
      simpa [List.getD_eq_getElem?_getD, hp1, hp2] using hget
    · rintro rfl
      have hm_eq : m = u_i.length := min_self _
      refine ⟨?_, ?_, ?_⟩
      · simp [ag_end]
      · rw [hm_eq, (outputShaped_sym_at hui).2.2.2.2]; decide
      · rw [hm_eq, (outputShaped_sym_at huj).2.2.2.2]; decide
  set cnt' := cnt + if u_i = u_j then 1 else 0
  have hcnt'_min : min cnt' r = cnt' := by
    dsimp only [cnt']; split_ifs <;> omega
  obtain ⟨rec_12, hne_12, hrec_12, hbr_12⟩ := amp_cmp_step_tensor hM hij
    (q := ampCmp i cs H j cnt ag_end 1) (q' := ampCmp i cs H j cnt' ag_end 2)
    rfl rfl rfl hV2_ne hV2_st hbr_p1s
    (a := c_i ((m : ℤ) + 1)) (b := c_j ((m : ℤ) + 1))
    (fun D hD => by rcases hV2_i D hD with ⟨hc, hh⟩; unfold Machine.Config.scanned; rw [hc, hh])
    (fun D hD => by rcases hV2_j D hD with ⟨hc, hh⟩; unfold Machine.Config.scanned; rw [hc, hh])
    Move.L Move.L (fun σ hσi hσj => by
      change ampRoutineδ M r (ampCmp i cs H j cnt ag_end 1) σ = _
      unfold ampRoutineδ ampCmp; dsimp only
      rw [if_neg (by decide), if_pos rfl, hσi, hσj, if_neg hnot_both_bits]
      have hite : (if ag_end = true ∧ ¬Sym.isBit (c_i ((m : ℤ) + 1)) = true ∧ ¬Sym.isBit (c_j ((m : ℤ) + 1)) = true
          then (1 : ℕ) else 0) = (if u_i = u_j then 1 else 0) := by
        by_cases h : u_i = u_j
        · rw [if_pos (heq_iff.mpr h), if_pos h]
        · rw [if_neg (mt heq_iff.mp h), if_neg h]
      have hval : min (min cnt r + if ag_end = true ∧ ¬Sym.isBit (c_i ((m : ℤ) + 1)) = true ∧
          ¬Sym.isBit (c_j ((m : ℤ) + 1)) = true then 1 else 0) r = min cnt' r := by
        rw [hcnt_min, hite]
      refine Prod.ext ?_ (by
        dsimp only; refine Prod.ext rfl ?_; dsimp only
        congr 1; funext t
        by_cases h1 : t = ampCp M r i M.outT
        · simp [h1]
        · by_cases h2 : t = ampCp M r j M.outT
          · simp [h2]
          · simp [h1, h2])
      exact congrArg (fun c : Fin (r + 1) =>
        (Sum.inr (Sum.inr (Sum.inl (i, cs, H, j, c, ag_end, (2 : Fin 3)))) : AmpQ M r)) (Fin.ext hval))
  have hph2_back : ∀ (d : ℕ) (ρ₀ : List (ampCore M r).Record) (W : Fin r → (M.Config →₀ ℂ))
      (hW_ne : ∀ k, W k ≠ 0) (hW_st : ∀ k, ∀ D ∈ (W k).support, D.state = cs k)
      (hW_br : (ampCore M r).branch x ρ₀ = ampTensor M r (ampCmp i cs H j cnt' ag_end 2) x W)
      (hWi : ∀ D ∈ (W i).support, D.cont M.outT = c_i ∧ D.head M.outT = (d : ℤ))
      (hWj : ∀ D ∈ (W j).support, D.cont M.outT = c_j ∧ D.head M.outT = (d : ℤ)),
      ∃ ρ₁ : List (ampCore M r).Record,
        ρ₁.length = d ∧
        (∀ k (hk : k < ρ₁.length), (ampCore M r).branch x (ρ₀ ++ ρ₁.take k) ≠ 0 ∧
          ∀ C ∈ ((ampCore M r).branch x (ρ₀ ++ ρ₁.take k)).support, C.record = ρ₁[k]) ∧
        (ampCore M r).branch x (ρ₀ ++ ρ₁) =
          ampTensor M r (ampCmp i cs H j cnt' ag_end 2) x
            (fun k => (W k).mapDomain (shiftOutHead M
              (if k = i then -(d : ℤ) else if k = j then -(d : ℤ) else 0))) := by
    intro d
    induction d with
    | zero =>
        intro ρ₀ W _ _ hW_br _ _
        refine ⟨[], rfl, fun k hk => absurd hk (Nat.not_lt_zero _), ?_⟩
        simp only [List.append_nil, hW_br]; congr 1; funext k
        simp only [Nat.cast_zero, neg_zero, ite_self, mapDomain_shiftOutHead_zero]
    | succ d ih =>
        intro ρ₀ W hW_ne hW_st hW_br hWi hWj
        have hne_mi : c_i ((d + 1 : ℕ) : ℤ) ≠ Sym.mark := (outputShaped_sym_at hui).2.1 _ (by omega)
        have hne_mj : c_j ((d + 1 : ℕ) : ℤ) ≠ Sym.mark := (outputShaped_sym_at huj).2.1 _ (by omega)
        obtain ⟨rec, hne0, hrec0, hbr1⟩ := amp_cmp_step_tensor hM hij
          (q := ampCmp i cs H j cnt' ag_end 2) (q' := ampCmp i cs H j cnt' ag_end 2)
          rfl rfl rfl hW_ne hW_st hW_br
          (a := c_i ((d + 1 : ℕ) : ℤ)) (b := c_j ((d + 1 : ℕ) : ℤ))
          (fun D hD => by rcases hWi D hD with ⟨hc, hh⟩; unfold Machine.Config.scanned; rw [hc, hh])
          (fun D hD => by rcases hWj D hD with ⟨hc, hh⟩; unfold Machine.Config.scanned; rw [hc, hh])
          Move.L Move.L (fun σ hσi hσj => by
            change ampRoutineδ M r (ampCmp i cs H j cnt' ag_end 2) σ = _
            unfold ampRoutineδ ampCmp; dsimp only
            rw [if_neg (by decide), if_neg (by decide), hσi, hσj, if_neg (fun h => hne_mi h.1)]
            refine Prod.ext (congrArg (fun c : Fin (r + 1) =>
                (Sum.inr (Sum.inr (Sum.inl (i, cs, H, j, c, ag_end, (2 : Fin 3)))) : AmpQ M r))
                (Fin.ext (by dsimp only; rw [hcnt'_min, hcnt'_min]))) (by
              dsimp only; refine Prod.ext rfl ?_; dsimp only
              congr 1; funext t
              by_cases h1 : t = ampCp M r i M.outT
              · simp [h1]; intro h; exact absurd (by exact_mod_cast h) hne_mi
              · by_cases h2 : t = ampCp M r j M.outT
                · simp [h2]; intro _; exact fun h => hne_mj (by exact_mod_cast h)
                · simp [h1, h2]))
        set W1 := fun k => (W k).mapDomain (shiftOutHead M (if k = i then (-1 : ℤ) else if k = j then -1 else 0))
        have hW1_ne : ∀ k, W1 k ≠ 0 := fun k => by
          rw [← sqNorm_ne_zero_iff, sqNorm_mapDomain_shiftOutHead, sqNorm_ne_zero_iff]; exact hW_ne k
        have hW1_st : ∀ k, ∀ D ∈ (W1 k).support, D.state = cs k := fun k D hD => by
          rcases Finset.mem_image.mp (Finsupp.mapDomain_support hD) with ⟨C, hC, rfl⟩; exact hW_st k C hC
        have hW1_i : ∀ D ∈ (W1 i).support, D.cont M.outT = c_i ∧ D.head M.outT = (d : ℤ) := fun D hD => by
          have hp := (mapDomain_shiftOutHead_props _ (hW_ne i) (hW_st i) hWi).2.2 D hD
          exact ⟨hp.1, by rw [hp.2, if_pos rfl]; omega⟩
        have hW1_j : ∀ D ∈ (W1 j).support, D.cont M.outT = c_j ∧ D.head M.outT = (d : ℤ) := fun D hD => by
          have hp := (mapDomain_shiftOutHead_props _ (hW_ne j) (hW_st j) hWj).2.2 D hD
          exact ⟨hp.1, by rw [hp.2, if_neg hij.symm, if_pos rfl]; omega⟩
        obtain ⟨ρ_rest, hlen_r, hdet_r, hbr_r⟩ := ih (ρ₀ ++ [rec]) W1 hW1_ne hW1_st hbr1 hW1_i hW1_j
        refine ⟨[rec] ++ ρ_rest, by simp [hlen_r], hchain (fun k hk => by
          have hk0 : k = 0 := by simp at hk; omega
          subst hk0; simp only [List.take_zero, List.append_nil, List.getElem_singleton]; exact ⟨hne0, hrec0⟩) hdet_r, ?_⟩
        rw [← List.append_assoc, hbr_r]; congr 1; funext k
        dsimp only [W1]; rw [mapDomain_shiftOutHead_comp]; congr 2
        by_cases hki : k = i
        · subst hki; simp only [↓reduceIte]; omega
        · by_cases hkj : k = j
          · subst hkj; simp only [hki, ↓reduceIte]; omega
          · simp [hki, hkj]
  set V3 := fun k => (V2 k).mapDomain (shiftOutHead M (if k = i then (-1 : ℤ) else if k = j then -1 else 0))
  have hV3_ne : ∀ k, V3 k ≠ 0 := fun k => by
    rw [← sqNorm_ne_zero_iff, sqNorm_mapDomain_shiftOutHead, sqNorm_ne_zero_iff]; exact hV2_ne k
  have hV3_st : ∀ k, ∀ D ∈ (V3 k).support, D.state = cs k := fun k D hD => by
    rcases Finset.mem_image.mp (Finsupp.mapDomain_support hD) with ⟨C, hC, rfl⟩; exact hV2_st k C hC
  have hV3_i : ∀ D ∈ (V3 i).support, D.cont M.outT = c_i ∧ D.head M.outT = (m : ℤ) := fun D hD => by
    have hp := (mapDomain_shiftOutHead_props _ (hV2_ne i) (hV2_st i) hV2_i).2.2 D hD
    exact ⟨hp.1, by rw [hp.2, if_pos rfl]; ring⟩
  have hV3_j : ∀ D ∈ (V3 j).support, D.cont M.outT = c_j ∧ D.head M.outT = (m : ℤ) := fun D hD => by
    have hp := (mapDomain_shiftOutHead_props _ (hV2_ne j) (hV2_st j) hV2_j).2.2 D hD
    exact ⟨hp.1, by rw [hp.2, if_neg hij.symm, if_pos rfl]; ring⟩
  obtain ⟨ρ_p2b, hlen_p2b, hdet_p2b, hbr_p2b⟩ := hph2_back m (((ρ_A ++ ρ_p0b) ++ [rec_01]) ++ ρ_p1s ++ [rec_12]) V3 hV3_ne hV3_st hbr_12 hV3_i hV3_j
  set V4 := fun k => (V3 k).mapDomain (shiftOutHead M (if k = i then -(m : ℤ) else if k = j then -(m : ℤ) else 0))
  have hV4_ne : ∀ k, V4 k ≠ 0 := fun k => by
    rw [← sqNorm_ne_zero_iff, sqNorm_mapDomain_shiftOutHead, sqNorm_ne_zero_iff]; exact hV3_ne k
  have hV4_st : ∀ k, ∀ D ∈ (V4 k).support, D.state = cs k := fun k D hD => by
    rcases Finset.mem_image.mp (Finsupp.mapDomain_support hD) with ⟨C, hC, rfl⟩; exact hV3_st k C hC
  have hV4_i : ∀ D ∈ (V4 i).support, D.cont M.outT = c_i ∧ D.head M.outT = 0 := fun D hD => by
    have hp := (mapDomain_shiftOutHead_props _ (hV3_ne i) (hV3_st i) hV3_i).2.2 D hD
    exact ⟨hp.1, by rw [hp.2, if_pos rfl]; omega⟩
  have hV4_j : ∀ D ∈ (V4 j).support, D.cont M.outT = c_j ∧ D.head M.outT = 0 := fun D hD => by
    have hp := (mapDomain_shiftOutHead_props _ (hV3_ne j) (hV3_st j) hV3_j).2.2 D hD
    exact ⟨hp.1, by rw [hp.2, if_neg hij.symm, if_pos rfl]; omega⟩
  obtain ⟨rec_2e, hne_2e, hrec_2e, hbr_2e⟩ := amp_cmp_step_tensor hM hij
    (q := ampCmp i cs H j cnt' ag_end 2) (q' := ampNextCmp i cs H (some j) cnt')
    rfl rfl rfl hV4_ne hV4_st hbr_p2b
    (a := Sym.mark) (b := Sym.mark)
    (fun D hD => by rcases hV4_i D hD with ⟨hc, hh⟩; unfold Machine.Config.scanned; rw [hc, hh, hui.1])
    (fun D hD => by rcases hV4_j D hD with ⟨hc, hh⟩; unfold Machine.Config.scanned; rw [hc, hh, huj.1])
    Move.N Move.N (fun σ hσi hσj => by
      change ampRoutineδ M r (ampCmp i cs H j cnt' ag_end 2) σ = _
      unfold ampRoutineδ ampCmp; dsimp only
      rw [if_neg (by decide), if_neg (by decide), hσi, hσj, if_pos ⟨rfl, rfl⟩]
      refine Prod.ext (by rw [hcnt'_min]) (Prod.ext rfl ?_)
      funext t; rcases t with ⟨⟩ | ⟨⟩ | ⟨k, s⟩ <;> simp [ampMoves])
  let ρ_cmp := ρ_p0b ++ [rec_01] ++ ρ_p1s ++ [rec_12] ++ ρ_p2b ++ [rec_2e]
  have hdet_01 : ∀ k (hk : k < ([rec_01] : List _).length),
      (ampCore M r).branch x ((ρ_A ++ ρ_p0b) ++ [rec_01].take k) ≠ 0 ∧
      ∀ C ∈ ((ampCore M r).branch x ((ρ_A ++ ρ_p0b) ++ [rec_01].take k)).support, C.record = [rec_01][k] :=
    fun k hk => by
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0; simp only [List.take_zero, List.append_nil, List.getElem_singleton]; exact ⟨hne_01, hrec_01⟩
  have hdet_12 : ∀ k (hk : k < ([rec_12] : List _).length),
      (ampCore M r).branch x ((((ρ_A ++ ρ_p0b) ++ [rec_01]) ++ ρ_p1s) ++ [rec_12].take k) ≠ 0 ∧
      ∀ C ∈ ((ampCore M r).branch x ((((ρ_A ++ ρ_p0b) ++ [rec_01]) ++ ρ_p1s) ++ [rec_12].take k)).support, C.record = [rec_12][k] :=
    fun k hk => by
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0; simp only [List.take_zero, List.append_nil, List.getElem_singleton]; exact ⟨hne_12, hrec_12⟩
  have hdet_2e : ∀ k (hk : k < ([rec_2e] : List _).length),
      (ampCore M r).branch x ((((((ρ_A ++ ρ_p0b) ++ [rec_01]) ++ ρ_p1s) ++ [rec_12]) ++ ρ_p2b) ++ [rec_2e].take k) ≠ 0 ∧
      ∀ C ∈ ((ampCore M r).branch x ((((((ρ_A ++ ρ_p0b) ++ [rec_01]) ++ ρ_p1s) ++ [rec_12]) ++ ρ_p2b) ++ [rec_2e].take k)).support, C.record = [rec_2e][k] :=
    fun k hk => by
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0; simp only [List.take_zero, List.append_nil, List.getElem_singleton]; exact ⟨hne_2e, hrec_2e⟩
  have hdet_all : ∀ k (hk : k < ρ_cmp.length), (ampCore M r).branch x (ρ_A ++ ρ_cmp.take k) ≠ 0 ∧
      ∀ C ∈ ((ampCore M r).branch x (ρ_A ++ ρ_cmp.take k)).support, C.record = ρ_cmp[k] := by
    dsimp only [ρ_cmp]
    refine hchain (hchain (hchain (hchain (hchain hdet_p0b hdet_01) ?_) ?_) ?_) ?_
    · simpa [List.append_assoc] using hdet_p1s
    · simpa [List.append_assoc] using hdet_12
    · simpa [List.append_assoc] using hdet_p2b
    · simpa [List.append_assoc] using hdet_2e
  refine ⟨ρ_cmp, ?_, hdet_all, ?_⟩
  · simp only [ρ_cmp, List.length_append, List.length_singleton, hlen_p0b, hlen_p1s, hlen_p2b]
    omega
  · have hbr_fin : ρ_A ++ ρ_cmp = (((((ρ_A ++ ρ_p0b) ++ [rec_01]) ++ ρ_p1s) ++ [rec_12]) ++ ρ_p2b) ++ [rec_2e] := by
      simp [ρ_cmp, List.append_assoc]
    rw [hbr_fin, hbr_2e]; congr 1; funext k
    dsimp only [V4, V3, V2, V1, V0]
    rw [mapDomain_shiftOutHead_comp, mapDomain_shiftOutHead_comp, mapDomain_shiftOutHead_comp,
        mapDomain_shiftOutHead_comp, mapDomain_shiftOutHead_comp]
    congr 2
    by_cases hki : k = i
    · subst hki; simp [Move.toInt]
    · by_cases hkj : k = j
      · subst hkj; simp [hki, Move.toInt]
      · simp [hki, hkj]

lemma ampNextCmp_run (hM : RunSafe M) (i : Fin r) (cs : Fin r → M.Q) (H : Finset (Fin r))
    (x : List Bool) (s : ℕ) (u : Fin r → List Bool) (c_out : Fin r → ℤ → Sym)
    (hu_len : ∀ k ∈ H, (u k).length ≤ s)
    (hu_sh : ∀ k ∈ H, OutputShaped (u k) (c_out k))
    (lo : Option (Fin r)) (cnt : ℕ)
    (hcnt_le : cnt + ((H.erase i).filter fun j => Option.elim lo True (· < j)).card ≤ (r : ℕ))
    (ρ_A : List (ampCore M r).Record) (V : Fin r → (M.Config →₀ ℂ))
    (hV_ne : ∀ k, V k ≠ 0)
    (hV_st : ∀ k, ∀ D ∈ (V k).support, D.state = cs k)
    (hbr : (ampCore M r).branch x ρ_A = ampTensor M r (ampNextCmp i cs H lo cnt) x V)
    (hiH : i ∈ H)
    (hV_out : ∀ k ∈ H, ∃ h_k : ℕ, h_k ≤ s ∧ ∀ D ∈ (V k).support, D.cont M.outT = c_out k ∧ D.head M.outT = h_k) :
    let rest := (H.erase i).filter fun j => Option.elim lo True (· < j)
    let cnt_end := cnt + (rest.filter fun j => u i = u j).card
    ∃ (ρ_all : List (ampCore M r).Record) (V' : Fin r → (M.Config →₀ ℂ)),
      ρ_all.length ≤ rest.card * (3 * s + 3) ∧
      (∀ k (hk : k < ρ_all.length), (ampCore M r).branch x (ρ_A ++ ρ_all.take k) ≠ 0 ∧
        ∀ C ∈ ((ampCore M r).branch x (ρ_A ++ ρ_all.take k)).support, C.record = ρ_all[k]) ∧
      (ampCore M r).branch x (ρ_A ++ ρ_all) = ampTensor M r (ampDecide i cs H cnt_end) x V' ∧
      (∀ k, V' k ≠ 0) ∧
      (∀ k, M.sqNorm (V' k) = M.sqNorm (V k)) ∧
      (∀ k, ∀ D ∈ (V' k).support, D.state = cs k) ∧
      (∀ k ∉ H, V' k = V k) ∧
      (∀ k ∈ H, ∃ h_k : ℕ, h_k ≤ s ∧ ∀ D ∈ (V' k).support, D.cont M.outT = c_out k ∧ D.head M.outT = h_k) := by
  let ampRest : Option (Fin r) → Finset (Fin r) := fun lo =>
    (H.erase i).filter fun j => Option.elim lo True (· < j)
  suffices hgen : ∀ (n : ℕ) (lo : Option (Fin r)) (cnt : ℕ)
      (hcard : (ampRest lo).card = n)
      (hcnt_le : cnt + n ≤ (r : ℕ))
      (ρ_A : List (ampCore M r).Record) (V : Fin r → (M.Config →₀ ℂ))
      (hV_ne : ∀ k, V k ≠ 0)
      (hV_st : ∀ k, ∀ D ∈ (V k).support, D.state = cs k)
      (hbr : (ampCore M r).branch x ρ_A = ampTensor M r (ampNextCmp i cs H lo cnt) x V)
      (hV_out : ∀ k ∈ H, ∃ h_k : ℕ, h_k ≤ s ∧ ∀ D ∈ (V k).support, D.cont M.outT = c_out k ∧ D.head M.outT = h_k),
      let rest := ampRest lo
      let cnt_end := cnt + (rest.filter fun j => u i = u j).card
      ∃ (ρ_all : List (ampCore M r).Record) (V' : Fin r → (M.Config →₀ ℂ)),
        ρ_all.length ≤ n * (3 * s + 3) ∧
        (∀ k (hk : k < ρ_all.length), (ampCore M r).branch x (ρ_A ++ ρ_all.take k) ≠ 0 ∧
          ∀ C ∈ ((ampCore M r).branch x (ρ_A ++ ρ_all.take k)).support, C.record = ρ_all[k]) ∧
        (ampCore M r).branch x (ρ_A ++ ρ_all) = ampTensor M r (ampDecide i cs H cnt_end) x V' ∧
        (∀ k, V' k ≠ 0) ∧
        (∀ k, M.sqNorm (V' k) = M.sqNorm (V k)) ∧
        (∀ k, ∀ D ∈ (V' k).support, D.state = cs k) ∧
        (∀ k ∉ H, V' k = V k) ∧
        (∀ k ∈ H, ∃ h_k : ℕ, h_k ≤ s ∧ ∀ D ∈ (V' k).support, D.cont M.outT = c_out k ∧ D.head M.outT = h_k) by
    exact hgen (ampRest lo).card lo cnt rfl hcnt_le ρ_A V hV_ne hV_st hbr hV_out
  intro n
  induction n with
  | zero =>
      intro lo cnt hcard _ ρ_A V hV_ne hV_st hbr hV_out
      have hrest0 : ampRest lo = ∅ := Finset.card_eq_zero.mp hcard
      have hnext_eq : ampNextCmp i cs H lo cnt = ampDecide i cs H cnt := by
        unfold ampNextCmp; dsimp only
        split_ifs with hne
        · exfalso
          rcases hne with ⟨k, hk⟩
          have hk' : k ∈ ampRest lo := by
            simp only [ampRest, Finset.mem_filter] at hk ⊢
            cases lo <;> simpa using hk
          rw [hrest0] at hk'; exact Finset.notMem_empty k hk'
        · rfl
      refine ⟨[], V, by simp, fun k hk => absurd hk (Nat.not_lt_zero _), ?_, hV_ne,
        fun _ => rfl, hV_st, fun _ _ => rfl, hV_out⟩
      simp only [List.append_nil, hrest0, Finset.filter_empty, Finset.card_empty, Nat.add_zero]
      rw [hbr, hnext_eq]
  | succ n ih =>
      intro lo cnt hcard hcnt_le ρ_A V hV_ne hV_st hbr hV_out
      set rest := ampRest lo
      have hne_rest : rest.Nonempty := Finset.card_pos.mp (by omega)
      set j := rest.min' hne_rest
      have hj_mem : j ∈ rest := Finset.min'_mem rest hne_rest
      have hj_erase : j ∈ H.erase i := (Finset.mem_filter.mp hj_mem).1
      have hij : i ≠ j := (Finset.mem_erase.mp hj_erase).1.symm
      have hjH : j ∈ H := (Finset.mem_erase.mp hj_erase).2
      have hnext_eq : ampNextCmp i cs H lo cnt = ampCmp i cs H j cnt true 0 := by
        unfold ampNextCmp; dsimp only
        split_ifs with hne
        · congr 1
          apply le_antisymm
          · apply Finset.min'_le
            have hm := hj_mem
            simp only [rest, ampRest, Finset.mem_filter] at hm ⊢
            cases lo <;> simpa using hm
          · apply Finset.min'_le
            have hm := Finset.min'_mem _ hne
            simp only [rest, ampRest, Finset.mem_filter] at hm ⊢
            cases lo <;> simpa using hm
        · exfalso; apply hne; refine ⟨j, ?_⟩
          have hm := hj_mem
          simp only [rest, ampRest, Finset.mem_filter] at hm ⊢
          cases lo <;> simpa using hm
      rw [hnext_eq] at hbr
      rcases hV_out i hiH with ⟨h_i, hhi_le, hVi⟩
      rcases hV_out j hjH with ⟨h_j, hhj_le, hVj⟩
      obtain ⟨ρ_cmp, hlen_cmp, hdet_cmp, hbr_cmp⟩ := ampCmp_pair_run hM hij cs H cnt (by omega)
        x s ρ_A V hV_ne hV_st hbr (hu_len i hiH) (hu_len j hjH) (hu_sh i hiH) (hu_sh j hjH)
        hhi_le hhj_le hVi hVj
      set V1 := fun k => (V k).mapDomain (shiftOutHead M
        (if k = i then -(h_i : ℤ) else if k = j then -(h_j : ℤ) else 0))
      have hV1_ne : ∀ k, V1 k ≠ 0 := fun k => by
        rw [← sqNorm_ne_zero_iff, sqNorm_mapDomain_shiftOutHead, sqNorm_ne_zero_iff]; exact hV_ne k
      have hV1_st : ∀ k, ∀ D ∈ (V1 k).support, D.state = cs k := fun k D hD => by
        rcases Finset.mem_image.mp (Finsupp.mapDomain_support hD) with ⟨C, hC, rfl⟩; exact hV_st k C hC
      have hV1_out : ∀ k ∈ H, ∃ h_k : ℕ, h_k ≤ s ∧ ∀ D ∈ (V1 k).support, D.cont M.outT = c_out k ∧ D.head M.outT = h_k := by
        intro k hk
        by_cases hki : k = i
        · subst hki; refine ⟨0, Nat.zero_le s, fun D hD => ?_⟩
          have hp := (mapDomain_shiftOutHead_props _ (hV_ne k) (hV_st k) hVi).2.2 D hD
          exact ⟨hp.1, by rw [hp.2, if_pos rfl]; omega⟩
        · by_cases hkj : k = j
          · refine ⟨0, Nat.zero_le s, fun D hD => ?_⟩
            rw [hkj] at hD ⊢
            have hp := (mapDomain_shiftOutHead_props _ (hV_ne j) (hV_st j) hVj).2.2 D hD
            exact ⟨hp.1, by rw [hp.2, if_neg hij.symm, if_pos rfl]; omega⟩
          · rcases hV_out k hk with ⟨h_k, hhk, hVk⟩
            refine ⟨h_k, hhk, fun D hD => ?_⟩
            have hp := (mapDomain_shiftOutHead_props _ (hV_ne k) (hV_st k) hVk).2.2 D hD
            exact ⟨hp.1, by rw [hp.2, if_neg hki, if_neg hkj]; simp⟩
      set rest' := ampRest (some j)
      have hrest'_eq : rest' = rest.erase j := by
        have hj_lo : Option.elim lo True (· < j) := (Finset.mem_filter.mp hj_mem).2
        ext k; simp only [rest', rest, ampRest, Finset.mem_erase, Finset.mem_filter]
        constructor
        · rintro ⟨hk, hjk⟩
          refine ⟨ne_of_gt hjk, hk, ?_⟩
          cases lo with
          | none => trivial
          | some j₀ => exact lt_trans hj_lo hjk
        · rintro ⟨hkne, hk, hlo⟩
          have hle : j ≤ k := Finset.min'_le rest k (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr hk, hlo⟩)
          exact ⟨hk, lt_of_le_of_ne hle hkne.symm⟩
      have hcard' : rest'.card = n := by
        rw [hrest'_eq, Finset.card_erase_of_mem hj_mem]; omega
      set cnt1 := cnt + if u i = u j then 1 else 0
      obtain ⟨ρ_tail, V', hlen_t, hdet_t, hbr_t, hV'_ne, hV'_norm, hV'_st, hV'_notH, hV'_out⟩ :=
        ih (some j) cnt1 hcard' (by dsimp only [cnt1]; split_ifs <;> omega)
          (ρ_A ++ ρ_cmp) V1 hV1_ne hV1_st hbr_cmp hV1_out
      have hcnt_eq : cnt1 + (rest'.filter fun k => u i = u k).card =
          cnt + (rest.filter fun k => u i = u k).card := by
        have hsplit : rest.filter (fun k => u i = u k) =
            if u i = u j then insert j (rest'.filter fun k => u i = u k)
            else rest'.filter fun k => u i = u k := by
          rw [hrest'_eq]; ext k
          by_cases h : u i = u j
          · rw [if_pos h]; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro ⟨hk, heq⟩
              by_cases hkj : k = j
              · exact Or.inl hkj
              · exact Or.inr ⟨⟨hkj, hk⟩, heq⟩
            · rintro (rfl | ⟨⟨_, hk⟩, heq⟩)
              · exact ⟨hj_mem, h⟩
              · exact ⟨hk, heq⟩
          · rw [if_neg h]; simp only [Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro ⟨hk, heq⟩; exact ⟨⟨fun hkj => h (hkj ▸ heq), hk⟩, heq⟩
            · rintro ⟨⟨_, hk⟩, heq⟩; exact ⟨hk, heq⟩
        have hj_not : j ∉ rest'.filter (fun k => u i = u k) := by
          rw [hrest'_eq]; simp
        dsimp only [cnt1]
        rw [hsplit]
        split_ifs with h
        · rw [Finset.card_insert_of_notMem hj_not]; omega
        · omega
      refine ⟨ρ_cmp ++ ρ_tail, V', ?_, ?_, ?_, hV'_ne, ?_, hV'_st, ?_, hV'_out⟩
      · simp only [List.length_append]
        have : (n + 1) * (3 * s + 3) = (3 * s + 3) + n * (3 * s + 3) := by ring
        omega
      · intro k hk
        by_cases hlt : k < ρ_cmp.length
        · rw [List.take_append_of_le_length (le_of_lt hlt), List.getElem_append_left hlt]
          exact hdet_cmp k hlt
        · have hk2 : k - ρ_cmp.length < ρ_tail.length := by simp at hk; omega
          rw [List.take_append, List.take_of_length_le (by omega), ← List.append_assoc,
              List.getElem_append_right (by omega)]
          exact hdet_t (k - ρ_cmp.length) hk2
      · rw [← List.append_assoc, hbr_t]
        exact congrArg (fun c => ampTensor M r (ampDecide i cs H c) x V') hcnt_eq
      · intro k; rw [hV'_norm k]; exact sqNorm_mapDomain_shiftOutHead _ (V k)
      · intro k hkH
        rw [hV'_notH k hkH]
        have hki : k ≠ i := fun h => hkH (h ▸ hiH)
        have hkj : k ≠ j := fun h => hkH (h ▸ hjH)
        simp only [V1, hki, hkj, ↓reduceIte, mapDomain_shiftOutHead_zero]

/-! ### 3. Copy Phase (`ampCopy i false` → `ampFin`) -/

lemma ampCopy_run (hM : RunSafe M) (hA : GateSafe (ampCore M r)) (i : Fin r)
    (x : List Bool) (s : ℕ) (ρ_A : List (ampCore M r).Record)
    (u_i : List Bool) (c_i : ℤ → Sym) (h_i : ℕ)
    (hu_len : u_i.length ≤ s) (hu_sh : OutputShaped u_i c_i) (hhi_le : h_i ≤ s)
    (hne : (ampCore M r).branch x ρ_A ≠ 0)
    (hinit : ∀ C ∈ ((ampCore M r).branch x ρ_A).support,
      C.state = ampCopy i false ∧
      C.cont (ampCp M r i M.outT) = c_i ∧ C.head (ampCp M r i M.outT) = h_i ∧
      C.cont (ampOut M r) = ampBlankTape ∧ C.head (ampOut M r) = 0) :
    ∃ ρ_cp : List (ampCore M r).Record,
      ρ_cp.length ≤ 2 * s + 2 ∧
      (∀ k (hk : k < ρ_cp.length), (ampCore M r).branch x (ρ_A ++ ρ_cp.take k) ≠ 0 ∧
        ∀ C ∈ ((ampCore M r).branch x (ρ_A ++ ρ_cp.take k)).support, C.record = ρ_cp[k]) ∧
      (ampCore M r).sqNorm ((ampCore M r).branch x (ρ_A ++ ρ_cp)) =
        (ampCore M r).sqNorm ((ampCore M r).branch x ρ_A) ∧
      (ampCore M r).branch x (ρ_A ++ ρ_cp) ≠ 0 ∧
      ∀ C ∈ ((ampCore M r).branch x (ρ_A ++ ρ_cp)).support,
        C.state = ampFin ∧ C.output = u_i := by
  let ti : (ampCore M r).T := ampCp M r i M.outT
  let tout : (ampCore M r).T := ampOut M r
  have hti_ne_out : ti ≠ tout := by intro h; unfold ti tout ampCp ampOut at h; cases h
  have hδ_copy_false_ne : ∀ (σ : AmpT M r → Sym), σ (ampCp M r i M.outT) ≠ Sym.mark →
      ampRoutineδ M r (ampCopy i false) σ =
        (ampCopy i false, σ, ampMoves M r fun t => if t = ampCp M r i M.outT then Move.L else Move.N) := by
    intro σ hσ; unfold ampRoutineδ ampCopy; dsimp only; rw [if_pos rfl, if_neg hσ]
  have hδ_copy_false_mark : ∀ (σ : AmpT M r → Sym), σ (ampCp M r i M.outT) = Sym.mark →
      ampRoutineδ M r (ampCopy i false) σ =
        (ampCopy i true, σ, ampMoves M r fun t => if t = ampCp M r i M.outT ∨ t = ampOut M r then Move.R else Move.N) := by
    intro σ hσ; unfold ampRoutineδ ampCopy; dsimp only; rw [if_pos rfl, if_pos hσ]
  have hδ_copy_true_bit : ∀ (σ : AmpT M r → Sym) (b : Bool), σ (ampCp M r i M.outT) = Sym.ofBit b →
      ampRoutineδ M r (ampCopy i true) σ =
        (ampCopy i true, fun t => if t = ampOut M r then Sym.ofBit b else σ t,
          ampMoves M r fun t => if t = ampCp M r i M.outT ∨ t = ampOut M r then Move.R else Move.N) := by
    intro σ b hσ
    have hb : Sym.isBit (σ (ampCp M r i M.outT)) = true := by rw [hσ]; cases b <;> rfl
    unfold ampRoutineδ ampCopy; dsimp only; rw [if_neg (by decide), if_pos hb, hσ]
  have hδ_copy_true_blank : ∀ (σ : AmpT M r → Sym), σ (ampCp M r i M.outT) = Sym.blank →
      ampRoutineδ M r (ampCopy i true) σ = (ampFin, σ, fun _ => Move.N) := by
    intro σ hσ
    have hnb : ¬(Sym.isBit (σ (ampCp M r i M.outT)) = true) := by rw [hσ]; decide
    unfold ampRoutineδ ampCopy; dsimp only; rw [if_neg (by decide), if_neg hnb]
  have hcp_step : ∀ (ρ : List (ampCore M r).Record) (sc : Bool)
      (a b : Sym) (hbr_ne : (ampCore M r).branch x ρ ≠ 0)
      (hall : ∀ C ∈ ((ampCore M r).branch x ρ).support,
        C.state = ampCopy i sc ∧ C.scanned ti = a ∧ C.scanned tout = b),
      ∃ rec : (ampCore M r).Record,
        (∀ C ∈ ((ampCore M r).branch x ρ).support, C.record = rec) ∧
        (ampCore M r).sqNorm ((ampCore M r).branch x (ρ ++ [rec])) = (ampCore M r).sqNorm ((ampCore M r).branch x ρ) ∧
        (ampCore M r).branch x (ρ ++ [rec]) ≠ 0 ∧
        (ampCore M r).branch x (ρ ++ [rec]) = ((ampCore M r).branch x ρ).mapDomain Machine.Config.classicalNext := by
    intro ρ sc a b hbr_ne hall
    let σ₀ : (ampCore M r).T → Sym := fun t =>
      if t = ti then a else if t = tout then b else Sym.blank
    have hall' : ∀ C ∈ ((ampCore M r).branch x ρ).support,
        C.state = ampCopy i sc ∧ (ampCore M r).mask (ampCopy i sc) C.scanned = σ₀ := by
      intro C hC; rcases hall C hC with ⟨hs, ha, hb⟩
      refine ⟨hs, ?_⟩; funext t; unfold Machine.mask
      change (if t ∈ ({ti, tout} : Finset (ampCore M r).T) then C.scanned t else Sym.blank) = _
      simp only [Finset.mem_insert, Finset.mem_singleton, σ₀]
      by_cases ht1 : t = ti
      · subst ht1; simp [ha]
      · by_cases ht2 : t = tout
        · subst ht2; simp [ht1, hb]
        · simp [ht1, ht2]
    obtain ⟨hrec, hstep⟩ := amp_det_classical_step (q := ampCopy i sc) rfl rfl hall'
    refine ⟨Machine.Record.cl (ampCopy i sc) σ₀, hrec, ?_, ?_, ?_⟩
    · rw [branch_append_singleton, sqNorm_step_proj hA]
      have hproj : (ampCore M r).proj (Machine.Record.cl (ampCopy i sc) σ₀) ((ampCore M r).branch x ρ) =
          (ampCore M r).branch x ρ := by
        ext C; simp only [Machine.proj, Finsupp.filter_apply]
        by_cases hC : C ∈ ((ampCore M r).branch x ρ).support
        · rw [if_pos (hrec C hC)]
        · simp [Finsupp.notMem_support_iff.mp hC]
      rw [hproj]
    · intro h0
      have hnorm : (ampCore M r).sqNorm ((ampCore M r).branch x (ρ ++ [Machine.Record.cl (ampCopy i sc) σ₀])) =
          (ampCore M r).sqNorm ((ampCore M r).branch x ρ) := by
        rw [branch_append_singleton, sqNorm_step_proj hA]
        have hproj : (ampCore M r).proj (Machine.Record.cl (ampCopy i sc) σ₀) ((ampCore M r).branch x ρ) =
            (ampCore M r).branch x ρ := by
          ext C; simp only [Machine.proj, Finsupp.filter_apply]
          by_cases hC : C ∈ ((ampCore M r).branch x ρ).support
          · rw [if_pos (hrec C hC)]
          · simp [Finsupp.notMem_support_iff.mp hC]
        rw [hproj]
      rw [h0, (sqNorm_eq_zero_iff _).mpr rfl] at hnorm
      exact hbr_ne ((sqNorm_eq_zero_iff _).mp hnorm.symm)
    · rw [branch_append_singleton]; exact hstep
  have hchain : ∀ {ρ₀ ρ₁ ρ₂ : List (ampCore M r).Record},
      (∀ k (hk : k < ρ₁.length), (ampCore M r).branch x (ρ₀ ++ ρ₁.take k) ≠ 0 ∧
        ∀ C ∈ ((ampCore M r).branch x (ρ₀ ++ ρ₁.take k)).support, C.record = ρ₁[k]) →
      (∀ k (hk : k < ρ₂.length), (ampCore M r).branch x ((ρ₀ ++ ρ₁) ++ ρ₂.take k) ≠ 0 ∧
        ∀ C ∈ ((ampCore M r).branch x ((ρ₀ ++ ρ₁) ++ ρ₂.take k)).support, C.record = ρ₂[k]) →
      (∀ k (hk : k < (ρ₁ ++ ρ₂).length), (ampCore M r).branch x (ρ₀ ++ (ρ₁ ++ ρ₂).take k) ≠ 0 ∧
        ∀ C ∈ ((ampCore M r).branch x (ρ₀ ++ (ρ₁ ++ ρ₂).take k)).support, C.record = (ρ₁ ++ ρ₂)[k]) := by
    intro ρ₀ ρ₁ ρ₂ h1 h2 k hk
    by_cases hlt : k < ρ₁.length
    · rw [List.take_append_of_le_length (le_of_lt hlt), List.getElem_append_left hlt]
      exact h1 k hlt
    · have hk2 : k - ρ₁.length < ρ₂.length := by simp at hk; omega
      rw [List.take_append, List.take_of_length_le (by omega), ← List.append_assoc,
          List.getElem_append_right (by omega)]
      exact h2 (k - ρ₁.length) hk2
  have hrewind : ∀ (d : ℕ) (ρ₀ : List (ampCore M r).Record)
      (hne0 : (ampCore M r).branch x ρ₀ ≠ 0)
      (hinv : ∀ C ∈ ((ampCore M r).branch x ρ₀).support,
        C.state = ampCopy i false ∧ C.cont ti = c_i ∧ C.head ti = d ∧
        C.cont tout = ampBlankTape ∧ C.head tout = 0),
      ∃ ρ₁ : List (ampCore M r).Record,
        ρ₁.length = d ∧
        (∀ k (hk : k < ρ₁.length), (ampCore M r).branch x (ρ₀ ++ ρ₁.take k) ≠ 0 ∧
          ∀ C ∈ ((ampCore M r).branch x (ρ₀ ++ ρ₁.take k)).support, C.record = ρ₁[k]) ∧
        (ampCore M r).sqNorm ((ampCore M r).branch x (ρ₀ ++ ρ₁)) = (ampCore M r).sqNorm ((ampCore M r).branch x ρ₀) ∧
        (ampCore M r).branch x (ρ₀ ++ ρ₁) ≠ 0 ∧
        ∀ C ∈ ((ampCore M r).branch x (ρ₀ ++ ρ₁)).support,
          C.state = ampCopy i false ∧ C.cont ti = c_i ∧ C.head ti = 0 ∧
          C.cont tout = ampBlankTape ∧ C.head tout = 0 := by
    intro d
    induction d with
    | zero =>
        intro ρ₀ hne0 hinv
        exact ⟨[], rfl, fun k hk => absurd hk (Nat.not_lt_zero _), by simp, by simpa using hne0, by simpa using hinv⟩
    | succ d ih =>
        intro ρ₀ hne0 hinv
        have hne_m : c_i ((d + 1 : ℕ) : ℤ) ≠ Sym.mark := (outputShaped_sym_at hu_sh).2.1 _ (by omega)
        obtain ⟨rec, hrec, hnorm1, hne1, hmap1⟩ := hcp_step ρ₀ false (c_i ((d + 1 : ℕ) : ℤ)) Sym.mark hne0
          (fun C hC => by
            rcases hinv C hC with ⟨hs, hci, hhi, hco, hho⟩
            exact ⟨hs, by unfold Machine.Config.scanned; rw [hci, hhi],
              by unfold Machine.Config.scanned; rw [hco, hho]; rfl⟩)
        have hinv1 : ∀ C ∈ ((ampCore M r).branch x (ρ₀ ++ [rec])).support,
            C.state = ampCopy i false ∧ C.cont ti = c_i ∧ C.head ti = d ∧
            C.cont tout = ampBlankTape ∧ C.head tout = 0 := by
          intro C hC
          rw [hmap1] at hC
          rcases Finset.mem_image.mp (Finsupp.mapDomain_support hC) with ⟨D, hD, rfl⟩
          rcases hinv D hD with ⟨hDs, hDci, hDhi, hDco, hDho⟩
          have hm_ti : ti ∈ (ampCore M r).act D.state := by
            rw [hDs]; exact Finset.mem_insert_self _ _
          have hsc : (ampCore M r).mask D.state D.scanned ti = c_i ((d + 1 : ℕ) : ℤ) := by
            rw [mask_apply_of_mem hm_ti]; unfold Machine.Config.scanned; rw [hDci, hDhi]
          have hδD : (ampCore M r).δ D.state ((ampCore M r).mask D.state D.scanned) =
              ((ampCopy i false : (ampCore M r).Q), (ampCore M r).mask D.state D.scanned,
                ampMoves M r fun t => if t = ampCp M r i M.outT then Move.L else Move.N) := by
            rw [hDs]; exact hδ_copy_false_ne _ (by rw [← hDs]; exact hsc ▸ hne_m)
          rw [classicalNext_eq_of_δ_id hδD]
          refine ⟨rfl, hDci, ?_, hDco, ?_⟩
          · dsimp only; rw [hDhi]
            have hcl : M.kind M.outT = TapeKind.classical := hM.out_kind
            simp [ti, ampCp, ampMoves, hcl, Move.toInt]
          · dsimp only; rw [hDho]
            simp [tout, ampOut, ampCp, ampMoves, Move.toInt]
        obtain ⟨ρ_rest, hlen_r, hdet_r, hnorm_r, hne_r, hinv_r⟩ := ih (ρ₀ ++ [rec]) hne1 hinv1
        refine ⟨[rec] ++ ρ_rest, by simp [hlen_r], hchain (fun k hk => by
          have hk0 : k = 0 := by simp at hk; omega
          subst hk0; simp only [List.take_zero, List.append_nil, List.getElem_singleton]; exact ⟨hne0, hrec⟩) hdet_r,
          by rw [← List.append_assoc, hnorm_r, hnorm1],
          by rw [← List.append_assoc]; exact hne_r,
          by rw [← List.append_assoc]; exact hinv_r⟩
  obtain ⟨ρ_rw, hlen_rw, hdet_rw, hnorm_rw, hne_rw, hinv_rw⟩ := hrewind h_i ρ_A hne hinit
  obtain ⟨rec_st, hrec_st, hnorm_st, hne_st, hmap_st⟩ := hcp_step (ρ_A ++ ρ_rw) false Sym.mark Sym.mark hne_rw
    (fun C hC => by
      rcases hinv_rw C hC with ⟨hs, hci, hhi, hco, hho⟩
      exact ⟨hs, by unfold Machine.Config.scanned; rw [hci, hhi, hu_sh.1],
        by unfold Machine.Config.scanned; rw [hco, hho]; rfl⟩)
  let partOut : ℕ → ℤ → Sym := fun m z =>
    if z = 0 then Sym.mark
    else if 1 ≤ z ∧ z ≤ m then Sym.ofBit (u_i.getD (z - 1).toNat false)
    else Sym.blank
  have hpart0 : partOut 0 = ampBlankTape := by
    funext z; simp only [partOut, ampBlankTape]; split_ifs with h0 h1
    · rfl
    · omega
    · rfl
  have hinv_st : ∀ C ∈ ((ampCore M r).branch x ((ρ_A ++ ρ_rw) ++ [rec_st])).support,
      C.state = ampCopy i true ∧ C.cont ti = c_i ∧ C.head ti = 1 ∧
      C.cont tout = partOut 0 ∧ C.head tout = 1 := by
    intro C hC; rw [hmap_st] at hC
    rcases Finset.mem_image.mp (Finsupp.mapDomain_support hC) with ⟨D, hD, rfl⟩
    rcases hinv_rw D hD with ⟨hDs, hDci, hDhi, hDco, hDho⟩
    have hm_ti : ti ∈ (ampCore M r).act D.state := by
      rw [hDs]; exact Finset.mem_insert_self _ _
    have hsc : (ampCore M r).mask D.state D.scanned ti = Sym.mark := by
      rw [mask_apply_of_mem hm_ti]; unfold Machine.Config.scanned; rw [hDci, hDhi, hu_sh.1]
    have hδD : (ampCore M r).δ D.state ((ampCore M r).mask D.state D.scanned) =
        ((ampCopy i true : (ampCore M r).Q), (ampCore M r).mask D.state D.scanned,
          ampMoves M r fun t => if t = ampCp M r i M.outT ∨ t = ampOut M r then Move.R else Move.N) := by
      rw [hDs]; exact hδ_copy_false_mark _ (by rw [← hDs]; exact hsc)
    rw [classicalNext_eq_of_δ_id hδD]
    refine ⟨rfl, hDci, ?_, hpart0.symm ▸ hDco, ?_⟩
    · dsimp only; rw [hDhi]
      have hcl : M.kind M.outT = TapeKind.classical := hM.out_kind
      simp [ti, ampCp, ampMoves, hcl, Move.toInt]
    · dsimp only; rw [hDho]; simp [tout, ampOut, ampMoves, Move.toInt]
  have hcopy_bits : ∀ (k : ℕ) (hk : k ≤ u_i.length) (ρ₀ : List (ampCore M r).Record)
      (hne0 : (ampCore M r).branch x ρ₀ ≠ 0)
      (hinv : ∀ C ∈ ((ampCore M r).branch x ρ₀).support,
        C.state = ampCopy i true ∧ C.cont ti = c_i ∧ C.head ti = ((u_i.length - k : ℕ) : ℤ) + 1 ∧
        C.cont tout = partOut (u_i.length - k) ∧ C.head tout = ((u_i.length - k : ℕ) : ℤ) + 1),
      ∃ ρ₁ : List (ampCore M r).Record,
        ρ₁.length = k ∧
        (∀ j (hj : j < ρ₁.length), (ampCore M r).branch x (ρ₀ ++ ρ₁.take j) ≠ 0 ∧
          ∀ C ∈ ((ampCore M r).branch x (ρ₀ ++ ρ₁.take j)).support, C.record = ρ₁[j]) ∧
        (ampCore M r).sqNorm ((ampCore M r).branch x (ρ₀ ++ ρ₁)) = (ampCore M r).sqNorm ((ampCore M r).branch x ρ₀) ∧
        (ampCore M r).branch x (ρ₀ ++ ρ₁) ≠ 0 ∧
        ∀ C ∈ ((ampCore M r).branch x (ρ₀ ++ ρ₁)).support,
          C.state = ampCopy i true ∧ C.cont ti = c_i ∧ C.head ti = (u_i.length : ℤ) + 1 ∧
          C.cont tout = stringTape u_i ∧ C.head tout = (u_i.length : ℤ) + 1 := by
    intro k
    induction k with
    | zero =>
        intro _ ρ₀ hne0 hinv
        have hst : partOut u_i.length = stringTape u_i := rfl
        refine ⟨[], rfl, fun j hj => absurd hj (Nat.not_lt_zero _), by simp, by simpa using hne0,
          by simpa [hst] using hinv⟩
    | succ k ih =>
        intro hk ρ₀ hne0 hinv
        set m := u_i.length - (k + 1)
        have hm_lt : m < u_i.length := by omega
        have hsym := (outputShaped_sym_at hu_sh).2.2.1 m hm_lt
        obtain ⟨rec, hrec, hnorm1, hne1, hmap1⟩ := hcp_step ρ₀ true (Sym.ofBit (u_i.getD m false)) Sym.blank hne0
          (fun C hC => by
            rcases hinv C hC with ⟨hs, hci, hhi, hco, hho⟩
            refine ⟨hs, ?_, ?_⟩
            · unfold Machine.Config.scanned; rw [hci, hhi, hsym.1]
            · unfold Machine.Config.scanned; rw [hco, hho]
              simp only [partOut, show ((m : ℤ) + 1) ≠ 0 by omega, ↓reduceIte,
                show ¬(1 ≤ (m : ℤ) + 1 ∧ (m : ℤ) + 1 ≤ m) by omega])
        have hinv1 : ∀ C ∈ ((ampCore M r).branch x (ρ₀ ++ [rec])).support,
            C.state = ampCopy i true ∧ C.cont ti = c_i ∧ C.head ti = ((u_i.length - k : ℕ) : ℤ) + 1 ∧
            C.cont tout = partOut (u_i.length - k) ∧ C.head tout = ((u_i.length - k : ℕ) : ℤ) + 1 := by
          intro C hC; rw [hmap1] at hC
          rcases Finset.mem_image.mp (Finsupp.mapDomain_support hC) with ⟨D, hD, rfl⟩
          rcases hinv D hD with ⟨hDs, hDci, hDhi, hDco, hDho⟩
          have hm_ti : ti ∈ (ampCore M r).act D.state := by rw [hDs]; exact Finset.mem_insert_self _ _
          have hm_out : tout ∈ (ampCore M r).act D.state := by
            rw [hDs]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          have hsc : (ampCore M r).mask D.state D.scanned ti = Sym.ofBit (u_i.getD m false) := by
            rw [mask_apply_of_mem hm_ti]; unfold Machine.Config.scanned; rw [hDci, hDhi, hsym.1]
          have hδD : (ampCore M r).δ D.state ((ampCore M r).mask D.state D.scanned) =
              ((ampCopy i true : (ampCore M r).Q),
                fun t => if t = tout then Sym.ofBit (u_i.getD m false) else (ampCore M r).mask D.state D.scanned t,
                ampMoves M r fun t => if t = ampCp M r i M.outT ∨ t = ampOut M r then Move.R else Move.N) := by
            rw [hDs]; exact hδ_copy_true_bit _ (u_i.getD m false) (by rw [← hDs]; exact hsc)
          have hm1 : u_i.length - k = m + 1 := by omega
          rw [classicalNext_eq_of_δ hδD]
          refine ⟨rfl, ?_, ?_, ?_, ?_⟩
          · dsimp only; rw [if_pos hm_ti, if_neg hti_ne_out, hsc]; funext z
            by_cases hz : z = D.head ti
            · subst hz; rw [Function.update_self, hDhi, hsym.1]
            · rw [Function.update_of_ne hz, hDci]
          · dsimp only; rw [hDhi]
            have hcl : M.kind M.outT = TapeKind.classical := hM.out_kind
            simp [ti, ampCp, ampMoves, hcl, Move.toInt]; omega
          · dsimp only; rw [if_pos hm_out, if_pos rfl, hDho, hm1]; funext z
            by_cases hz : z = (m : ℤ) + 1
            · subst hz; rw [Function.update_self]
              simp only [partOut, show ((m : ℤ) + 1) ≠ 0 by omega, ↓reduceIte,
                show (1 : ℤ) ≤ m + 1 ∧ (m : ℤ) + 1 ≤ ↑(m + 1) by omega, and_self]
              congr 1; simp
            · rw [Function.update_of_ne hz, hDco]
              simp only [partOut]
              by_cases h0 : z = 0
              · simp [h0]
              · have hiff : (1 ≤ z ∧ z ≤ (m : ℤ)) ↔ (1 ≤ z ∧ z ≤ ↑(m + 1)) := by omega
                simp [h0, hiff]
          · dsimp only; rw [hDho]; simp [tout, ampOut, ampMoves, Move.toInt]; omega
        obtain ⟨ρ_rest, hlen_r, hdet_r, hnorm_r, hne_r, hinv_r⟩ := ih (by omega) (ρ₀ ++ [rec]) hne1 hinv1
        refine ⟨[rec] ++ ρ_rest, by simp [hlen_r], hchain (fun j hj => by
          have hj0 : j = 0 := by simp at hj; omega
          subst hj0; simp only [List.take_zero, List.append_nil, List.getElem_singleton]; exact ⟨hne0, hrec⟩) hdet_r,
          by rw [← List.append_assoc, hnorm_r, hnorm1],
          by rw [← List.append_assoc]; exact hne_r,
          by rw [← List.append_assoc]; exact hinv_r⟩
  obtain ⟨ρ_bits, hlen_bits, hdet_bits, hnorm_bits, hne_bits, hinv_bits⟩ :=
    hcopy_bits u_i.length le_rfl ((ρ_A ++ ρ_rw) ++ [rec_st]) hne_st (by simpa using hinv_st)
  obtain ⟨rec_fin, hrec_fin, hnorm_fin, hne_fin, hmap_fin⟩ := hcp_step (((ρ_A ++ ρ_rw) ++ [rec_st]) ++ ρ_bits)
    true Sym.blank Sym.blank hne_bits (fun C hC => by
      rcases hinv_bits C hC with ⟨hs, hci, hhi, hco, hho⟩
      refine ⟨hs, ?_, ?_⟩
      · unfold Machine.Config.scanned; rw [hci, hhi, hu_sh.2.2.1]
      · unfold Machine.Config.scanned; rw [hco, hho]
        simp [stringTape, show ((u_i.length : ℤ) + 1) ≠ 0 by omega])
  have hinv_fin : ∀ C ∈ ((ampCore M r).branch x ((((ρ_A ++ ρ_rw) ++ [rec_st]) ++ ρ_bits) ++ [rec_fin])).support,
      C.state = ampFin ∧ C.output = u_i := by
    intro C hC; rw [hmap_fin] at hC
    rcases Finset.mem_image.mp (Finsupp.mapDomain_support hC) with ⟨D, hD, rfl⟩
    rcases hinv_bits D hD with ⟨hDs, hDci, hDhi, hDco, hDho⟩
    have hm_ti : ti ∈ (ampCore M r).act D.state := by rw [hDs]; exact Finset.mem_insert_self _ _
    have hsc : (ampCore M r).mask D.state D.scanned ti = Sym.blank := by
      rw [mask_apply_of_mem hm_ti]; unfold Machine.Config.scanned; rw [hDci, hDhi, hu_sh.2.2.1]
    have hδD : (ampCore M r).δ D.state ((ampCore M r).mask D.state D.scanned) =
        ((ampFin : (ampCore M r).Q), (ampCore M r).mask D.state D.scanned, fun _ => Move.N) := by
      rw [hDs]; exact hδ_copy_true_blank _ (by rw [← hDs]; exact hsc)
    rw [classicalNext_eq_of_δ_id hδD]
    exact ⟨rfl, config_output_of_stringTape _ u_i hDco⟩
  let ρ_cp := ρ_rw ++ [rec_st] ++ ρ_bits ++ [rec_fin]
  have hdet_st : ∀ k (hk : k < ([rec_st] : List _).length),
      (ampCore M r).branch x ((ρ_A ++ ρ_rw) ++ [rec_st].take k) ≠ 0 ∧
      ∀ C ∈ ((ampCore M r).branch x ((ρ_A ++ ρ_rw) ++ [rec_st].take k)).support, C.record = [rec_st][k] :=
    fun k hk => by
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0; simp only [List.take_zero, List.append_nil, List.getElem_singleton]; exact ⟨hne_rw, hrec_st⟩
  have hdet_fin : ∀ k (hk : k < ([rec_fin] : List _).length),
      (ampCore M r).branch x ((((ρ_A ++ ρ_rw) ++ [rec_st]) ++ ρ_bits) ++ [rec_fin].take k) ≠ 0 ∧
      ∀ C ∈ ((ampCore M r).branch x ((((ρ_A ++ ρ_rw) ++ [rec_st]) ++ ρ_bits) ++ [rec_fin].take k)).support, C.record = [rec_fin][k] :=
    fun k hk => by
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0; simp only [List.take_zero, List.append_nil, List.getElem_singleton]; exact ⟨hne_bits, hrec_fin⟩
  refine ⟨ρ_cp, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [ρ_cp, List.length_append, List.length_singleton, hlen_rw, hlen_bits]; omega
  · dsimp only [ρ_cp]
    refine hchain (hchain (hchain hdet_rw hdet_st) ?_) ?_
    · simpa [List.append_assoc] using hdet_bits
    · simpa [List.append_assoc] using hdet_fin
  · have h : ρ_A ++ ρ_cp = (((ρ_A ++ ρ_rw) ++ [rec_st]) ++ ρ_bits) ++ [rec_fin] := by
      simp [ρ_cp, List.append_assoc]
    rw [h, hnorm_fin, hnorm_bits, hnorm_st, hnorm_rw]
  · have h : ρ_A ++ ρ_cp = (((ρ_A ++ ρ_rw) ++ [rec_st]) ++ ρ_bits) ++ [rec_fin] := by
      simp [ρ_cp, List.append_assoc]
    rw [h]; exact hne_fin
  · have h : ρ_A ++ ρ_cp = (((ρ_A ++ ρ_rw) ++ [rec_st]) ++ ρ_bits) ++ [rec_fin] := by
      simp [ρ_cp, List.append_assoc]
    rw [h]; exact hinv_fin

end Helpers

end QuantumKtSoI_AmpRoutines_Aux

theorem solution :
    (∀ {M : Machine} {r : ℕ+}, RunSafe M → ∀ x : List Bool,
      ∃ ρ_load : List (ampCore M r).Record,
        ρ_load.length = 2 * x.length + 3 ∧
        (∀ j (hj : j < ρ_load.length), (ampCore M r).branch x (ρ_load.take j) ≠ 0 ∧
          ∀ C ∈ ((ampCore M r).branch x (ρ_load.take j)).support, C.record = ρ_load[j]) ∧
        (ampCore M r).branch x ρ_load =
          ampTensor M r (ampRun ⟨0, r.pos⟩ (fun _ => M.init) ∅) x (fun _ => M.branch x [])) ∧
    (∀ {M : Machine} {r : ℕ+}, RunSafe M → ∀ (i : Fin r) (cs : Fin r → M.Q) (H : Finset (Fin r))
        (x : List Bool) (s : ℕ) (u : Fin r → List Bool) (c_out : Fin r → ℤ → Sym),
        (∀ k ∈ H, (u k).length ≤ s) →
        (∀ k ∈ H, OutputShaped (u k) (c_out k)) →
        ∀ (lo : Option (Fin r)) (cnt : ℕ),
        cnt + ((H.erase i).filter fun j => match lo with | none => True | some j₀ => j₀ < j).card ≤ (r : ℕ) →
        ∀ (ρ_A : List (ampCore M r).Record) (V : Fin r → (M.Config →₀ ℂ)),
        (∀ k, V k ≠ 0) →
        (∀ k, ∀ D ∈ (V k).support, D.state = cs k) →
        (ampCore M r).branch x ρ_A = ampTensor M r (ampNextCmp i cs H lo cnt) x V →
        i ∈ H →
        (∀ k ∈ H, ∃ h_k : ℕ, h_k ≤ s ∧ ∀ D ∈ (V k).support, D.cont M.outT = c_out k ∧ D.head M.outT = h_k) →
      let rest := (H.erase i).filter fun j => match lo with | none => True | some j₀ => j₀ < j
      let cnt_end := cnt + (rest.filter fun j => u i = u j).card
      ∃ (ρ_all : List (ampCore M r).Record) (V' : Fin r → (M.Config →₀ ℂ)),
        ρ_all.length ≤ rest.card * (3 * s + 3) ∧
        (∀ k (hk : k < ρ_all.length), (ampCore M r).branch x (ρ_A ++ ρ_all.take k) ≠ 0 ∧
          ∀ C ∈ ((ampCore M r).branch x (ρ_A ++ ρ_all.take k)).support, C.record = ρ_all[k]) ∧
        (ampCore M r).branch x (ρ_A ++ ρ_all) = ampTensor M r (ampDecide i cs H cnt_end) x V' ∧
        (∀ k, V' k ≠ 0) ∧
        (∀ k, M.sqNorm (V' k) = M.sqNorm (V k)) ∧
        (∀ k, ∀ D ∈ (V' k).support, D.state = cs k) ∧
        (∀ k ∉ H, V' k = V k) ∧
        (∀ k ∈ H, ∃ h_k : ℕ, h_k ≤ s ∧ ∀ D ∈ (V' k).support, D.cont M.outT = c_out k ∧ D.head M.outT = h_k)) ∧
    (∀ {M : Machine} {r : ℕ+}, RunSafe M → GateSafe (ampCore M r) → ∀ (i : Fin r)
        (x : List Bool) (s : ℕ) (ρ_A : List (ampCore M r).Record)
        (u_i : List Bool) (c_i : ℤ → Sym) (h_i : ℕ),
        u_i.length ≤ s → OutputShaped u_i c_i → h_i ≤ s →
        (ampCore M r).branch x ρ_A ≠ 0 →
        (∀ C ∈ ((ampCore M r).branch x ρ_A).support,
          C.state = ampCopy i false ∧
          C.cont (ampCp M r i M.outT) = c_i ∧ C.head (ampCp M r i M.outT) = h_i ∧
          C.cont (ampOut M r) = ampBlankTape ∧ C.head (ampOut M r) = 0) →
      ∃ ρ_cp : List (ampCore M r).Record,
        ρ_cp.length ≤ 2 * s + 2 ∧
        (∀ k (hk : k < ρ_cp.length), (ampCore M r).branch x (ρ_A ++ ρ_cp.take k) ≠ 0 ∧
          ∀ C ∈ ((ampCore M r).branch x (ρ_A ++ ρ_cp.take k)).support, C.record = ρ_cp[k]) ∧
        (ampCore M r).sqNorm ((ampCore M r).branch x (ρ_A ++ ρ_cp)) =
          (ampCore M r).sqNorm ((ampCore M r).branch x ρ_A) ∧
        (ampCore M r).branch x (ρ_A ++ ρ_cp) ≠ 0 ∧
        ∀ C ∈ ((ampCore M r).branch x (ρ_A ++ ρ_cp)).support,
          C.state = ampFin ∧ C.output = u_i) :=
  ⟨fun hM x => QuantumKtSoI_AmpRoutines_Aux.amp_load_run hM x,
   fun {M r} hM i cs H x s u c_out hu_len hu_sh lo cnt hcnt_le ρ_A V hV_ne hV_st hbr hiH hV_out => by
     dsimp only
     have hcnt_le' : cnt + ((H.erase i).filter fun j => Option.elim lo True (· < j)).card ≤ (r : ℕ) := by
       convert hcnt_le using 3; ext k; simp only [Finset.mem_filter]; cases lo <;> simp
     obtain ⟨ρ_all, V', h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
       QuantumKtSoI_AmpRoutines_Aux.ampNextCmp_run hM i cs H x s u c_out hu_len hu_sh lo cnt hcnt_le' ρ_A V hV_ne hV_st hbr hiH hV_out
     refine ⟨ρ_all, V', ?_, h2, ?_, h4, h5, h6, h7, h8⟩
     · convert h1 using 3; ext k; simp only [Finset.mem_filter]; cases lo <;> simp
     · rw [h3]
       refine congrArg (fun c : ℕ => ampTensor M r (ampDecide i cs H c : (ampCore M r).Q) x V') ?_
       congr 1; congr 1; congr 1
       ext k; simp only [Finset.mem_filter]; cases lo <;> simp,
   fun hM hA i x s ρ_A u_i c_i h_i hu_len hu_sh hhi_le hne hinit =>
     QuantumKtSoI_AmpRoutines_Aux.ampCopy_run hM hA i x s ρ_A u_i c_i h_i hu_len hu_sh hhi_le hne hinit⟩
