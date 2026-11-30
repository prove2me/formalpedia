-- Prove2me | solution 1 for SetCoverThreshold.SetCover.SCT.buildCNF_gap
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:01:01.014134+00:00
-- url     : https://prove2.me/submissions/a9df1ee0-466e-4415-ac93-0e8ef65aed16

import Definitions.hex_7e.hex_be.Def_SetCoverThreshold_SetCover_SCT_Defs

set_option autoImplicit false

namespace SetCoverThreshold.SetCover.SCT.P_PY2

open CookPvsNP SetCoverThreshold.SetCover SetCoverThreshold.SetCover.SCT

theorem length_eraseDups_le {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (n : ℕ) (l : List α), l.length ≤ n → l.eraseDups.length ≤ l.length := by
  intro n
  induction n with
  | zero => intro l hl; simp at hl; subst hl; simp
  | succ n ih =>
    intro l hl
    cases l with
    | nil => simp
    | cons a as =>
      rw [List.eraseDups_cons]
      simp only [List.length_cons] at hl ⊢
      have h1 := List.length_filter_le (fun b => !b == a) as
      have h2 := ih (as.filter fun b => !b == a) (by omega)
      omega

theorem count_filter_range {α : Type} (p : α → Bool) (d : α) :
    ∀ l : List α, (l.filter p).length =
      ((Finset.range l.length).filter (fun i => p (l.getD i d) = true)).card := by
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [Finset.card_filter, List.length_cons, Finset.sum_range_succ', ← Finset.card_filter]
    simp only [List.getD_cons_succ, List.getD_cons_zero] at *
    rw [← ih, List.filter_cons]
    split_ifs with h1 h2 h2 <;> simp_all

theorem flatMap_range_length {α : Type} (f : ℕ → List α) (b : ℕ) (hf : ∀ j, (f j).length = b) :
    ∀ n, ((List.range n).flatMap f).length = b * n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp [hf, Nat.mul_succ]

theorem getD_flatMap_range {α : Type} (f : ℕ → List α) (b : ℕ) (hf : ∀ j, (f j).length = b)
    (d : α) : ∀ n j e, j < n → e < b →
      ((List.range n).flatMap f).getD (b * j + e) d = (f j).getD e d := by
  intro n
  induction n with
  | zero => intro j e hj; omega
  | succ n ih =>
    intro j e hj he
    rw [List.range_succ, List.flatMap_append]
    rcases Nat.lt_or_ge j n with h | h
    · rw [List.getD_append _ _ _ _ (by rw [flatMap_range_length f b hf]; nlinarith)]
      exact ih j e h he
    · have hjn : j = n := by omega
      subst hjn
      rw [List.getD_append_right _ _ _ _ (by rw [flatMap_range_length f b hf]; omega),
        flatMap_range_length f b hf]
      simp

theorem getD_flatMap_off {α β : Type} (g : β → List α) (dβ : β) (d : α) :
    ∀ (L : List β) (i q : ℕ), i < L.length → q < (g (L.getD i dβ)).length →
      (L.flatMap g).getD (((L.take i).map fun x => (g x).length).sum + q) d =
        (g (L.getD i dβ)).getD q d := by
  intro L
  induction L with
  | nil => intro i q hi; simp at hi
  | cons a L ih =>
    intro i q hi hq
    cases i with
    | zero =>
      simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add, List.flatMap_cons,
        List.getD_cons_zero] at hq ⊢
      exact List.getD_append _ _ _ _ hq
    | succ i =>
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.flatMap_cons,
        List.getD_cons_succ] at hq ⊢
      rw [List.getD_append_right _ _ _ _ (by omega)]
      rw [show (g a).length + ((L.take i).map fun x => (g x).length).sum + q - (g a).length =
        ((L.take i).map fun x => (g x).length).sum + q by omega]
      exact ih i q (by simp at hi; omega) hq


theorem sum_take_le {β : Type} (f : β → ℕ) (L : List β) (i : ℕ) :
    ((L.take i).map f).sum ≤ (L.map f).sum := by
  conv_rhs => rw [← List.take_append_drop i L]
  rw [List.map_append, List.sum_append]; omega

theorem sum_take_succ {β : Type} (f : β → ℕ) (L : List β) (d : β) (i : ℕ) (hi : i < L.length) :
    ((L.take (i + 1)).map f).sum = ((L.take i).map f).sum + f (L.getD i d) := by
  rw [List.take_succ_eq_append_getElem hi, List.getD_eq_getElem _ _ hi, List.map_append,
    List.sum_append]
  simp

/-! ### Construction facts -/

/-- Offset of clause `ci` of the doubled formula. -/
def dOff (F : CNF) (ci : ℕ) : ℕ := (((dblCNF F).take ci).map List.length).sum

theorem occVars_length (F : CNF) : (occVars F).length = ((dblCNF F).map List.length).sum := by
  unfold occVars; rw [List.length_flatMap]; simp

theorem occVars_getD (F : CNF) (ci q : ℕ) (hci : ci < (dblCNF F).length)
    (hq : q < ((dblCNF F).getD ci []).length) :
    (occVars F).getD (dOff F ci + q) 0 = (((dblCNF F).getD ci []).getD q (false, 0)).2 := by
  have h := getD_flatMap_off (fun C : List (Bool × ℕ) => C.map Prod.snd) [] (0 : ℕ) (dblCNF F) ci q
    hci (by simpa using hq)
  simp only [List.length_map] at h
  unfold occVars dOff
  rw [h]
  have := List.getD_map (f := Prod.snd) (l := (dblCNF F).getD ci []) (n := q) (d := ((false, 0) : Bool × ℕ))
  simpa using this

theorem dOff_lt (F : CNF) (ci q : ℕ) (hci : ci < (dblCNF F).length)
    (hq : q < ((dblCNF F).getD ci []).length) : dOff F ci + q < (occVars F).length := by
  rw [occVars_length]
  have h1 := sum_take_succ List.length (dblCNF F) [] ci hci
  have h2 := sum_take_le List.length (dblCNF F) (ci + 1)
  unfold dOff; omega

theorem derived_length (F : CNF) : (derivedCNF F).length = (dblCNF F).length := by
  simp [derivedCNF]

theorem derived_getD (F : CNF) (ci : ℕ) (hci : ci < (dblCNF F).length) :
    (derivedCNF F).getD ci [] = (List.range ((dblCNF F).getD ci []).length).map fun q =>
      ((((dblCNF F).getD ci []).getD q (false, 0)).1, dOff F ci + q) := by
  unfold derivedCNF dOff
  rw [List.getD_eq_getElem _ _ (by simpa using hci)]
  simp

theorem cycle_length (F : CNF) : (cycleCNF F).length = 2 * (occVars F).length := by
  unfold cycleCNF
  exact flatMap_range_length _ 2 (fun j => rfl) _

theorem cycle_getD (F : CNF) (j e : ℕ) (hj : j < (occVars F).length) (he : e < 2) :
    (cycleCNF F).getD (2 * j + e) [] =
      if e = 0 then [(true, j), (false, nextOcc F j)] else [(false, j), (true, nextOcc F j)] := by
  unfold cycleCNF
  rw [getD_flatMap_range _ 2 (fun j => rfl) [] _ j e hj he]
  rcases (show e = 0 ∨ e = 1 by omega) with h | h <;> subst h <;> simp

theorem nextOcc_spec (F : CNF) (j : ℕ) (hj : j < (occVars F).length) :
    nextOcc F j < (occVars F).length ∧ (occVars F).getD (nextOcc F j) 0 = (occVars F).getD j 0 := by
  unfold nextOcc
  dsimp only
  generalize hvs : occVars F = vs at *
  generalize hv : vs.getD j 0 = v
  split
  · rename_i i hi
    rw [List.findIdx?_eq_some_iff_getElem] at hi
    obtain ⟨hlt, hp, -⟩ := hi
    simp only [List.length_drop, List.getElem_drop, beq_iff_eq] at hlt hp
    refine ⟨by omega, ?_⟩
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact hp
  · have hmem : v ∈ vs := by
      rw [← hv, List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
    have hlt := List.idxOf_lt_length_iff.mpr hmem
    refine ⟨hlt, ?_⟩
    rw [List.getD_eq_getElem _ _ hlt, List.getElem_idxOf hlt]

theorem nextOcc_eq (F : CNF) (j j' : ℕ) (hjj : j < j') (hj' : j' < (occVars F).length)
    (heq : (occVars F).getD j' 0 = (occVars F).getD j 0)
    (hbtw : ∀ i, j < i → i < j' → (occVars F).getD i 0 ≠ (occVars F).getD j 0) :
    nextOcc F j = j' := by
  unfold nextOcc
  dsimp only
  generalize hvs : occVars F = vs at *
  generalize hv : vs.getD j 0 = v at *
  have hf : ((vs.drop (j + 1)).findIdx? fun u => u == v) = some (j' - j - 1) := by
    rw [List.findIdx?_eq_some_iff_getElem]
    refine ⟨by simp; omega, ?_, ?_⟩
    · simp only [List.getElem_drop, beq_iff_eq]
      rw [← heq, List.getD_eq_getElem _ _ hj']; congr 1; omega
    · intro i hi
      simp only [List.getElem_drop, beq_iff_eq]
      have := hbtw (j + 1 + i) (by omega) (by omega)
      rw [List.getD_eq_getElem _ _ (by omega)] at this
      exact this
  rw [hf]; simp only; omega

theorem padOff_succ (S : CNF) (s : ℕ) (hs : s < S.length) :
    padOff S (s + 1) = padOff S s + (3 - (S.getD s []).length) := by
  unfold padOff
  exact sum_take_succ (fun C => 3 - C.length) S [] s hs

theorem padOff_mono (S : CNF) (s s' : ℕ) (h : s ≤ s') (hs' : s' ≤ S.length) :
    padOff S s ≤ padOff S s' := by
  induction s' with
  | zero => simp at h; subst h; rfl
  | succ s' ih =>
    rcases Nat.eq_or_lt_of_le h with h | h
    · rw [h]
    · rw [padOff_succ S s' (by omega)]; have := ih (by omega) (by omega); omega

theorem padOff_total (S : CNF) : padOff S S.length = padTotal S := by
  simp [padOff, padTotal]

theorem padOff_slot_lt (S : CNF) (s s' i : ℕ) (hss : s < s') (hs' : s' ≤ S.length)
    (hi : i < 3 - (S.getD s []).length) : padOff S s + i < padOff S s' := by
  have h1 := padOff_succ S s (by omega)
  have h2 := padOff_mono S (s + 1) s' hss hs'
  omega

theorem padded_length (J : ℕ) (S : CNF) : (paddedCNF J S).length = S.length := by
  simp [paddedCNF]

theorem padded_getD (J : ℕ) (S : CNF) (s : ℕ) (hs : s < S.length) :
    (paddedCNF J S).getD s [] = S.getD s [] ++
      (List.range (3 - (S.getD s []).length)).map fun i => (false, J + padOff S s + i) := by
  unfold paddedCNF
  rw [List.getD_eq_getElem _ _ (by simpa using hs)]
  simp

theorem gadget_length (J h : ℕ) : (gadgetCNF J h).length = 4 * h := by
  unfold gadgetCNF; exact flatMap_range_length _ 4 (fun j => rfl) _

theorem gadget_getD (J h q e : ℕ) (hq : q < h) (he : e < 4) :
    (gadgetCNF J h).getD (4 * q + e) [] =
      [(true, J + q), (e % 2 == 0, J + h + 2 * q), (e / 2 == 0, J + h + 2 * q + 1)] := by
  unfold gadgetCNF
  rw [getD_flatMap_range _ 4 (fun j => rfl) [] _ q e hq he]
  rcases (show e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 by omega) with h | h | h | h <;> subst h <;> simp

theorem filler_length_le (J h : ℕ) : (fillerCNF J h).length ≤ h + 14 := by
  unfold fillerCNF
  simp only [List.length_append, List.length_map, List.length_range]
  rw [flatMap_range_length _ 7 (fun e => by simp [e1Block])]
  have : (2 * h) % 3 < 3 := Nat.mod_lt _ (by norm_num)
  omega

theorem padTotal_le (S : CNF) : padTotal S ≤ 3 * S.length := by
  unfold padTotal
  induction S with
  | nil => simp
  | cons C S ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega

theorem norm_clause_len (F : CNF) : ∀ C ∈ normCNF F, C.length ≤ 3 := by
  intro C hC
  simp only [normCNF, List.mem_map] at hC
  obtain ⟨C₀, -, rfl⟩ := hC
  simp

theorem occVars_le (F : CNF) : (occVars F).length ≤ 3 * (dblCNF F).length := by
  rw [occVars_length]
  have : ∀ C ∈ dblCNF F, C.length ≤ 3 := by
    intro C hC; simp only [dblCNF, List.mem_append] at hC
    rcases hC with h | h <;> exact norm_clause_len F C h
  generalize dblCNF F = L at this
  induction L with
  | nil => simp
  | cons C L ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := this C (by simp)
    have h2 := ih (fun C' h' => this C' (by simp [h']))
    omega

theorem dbl_length (F : CNF) : (dblCNF F).length = 2 * (normCNF F).length := by
  simp [dblCNF]; ring

theorem short_length (F : CNF) :
    (shortCNF F).length = (dblCNF F).length + 2 * (occVars F).length := by
  simp [shortCNF, derived_length, cycle_length]

theorem build_eq (F : CNF) (hF : normCNF F ≠ []) :
    buildCNF F = paddedCNF (occVars F).length (shortCNF F) ++
      gadgetCNF (occVars F).length (padTotal (shortCNF F)) ++
      fillerCNF (occVars F).length (padTotal (shortCNF F)) := by
  unfold buildCNF; rw [if_neg hF]

theorem build_length_le (F : CNF) (hF : normCNF F ≠ []) :
    (buildCNF F).length ≤ 240 * (normCNF F).length := by
  have hpos : 0 < (normCNF F).length := List.length_pos_iff.mpr hF
  rw [build_eq F hF]
  simp only [List.length_append, padded_length, gadget_length]
  have h1 := filler_length_le (occVars F).length (padTotal (shortCNF F))
  have h2 := padTotal_le (shortCNF F)
  have h3 := short_length F
  have h4 := occVars_le F
  have h5 := dbl_length F
  omega


/-! ### Satisfiability -/

/-- Extension of an assignment of `F` to the variables of `buildCNF F`. -/
def ext (F : CNF) (τ : ℕ → Bool) (j : ℕ) : Bool :=
  if j < (occVars F).length then τ ((occVars F).getD j 0) else true

theorem mem_getD_of_mem {α : Type} (l : List α) (d : α) (x : α) (h : x ∈ l) :
    ∃ q < l.length, l.getD q d = x := by
  obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp h
  exact ⟨q, hq, List.getD_eq_getElem _ _ hq⟩

theorem getD_mem {α : Type} (l : List α) (d : α) (q : ℕ) (hq : q < l.length) : l.getD q d ∈ l := by
  rw [List.getD_eq_getElem _ _ hq]; exact List.getElem_mem hq

theorem dbl_mem (F : CNF) (C : List (Bool × ℕ)) (h : C ∈ dblCNF F) :
    ∃ C₀ ∈ F, isTaut C₀ = false ∧ C = C₀.eraseDups.take 3 := by
  simp only [dblCNF, List.mem_append, or_self, normCNF, List.mem_map, List.mem_filter] at h
  obtain ⟨C₀, ⟨h1, h2⟩, rfl⟩ := h
  exact ⟨C₀, h1, by simpa using h2, rfl⟩

theorem derived_sat (F : CNF) (h3 : ∀ C ∈ F, C.length ≤ 3) (τ : ℕ → Bool)
    (hτ : ∀ C ∈ F, ∃ ℓ ∈ C, τ ℓ.2 = ℓ.1) : ∀ C ∈ derivedCNF F, ∃ ℓ ∈ C, ext F τ ℓ.2 = ℓ.1 := by
  intro C hC
  obtain ⟨ci, hci, rfl⟩ := mem_getD_of_mem _ [] C hC
  rw [derived_length] at hci
  rw [derived_getD F ci hci]
  obtain ⟨C₀, hC₀, -, hEq⟩ := dbl_mem F _ (getD_mem _ [] ci hci)
  obtain ⟨ℓ, hℓ, hτℓ⟩ := hτ C₀ hC₀
  have hℓ' : ℓ ∈ (dblCNF F).getD ci [] := by
    have h1 := length_eraseDups_le C₀.length C₀ le_rfl
    have h2 := h3 C₀ hC₀
    rw [hEq, List.take_of_length_le (by omega)]
    exact List.mem_eraseDups.mpr hℓ
  obtain ⟨q, hq, hqℓ⟩ := mem_getD_of_mem _ (false, 0) ℓ hℓ'
  refine ⟨(ℓ.1, dOff F ci + q), List.mem_map.mpr ⟨q, List.mem_range.mpr hq, by rw [hqℓ]⟩, ?_⟩
  simp only [ext, if_pos (dOff_lt F ci q hci hq), occVars_getD F ci q hci hq, hqℓ]
  exact hτℓ

theorem cycle_sat (F : CNF) (τ : ℕ → Bool) : ∀ C ∈ cycleCNF F, ∃ ℓ ∈ C, ext F τ ℓ.2 = ℓ.1 := by
  intro C hC
  simp only [cycleCNF, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at hC
  obtain ⟨j, hj, hC⟩ := hC
  obtain ⟨hn, hv⟩ := nextOcc_spec F j hj
  have he : ext F τ (nextOcc F j) = ext F τ j := by simp only [ext, if_pos hn, if_pos hj, hv]
  rcases hC with rfl | rfl
  · cases h : ext F τ j
    · exact ⟨(false, nextOcc F j), by simp, show ext F τ (nextOcc F j) = false by rw [he, h]⟩
    · exact ⟨(true, j), by simp, h⟩
  · cases h : ext F τ j
    · exact ⟨(false, j), by simp, h⟩
    · exact ⟨(true, nextOcc F j), by simp, show ext F τ (nextOcc F j) = true by rw [he, h]⟩

theorem pos_sat (F : CNF) (τ : ℕ → Bool) (C : List (Bool × ℕ))
    (h : ∃ ℓ ∈ C, ℓ.1 = true ∧ (occVars F).length ≤ ℓ.2) : ∃ ℓ ∈ C, ext F τ ℓ.2 = ℓ.1 := by
  obtain ⟨ℓ, hℓ, h1, h2⟩ := h
  exact ⟨ℓ, hℓ, by simp only [ext, if_neg (show ¬ ℓ.2 < (occVars F).length by omega), h1]⟩

theorem gadget_pos (J h : ℕ) : ∀ C ∈ gadgetCNF J h, ∃ ℓ ∈ C, ℓ.1 = true ∧ J ≤ ℓ.2 := by
  intro C hC
  simp only [gadgetCNF, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at hC
  obtain ⟨q, -, hC⟩ := hC
  refine ⟨(true, J + q), ?_, rfl, by simp⟩
  rcases hC with rfl | rfl | rfl | rfl <;> simp

theorem filler_pos (J h : ℕ) : ∀ C ∈ fillerCNF J h, ∃ ℓ ∈ C, ℓ.1 = true ∧ J ≤ ℓ.2 := by
  intro C hC
  simp only [fillerCNF, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map, e1Block,
    List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with ⟨e, -, hC⟩ | ⟨u, -, rfl⟩
  · rcases hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨_, by simp only [List.mem_cons]; exact Or.inl rfl, rfl, by dsimp only; omega⟩
  · exact ⟨_, by simp only [List.mem_cons]; exact Or.inl rfl, rfl, by dsimp only; omega⟩

theorem short_sat (F : CNF) (h3 : ∀ C ∈ F, C.length ≤ 3) (τ : ℕ → Bool)
    (hτ : ∀ C ∈ F, ∃ ℓ ∈ C, τ ℓ.2 = ℓ.1) : ∀ C ∈ shortCNF F, ∃ ℓ ∈ C, ext F τ ℓ.2 = ℓ.1 := by
  intro C hC
  rw [shortCNF, List.mem_append] at hC
  rcases hC with hC | hC
  · exact derived_sat F h3 τ hτ C hC
  · exact cycle_sat F τ C hC


/-! ### Gap: preliminaries -/

def satB (τ : ℕ → Bool) (C : List (Bool × ℕ)) : Bool := decide (∃ ℓ ∈ C, τ ℓ.2 = ℓ.1)

theorem satB_true {τ : ℕ → Bool} {C : List (Bool × ℕ)} : satB τ C = true ↔ ∃ ℓ ∈ C, τ ℓ.2 = ℓ.1 := by
  simp [satB]

theorem satB_false {τ : ℕ → Bool} {C : List (Bool × ℕ)} :
    satB τ C = false ↔ ¬ ∃ ℓ ∈ C, τ ℓ.2 = ℓ.1 := by
  simp [satB]

theorem len_split {α : Type} (p : α → Bool) (l : List α) :
    l.length = (l.filter p).length + (l.filter (fun a => !p a)).length := by
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter,
    List.length_eq_countP_add_countP p]
  congr 1
  apply List.countP_congr; intro x _; simp

theorem filt_card (τ : ℕ → Bool) (l : CNF) : (l.filter (fun C => !satB τ C)).length =
    ((Finset.range l.length).filter (fun i => satB τ (l.getD i []) = false)).card := by
  rw [count_filter_range (fun C => !satB τ C) [] l]
  congr 1; apply Finset.filter_congr; intro i _; simp

theorem taut_sat (τ : ℕ → Bool) (C : List (Bool × ℕ)) (h : isTaut C = true) : satB τ C = true := by
  unfold isTaut at h
  rw [List.any_eq_true] at h
  obtain ⟨l, hl, h⟩ := h
  rw [List.any_eq_true] at h
  obtain ⟨l', hl', h⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
  rw [satB_true]
  by_cases hτ : τ l.2 = l.1
  · exact ⟨l, hl, hτ⟩
  · refine ⟨l', hl', ?_⟩
    rw [h.1]
    cases h1 : τ l.2 <;> cases h2 : l.1 <;> cases h3 : l'.1 <;> simp_all

theorem mem_nf {C : List (Bool × ℕ)} {ℓ : Bool × ℕ} (h : ℓ ∈ C.eraseDups.take 3) : ℓ ∈ C :=
  List.mem_eraseDups.mp (List.mem_of_mem_take h)

theorem norm_viol_ge (F : CNF) (τ : ℕ → Bool) :
    (F.filter (fun C => !satB τ C)).length ≤ ((normCNF F).filter (fun C => !satB τ C)).length := by
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter, normCNF, List.countP_map,
    List.countP_filter]
  apply List.countP_mono_left
  intro C _ h
  have hnt : isTaut C = false := by
    cases ht : isTaut C
    · rfl
    · have := taut_sat τ C ht; simp_all
  simp only [Function.comp, hnt, Bool.not_false, Bool.and_true, Bool.not_eq_true',
    satB_false] at h ⊢
  intro ⟨ℓ, hℓ, hτ⟩
  exact h ⟨ℓ, mem_nf hℓ, hτ⟩

theorem norm_occ_le (F : CNF) (v : ℕ) :
    ((normCNF F).filter (fun C => decide (∃ ℓ ∈ C, ℓ.2 = v))).length ≤
      (F.filter (fun C => decide (∃ ℓ ∈ C, ℓ.2 = v))).length := by
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter, normCNF, List.countP_map,
    List.countP_filter]
  apply List.countP_mono_left
  intro C _ h
  simp only [Function.comp, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  obtain ⟨⟨ℓ, hℓ, hv⟩, -⟩ := h
  exact ⟨ℓ, mem_nf hℓ, hv⟩

theorem norm_length_le (F : CNF) : (normCNF F).length ≤ F.length := by
  simp only [normCNF, List.length_map]; exact List.length_filter_le _ _

/-! ### Gap: cycle argument -/

theorem idxOf_le (vs : List ℕ) (v j : ℕ) (hj : j < vs.length) (h : vs.getD j 0 = v) :
    vs.idxOf v ≤ j := by
  by_contra hc
  have hlt : j < List.findIdx (fun x => x == v) vs := by
    show j < vs.idxOf v; omega
  have := List.not_of_lt_findIdx hlt
  rw [List.getD_eq_getElem _ _ hj] at h
  simp [h] at this

theorem cycle_break (F : CNF) (τ' : ℕ → Bool) (j0 : ℕ) (hj0 : j0 < (occVars F).length)
    (hne : τ' j0 ≠ τ' ((occVars F).idxOf ((occVars F).getD j0 0))) :
    ∃ j, j < (occVars F).length ∧ (occVars F).getD j 0 = (occVars F).getD j0 0 ∧
      τ' j ≠ τ' (nextOcc F j) := by
  by_contra H
  simp only [not_exists, not_and, not_not] at H
  have hmem : (occVars F).getD j0 0 ∈ occVars F := getD_mem _ 0 j0 hj0
  have hi0 := List.idxOf_lt_length_iff.mpr hmem
  have hvi0 : (occVars F).getD ((occVars F).idxOf ((occVars F).getD j0 0)) 0 =
      (occVars F).getD j0 0 := by
    rw [List.getD_eq_getElem _ _ hi0, List.getElem_idxOf hi0]
  have key : ∀ n, ∀ j, j ≤ n → j < (occVars F).length →
      (occVars F).getD j 0 = (occVars F).getD j0 0 →
      τ' j = τ' ((occVars F).idxOf ((occVars F).getD j0 0)) := by
    intro n
    induction n with
    | zero =>
      intro j hj hjl hjv
      have := idxOf_le _ _ j hjl hjv
      have h0 : j = 0 := by omega
      subst h0
      rw [show (occVars F).idxOf ((occVars F).getD j0 0) = 0 by omega]
    | succ n ih =>
      intro j hj hjl hjv
      rcases Nat.lt_or_ge j (n + 1) with h | h
      · exact ih j (by omega) hjl hjv
      · have hij := idxOf_le _ _ j hjl hjv
        rcases Nat.eq_or_lt_of_le hij with h' | h'
        · rw [h']
        · have hp1 := Nat.findGreatest_spec (P := fun k => (occVars F).getD k 0 = (occVars F).getD j0 0)
            (n := j - 1) (show (occVars F).idxOf ((occVars F).getD j0 0) ≤ j - 1 by omega) hvi0
          have hp2 := Nat.le_findGreatest (P := fun k => (occVars F).getD k 0 = (occVars F).getD j0 0)
            (n := j - 1) (show (occVars F).idxOf ((occVars F).getD j0 0) ≤ j - 1 by omega) hvi0
          have hp3 := Nat.findGreatest_le (P := fun k => (occVars F).getD k 0 = (occVars F).getD j0 0)
            (j - 1)
          have hp4 : ∀ k, Nat.findGreatest (fun k => (occVars F).getD k 0 = (occVars F).getD j0 0)
              (j - 1) < k → k ≤ j - 1 → ¬ (occVars F).getD k 0 = (occVars F).getD j0 0 :=
            fun k h1 h2 => Nat.findGreatest_is_greatest
              (P := fun k => (occVars F).getD k 0 = (occVars F).getD j0 0) h1 h2
          generalize Nat.findGreatest (fun k => (occVars F).getD k 0 = (occVars F).getD j0 0) (j - 1)
            = p at hp1 hp2 hp3 hp4
          have hbtw : ∀ k, p < k → k < j → (occVars F).getD k 0 ≠ (occVars F).getD p 0 := by
            intro k hk1 hk2; rw [hp1]; exact hp4 k hk1 (by omega)
          have hnext : nextOcc F p = j := nextOcc_eq F p j (by omega) hjl (by rw [hjv, hp1]) hbtw
          have hpj := H p (by omega) hp1
          rw [hnext] at hpj
          rw [← hpj]; exact ih p (by omega) (by omega) hp1
  exact hne (key j0 j0 le_rfl hj0 rfl)


/-! ### Gap: charging violated clauses of the normalized formula to violated short clauses -/

theorem short_getD_lt (F : CNF) (s : ℕ) (hs : s < (dblCNF F).length) :
    (shortCNF F).getD s [] = (derivedCNF F).getD s [] := by
  unfold shortCNF; exact List.getD_append _ _ _ _ (by rw [derived_length]; exact hs)

theorem short_getD_cycle (F : CNF) (j e : ℕ) (hj : j < (occVars F).length) (he : e < 2) :
    (shortCNF F).getD ((dblCNF F).length + (2 * j + e)) [] =
      if e = 0 then [(true, j), (false, nextOcc F j)] else [(false, j), (true, nextOcc F j)] := by
  unfold shortCNF
  rw [List.getD_append_right _ _ _ _ (by rw [derived_length]; omega), derived_length,
    Nat.add_sub_cancel_left]
  exact cycle_getD F j e hj he

theorem dbl_getD_lt (F : CNF) (ci : ℕ) (hci : ci < (normCNF F).length) :
    (dblCNF F).getD ci [] = (normCNF F).getD ci [] := by
  unfold dblCNF; exact List.getD_append _ _ _ _ hci

def PJ (F : CNF) (τ' : ℕ → Bool) (ci j : ℕ) : Prop :=
  j < (occVars F).length ∧ (∃ ℓ ∈ (normCNF F).getD ci [], ℓ.2 = (occVars F).getD j 0) ∧
    τ' j ≠ τ' (nextOcc F j)

def bit (a : Bool) : ℕ := if a then 1 else 0

theorem bit_lt (a : Bool) : bit a < 2 := by cases a <;> decide

open Classical in
noncomputable def chg (F : CNF) (τ' : ℕ → Bool) (ci : ℕ) : ℕ :=
  if satB τ' ((shortCNF F).getD ci []) = false then ci else
  if h : ∃ j, PJ F τ' ci j then
    (dblCNF F).length + (2 * Classical.choose h + bit (τ' (Classical.choose h)))
  else 0

def tauOf (F : CNF) (τ' : ℕ → Bool) (v : ℕ) : Bool := τ' ((occVars F).idxOf v)

theorem chg_exists (F : CNF) (τ' : ℕ → Bool) (ci : ℕ) (hci : ci < (normCNF F).length)
    (hv : satB (tauOf F τ') ((normCNF F).getD ci []) = false)
    (hs : satB τ' ((shortCNF F).getD ci []) = true) : ∃ j, PJ F τ' ci j := by
  have hci2 : ci < (dblCNF F).length := by rw [dbl_length]; omega
  rw [short_getD_lt F ci hci2, derived_getD F ci hci2, satB_true] at hs
  obtain ⟨ℓ, hℓ, hτℓ⟩ := hs
  rw [List.mem_map] at hℓ
  obtain ⟨q, hq, rfl⟩ := hℓ
  rw [List.mem_range] at hq
  have hlit : ((dblCNF F).getD ci []).getD q (false, 0) ∈ (normCNF F).getD ci [] := by
    rw [← dbl_getD_lt F ci hci]; exact getD_mem _ _ q hq
  have hj0 := dOff_lt F ci q hci2 hq
  have hvj0 := occVars_getD F ci q hci2 hq
  rw [satB_false] at hv
  have hne : τ' (dOff F ci + q) ≠ τ' ((occVars F).idxOf ((occVars F).getD (dOff F ci + q) 0)) := by
    rw [hvj0]
    intro heq
    exact hv ⟨_, hlit, by simp only [tauOf]; rw [← heq]; exact hτℓ⟩
  obtain ⟨j, hj, hjv, hjne⟩ := cycle_break F τ' _ hj0 hne
  exact ⟨j, hj, ⟨_, hlit, by rw [hjv, hvj0]⟩, hjne⟩

theorem chg_mem (F : CNF) (τ' : ℕ → Bool) (ci : ℕ) (hci : ci < (normCNF F).length)
    (hv : satB (tauOf F τ') ((normCNF F).getD ci []) = false) :
    chg F τ' ci < (shortCNF F).length ∧ satB τ' ((shortCNF F).getD (chg F τ' ci) []) = false := by
  have hci2 : ci < (dblCNF F).length := by rw [dbl_length]; omega
  unfold chg
  by_cases hb : satB τ' ((shortCNF F).getD ci []) = false
  · rw [if_pos hb]; exact ⟨by rw [short_length]; omega, hb⟩
  · rw [if_neg hb]
    have hex := chg_exists F τ' ci hci hv (by simpa using hb)
    rw [dif_pos hex]
    obtain ⟨hj, -, hne⟩ : PJ F τ' ci (Classical.choose hex) := Classical.choose_spec hex
    generalize Classical.choose hex = j at hj hne ⊢
    have hb2 := bit_lt (τ' j)
    refine ⟨by rw [short_length]; omega, ?_⟩
    rw [short_getD_cycle F j _ hj hb2]
    have hn : τ' (nextOcc F j) = !(τ' j) := by
      cases h1 : τ' j <;> cases h2 : τ' (nextOcc F j) <;> simp_all
    rw [satB_false]
    cases h1 : τ' j <;> simp [bit, h1, hn]

theorem chg_ge (F : CNF) (τ' : ℕ → Bool) (ci : ℕ) (hci : ci < (normCNF F).length)
    (hv : satB (tauOf F τ') ((normCNF F).getD ci []) = false)
    (hb : ¬ satB τ' ((shortCNF F).getD ci []) = false) :
    ∃ j, PJ F τ' ci j ∧ chg F τ' ci = (dblCNF F).length + (2 * j + bit (τ' j)) := by
  have hex := chg_exists F τ' ci hci hv (by simpa using hb)
  refine ⟨Classical.choose hex, Classical.choose_spec hex, ?_⟩
  unfold chg
  rw [if_neg hb, dif_pos hex]

theorem chg_fiber (F : CNF) (τ' : ℕ → Bool) (B : ℕ)
    (hB : ∀ v, ((normCNF F).filter (fun C => decide (∃ ℓ ∈ C, ℓ.2 = v))).length ≤ B) (t : ℕ) :
    (((Finset.range (normCNF F).length).filter
      (fun ci => satB (tauOf F τ') ((normCNF F).getD ci []) = false)).filter
        (fun ci => chg F τ' ci = t)).card ≤ B + 1 := by
  have hdl := dbl_length F
  rcases Nat.lt_or_ge t (dblCNF F).length with ht | ht
  · have hsub : (((Finset.range (normCNF F).length).filter
        (fun ci => satB (tauOf F τ') ((normCNF F).getD ci []) = false)).filter
          (fun ci => chg F τ' ci = t)) ⊆ {t} := by
      intro ci hci
      simp only [Finset.mem_filter, Finset.mem_range] at hci
      obtain ⟨⟨hci, hv⟩, hct⟩ := hci
      rw [Finset.mem_singleton]
      by_cases hb : satB τ' ((shortCNF F).getD ci []) = false
      · unfold chg at hct; rw [if_pos hb] at hct; exact hct
      · obtain ⟨j, -, hj⟩ := chg_ge F τ' ci hci hv hb
        omega
    have := Finset.card_le_card hsub
    rw [Finset.card_singleton] at this
    omega
  · have hsub : (((Finset.range (normCNF F).length).filter
        (fun ci => satB (tauOf F τ') ((normCNF F).getD ci []) = false)).filter
          (fun ci => chg F τ' ci = t)) ⊆ (Finset.range (normCNF F).length).filter
            (fun ci => (fun C => decide (∃ ℓ ∈ C, ℓ.2 = (occVars F).getD ((t - (dblCNF F).length) / 2) 0))
              ((normCNF F).getD ci []) = true) := by
      intro ci hci
      simp only [Finset.mem_filter, Finset.mem_range] at hci
      obtain ⟨⟨hci, hv⟩, hct⟩ := hci
      simp only [Finset.mem_filter, Finset.mem_range, decide_eq_true_eq]
      refine ⟨hci, ?_⟩
      by_cases hb : satB τ' ((shortCNF F).getD ci []) = false
      · unfold chg at hct; rw [if_pos hb] at hct; omega
      · obtain ⟨j, ⟨-, hℓ, -⟩, hj⟩ := chg_ge F τ' ci hci hv hb
        have hb2 := bit_lt (τ' j)
        rw [show (t - (dblCNF F).length) / 2 = j by omega]
        exact hℓ
    have := Finset.card_le_card hsub
    rw [← count_filter_range (fun C => decide (∃ ℓ ∈ C,
      ℓ.2 = (occVars F).getD ((t - (dblCNF F).length) / 2) 0)) [] (normCNF F)] at this
    have := hB ((occVars F).getD ((t - (dblCNF F).length) / 2) 0)
    omega

theorem count_Vn (F : CNF) (τ' : ℕ → Bool) (B : ℕ)
    (hB : ∀ v, ((normCNF F).filter (fun C => decide (∃ ℓ ∈ C, ℓ.2 = v))).length ≤ B) :
    ((normCNF F).filter (fun C => !satB (tauOf F τ') C)).length ≤
      (B + 1) * ((shortCNF F).filter (fun C => !satB τ' C)).length := by
  rw [filt_card, filt_card]
  apply Finset.card_le_mul_card_image_of_maps_to (f := chg F τ')
  · intro ci hci
    simp only [Finset.mem_filter, Finset.mem_range] at hci ⊢
    exact chg_mem F τ' ci hci.1 hci.2
  · intro t _
    exact chg_fiber F τ' B hB t


/-! ### Gap: violated short clauses inject into violated clauses of `buildCNF F` -/

def PI (F : CNF) (τ' : ℕ → Bool) (s i : ℕ) : Prop :=
  i < 3 - ((shortCNF F).getD s []).length ∧
    τ' ((occVars F).length + padOff (shortCNF F) s + i) = false

def eSel (a b : Bool) : ℕ := (if a then 1 else 0) + (if b then 2 else 0)

theorem eSel_lt (a b : Bool) : eSel a b < 4 := by cases a <;> cases b <;> decide

def slotT (F : CNF) (τ' : ℕ → Bool) (q : ℕ) : ℕ :=
  eSel (τ' ((occVars F).length + padTotal (shortCNF F) + 2 * q))
    (τ' ((occVars F).length + padTotal (shortCNF F) + 2 * q + 1))

theorem slotT_lt (F : CNF) (τ' : ℕ → Bool) (q : ℕ) : slotT F τ' q < 4 := eSel_lt _ _

open Classical in
noncomputable def gmap (F : CNF) (τ' : ℕ → Bool) (s : ℕ) : ℕ :=
  if satB τ' ((paddedCNF (occVars F).length (shortCNF F)).getD s []) = false then s else
  if h : ∃ i, PI F τ' s i then
    (shortCNF F).length + (4 * (padOff (shortCNF F) s + Classical.choose h) +
      slotT F τ' (padOff (shortCNF F) s + Classical.choose h))
  else 0

theorem gmap_pad (F : CNF) (τ' : ℕ → Bool) (s : ℕ)
    (hp : satB τ' ((paddedCNF (occVars F).length (shortCNF F)).getD s []) = false) :
    gmap F τ' s = s := by
  unfold gmap; rw [if_pos hp]

theorem gmap_ge (F : CNF) (τ' : ℕ → Bool) (s : ℕ) (hs : s < (shortCNF F).length)
    (hbad : satB τ' ((shortCNF F).getD s []) = false)
    (hp : ¬ satB τ' ((paddedCNF (occVars F).length (shortCNF F)).getD s []) = false) :
    ∃ i, PI F τ' s i ∧ gmap F τ' s = (shortCNF F).length +
      (4 * (padOff (shortCNF F) s + i) + slotT F τ' (padOff (shortCNF F) s + i)) := by
  have hex : ∃ i, PI F τ' s i := by
    have hp' := hp
    rw [padded_getD _ _ s hs] at hp'
    have hp'' : satB τ' ((shortCNF F).getD s [] ++
        (List.range (3 - ((shortCNF F).getD s []).length)).map
          fun i => (false, (occVars F).length + padOff (shortCNF F) s + i)) = true := by
      simpa using hp'
    rw [satB_true] at hp''
    obtain ⟨ℓ, hℓ, hτ⟩ := hp''
    rw [List.mem_append] at hℓ
    rcases hℓ with hℓ | hℓ
    · exact absurd ⟨ℓ, hℓ, hτ⟩ (satB_false.mp hbad)
    · rw [List.mem_map] at hℓ
      obtain ⟨i, hi, rfl⟩ := hℓ
      exact ⟨i, List.mem_range.mp hi, hτ⟩
  refine ⟨Classical.choose hex, Classical.choose_spec hex, ?_⟩
  unfold gmap; rw [if_neg hp, dif_pos hex]

theorem build_length (F : CNF) (hF : normCNF F ≠ []) :
    (buildCNF F).length = (shortCNF F).length + 4 * padTotal (shortCNF F) +
      (fillerCNF (occVars F).length (padTotal (shortCNF F))).length := by
  rw [build_eq F hF]
  simp only [List.length_append, padded_length, gadget_length]

theorem build_getD_pad (F : CNF) (hF : normCNF F ≠ []) (s : ℕ) (hs : s < (shortCNF F).length) :
    (buildCNF F).getD s [] = (paddedCNF (occVars F).length (shortCNF F)).getD s [] := by
  have h1 : s < (paddedCNF (occVars F).length (shortCNF F) ++
      gadgetCNF (occVars F).length (padTotal (shortCNF F))).length := by
    simp only [List.length_append, padded_length, gadget_length]; omega
  rw [build_eq F hF, List.getD_append _ _ _ _ h1,
    List.getD_append _ _ _ _ (by rw [padded_length]; exact hs)]

theorem build_getD_gad (F : CNF) (hF : normCNF F ≠ []) (k : ℕ)
    (hk : k < 4 * padTotal (shortCNF F)) :
    (buildCNF F).getD ((shortCNF F).length + k) [] =
      (gadgetCNF (occVars F).length (padTotal (shortCNF F))).getD k [] := by
  have h1 : (shortCNF F).length + k < (paddedCNF (occVars F).length (shortCNF F) ++
      gadgetCNF (occVars F).length (padTotal (shortCNF F))).length := by
    simp only [List.length_append, padded_length, gadget_length]; omega
  rw [build_eq F hF, List.getD_append _ _ _ _ h1,
    List.getD_append_right _ _ _ _ (by rw [padded_length]; omega),
    padded_length, Nat.add_sub_cancel_left]

theorem gadget_viol (τ' : ℕ → Bool) (y z1 z2 : ℕ) (hy : τ' y = false) :
    satB τ' [(true, y), (eSel (τ' z1) (τ' z2) % 2 == 0, z1), (eSel (τ' z1) (τ' z2) / 2 == 0, z2)]
      = false := by
  rw [satB_false]
  cases h1 : τ' z1 <;> cases h2 : τ' z2 <;> simp [eSel, h1, h2, hy]

theorem gmap_mem (F : CNF) (τ' : ℕ → Bool) (hF : normCNF F ≠ []) (s : ℕ)
    (hs : s < (shortCNF F).length) (hbad : satB τ' ((shortCNF F).getD s []) = false) :
    gmap F τ' s < (buildCNF F).length ∧ satB τ' ((buildCNF F).getD (gmap F τ' s) []) = false := by
  rw [build_length F hF]
  by_cases hp : satB τ' ((paddedCNF (occVars F).length (shortCNF F)).getD s []) = false
  · rw [gmap_pad F τ' s hp, build_getD_pad F hF s hs]; exact ⟨by omega, hp⟩
  · obtain ⟨i, ⟨hi, hτ⟩, hg⟩ := gmap_ge F τ' s hs hbad hp
    have hq : padOff (shortCNF F) s + i < padTotal (shortCNF F) := by
      have := padOff_slot_lt (shortCNF F) s (shortCNF F).length i hs le_rfl hi
      rwa [padOff_total] at this
    have he := slotT_lt F τ' (padOff (shortCNF F) s + i)
    rw [hg]
    refine ⟨by omega, ?_⟩
    rw [build_getD_gad F hF _ (by omega), gadget_getD _ _ _ _ hq he]
    unfold slotT
    apply gadget_viol
    rw [← Nat.add_assoc]; exact hτ

theorem gmap_inj (F : CNF) (τ' : ℕ → Bool) :
    Set.InjOn (gmap F τ') ↑((Finset.range (shortCNF F).length).filter
      (fun s => satB τ' ((shortCNF F).getD s []) = false)) := by
  intro s1 h1 s2 h2 heq
  simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at h1 h2
  by_cases p1 : satB τ' ((paddedCNF (occVars F).length (shortCNF F)).getD s1 []) = false <;>
    by_cases p2 : satB τ' ((paddedCNF (occVars F).length (shortCNF F)).getD s2 []) = false
  · rw [gmap_pad F τ' s1 p1, gmap_pad F τ' s2 p2] at heq; exact heq
  · obtain ⟨i2, -, g2⟩ := gmap_ge F τ' s2 h2.1 h2.2 p2
    rw [gmap_pad F τ' s1 p1, g2] at heq; omega
  · obtain ⟨i1, -, g1⟩ := gmap_ge F τ' s1 h1.1 h1.2 p1
    rw [gmap_pad F τ' s2 p2, g1] at heq; omega
  · obtain ⟨i1, ⟨hi1, -⟩, g1⟩ := gmap_ge F τ' s1 h1.1 h1.2 p1
    obtain ⟨i2, ⟨hi2, -⟩, g2⟩ := gmap_ge F τ' s2 h2.1 h2.2 p2
    rw [g1, g2] at heq
    have t1 := slotT_lt F τ' (padOff (shortCNF F) s1 + i1)
    have t2 := slotT_lt F τ' (padOff (shortCNF F) s2 + i2)
    have hq : padOff (shortCNF F) s1 + i1 = padOff (shortCNF F) s2 + i2 := by omega
    rcases lt_trichotomy s1 s2 with h | h | h
    · have := padOff_slot_lt (shortCNF F) s1 s2 i1 h h2.1.le hi1; omega
    · exact h
    · have := padOff_slot_lt (shortCNF F) s2 s1 i2 h h1.1.le hi2; omega

theorem count_Bs (F : CNF) (τ' : ℕ → Bool) (hF : normCNF F ≠ []) :
    ((shortCNF F).filter (fun C => !satB τ' C)).length ≤
      ((buildCNF F).filter (fun C => !satB τ' C)).length := by
  rw [filt_card, filt_card]
  apply Finset.card_le_card_of_injOn (gmap F τ')
  · intro s hs
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hs ⊢
    exact gmap_mem F τ' hF s hs.1 hs.2
  · exact gmap_inj F τ'

end SetCoverThreshold.SetCover.SCT.P_PY2

namespace SetCoverThreshold.SetCover.SCT

open CookPvsNP SetCoverThreshold.SetCover

theorem buildCNF_sat_pf (F : CNF) (h3 : ∀ C ∈ F, C.length ≤ 3) (hF : F.Satisfiable) :
    (buildCNF F).Satisfiable := by
  obtain ⟨τ, hτ⟩ := hF
  by_cases h0 : normCNF F = []
  · refine ⟨fun _ => true, ?_⟩
    unfold buildCNF; rw [if_pos h0]
    intro C hC
    simp only [defaultCNF, List.mem_replicate] at hC
    rw [hC.2]; exact ⟨(true, 0), by simp, rfl⟩
  · refine ⟨P_PY2.ext F τ, ?_⟩
    rw [P_PY2.build_eq F h0]
    intro C hC
    simp only [List.mem_append] at hC
    rcases hC with (hC | hC) | hC
    · simp only [paddedCNF, List.mem_map, List.mem_range] at hC
      obtain ⟨s, hs, rfl⟩ := hC
      obtain ⟨ℓ, hℓ, h⟩ := P_PY2.short_sat F h3 τ hτ _ (P_PY2.getD_mem _ [] s hs)
      exact ⟨ℓ, List.mem_append_left _ hℓ, h⟩
    · exact P_PY2.pos_sat F τ C (P_PY2.gadget_pos _ _ C hC)
    · exact P_PY2.pos_sat F τ C (P_PY2.filler_pos _ _ C hC)

end SetCoverThreshold.SetCover.SCT


namespace SetCoverThreshold.SetCover.SCT

open CookPvsNP SetCoverThreshold.SetCover

theorem buildCNF_gap_pf (B : ℕ) (ε₀ : ℝ) (hε₀ : 0 < ε₀) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ F, Is3CNFB B F → AtMostFracSat (1 - ε₀) F →
      AtMostFracSat (1 - ε) (buildCNF F) := by
  refine ⟨ε₀ / (240 * ((B : ℝ) + 1)), by positivity, ?_⟩
  intro F hB hF
  obtain ⟨hFpos, hFsat⟩ := hF
  have hBn : ∀ v, ((normCNF F).filter (fun C => decide (∃ ℓ ∈ C, ℓ.2 = v))).length ≤ B :=
    fun v => (P_PY2.norm_occ_le F v).trans (hB.2 v)
  have hviolF : ∀ τ : ℕ → Bool,
      ε₀ * F.length ≤ ((normCNF F).filter (fun C => !P_PY2.satB τ C)).length := by
    intro τ
    have h1 := hFsat τ
    have h2 := P_PY2.len_split (P_PY2.satB τ) F
    have h3 := P_PY2.norm_viol_ge F τ
    change ((F.filter (P_PY2.satB τ)).length : ℝ) ≤ _ at h1
    have h2' : (F.length : ℝ) = (F.filter (P_PY2.satB τ)).length +
        (F.filter (fun C => !P_PY2.satB τ C)).length := by exact_mod_cast h2
    have h3' : ((F.filter (fun C => !P_PY2.satB τ C)).length : ℝ) ≤
        ((normCNF F).filter (fun C => !P_PY2.satB τ C)).length := by exact_mod_cast h3
    linarith
  have hFposR : (0 : ℝ) < F.length := by exact_mod_cast hFpos
  have hF0 : normCNF F ≠ [] := by
    intro h
    have := hviolF (fun _ => true)
    rw [h] at this
    simp only [List.filter_nil, List.length_nil, Nat.cast_zero] at this
    have := mul_pos hε₀ hFposR
    linarith
  have hn1 : 0 < (normCNF F).length := List.length_pos_iff.mpr hF0
  have hL := P_PY2.build_length_le F hF0
  have hn1F := P_PY2.norm_length_le F
  refine ⟨?_, ?_⟩
  · rw [P_PY2.build_length F hF0, P_PY2.short_length, P_PY2.dbl_length]; omega
  · intro τ'
    have hV := hviolF (P_PY2.tauOf F τ')
    have hc1 := P_PY2.count_Vn F τ' B hBn
    have hc2 := P_PY2.count_Bs F τ' hF0
    have hsp := P_PY2.len_split (P_PY2.satB τ') (buildCNF F)
    change (((buildCNF F).filter (P_PY2.satB τ')).length : ℝ) ≤ _
    have hw := hc1.trans (Nat.mul_le_mul_left (B + 1) hc2)
    have hwR : (((normCNF F).filter (fun C => !P_PY2.satB (P_PY2.tauOf F τ') C)).length : ℝ) ≤
        ((B : ℝ) + 1) * ((buildCNF F).filter (fun C => !P_PY2.satB τ' C)).length := by
      exact_mod_cast hw
    have hLR : ((buildCNF F).length : ℝ) ≤ 240 * (normCNF F).length := by exact_mod_cast hL
    have hn1R : ((normCNF F).length : ℝ) ≤ F.length := by exact_mod_cast hn1F
    have hspR : ((buildCNF F).length : ℝ) = ((buildCNF F).filter (P_PY2.satB τ')).length +
        ((buildCNF F).filter (fun C => !P_PY2.satB τ' C)).length := by exact_mod_cast hsp
    have m1 := mul_le_mul_of_nonneg_left hLR hε₀.le
    have m2 := mul_le_mul_of_nonneg_left hn1R hε₀.le
    have key : ε₀ / (240 * ((B : ℝ) + 1)) * (buildCNF F).length ≤
        ((buildCNF F).filter (fun C => !P_PY2.satB τ' C)).length := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    nlinarith

end SetCoverThreshold.SetCover.SCT


open CookPvsNP SetCoverThreshold.SetCover SetCoverThreshold.SetCover.SCT in
theorem solution (B : ℕ) (ε₀ : ℝ) (hε₀ : 0 < ε₀) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ F, Is3CNFB B F → AtMostFracSat (1 - ε₀) F →
      AtMostFracSat (1 - ε) (buildCNF F) := by
  apply SetCoverThreshold.SetCover.SCT.buildCNF_gap_pf <;> assumption
