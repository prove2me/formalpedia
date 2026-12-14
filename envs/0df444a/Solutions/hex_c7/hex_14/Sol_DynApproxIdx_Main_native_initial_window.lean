-- Prove2me | solution 1 for DynApproxIdx.Main.native_initial_window
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-14T14:39:14.676034+00:00
-- url     : https://prove2.me/submissions/cc0f00fa-db6f-4383-864b-d11b55a532bd

import Definitions.hex_d5.hex_d2.Def_DynApproxIdx_Main_NativeInitialWindow

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeInitialWindow
open DynApproxIdx.Main.FixedScaleController (header directory levels rounds firstSource Initialized observe)
open DynApproxIdx.Main.NativeDirectFixedScaleInvariant (editHistory isEdit)
open DynApproxIdx.Main.NativeRejectedHardQuery (flagCell gateTime)
open DynApproxIdx.Main.FixedScaleDispatch (overhead)
open DynApproxIdx.Main.NativeCellCountFrame (cellsIn)

private theorem wordMax (xs : List ℕ) (i : ℕ) : i ≤ xs.foldl max i ∧
    ∀ x ∈ xs, x ≤ xs.foldl max i := by
  induction xs generalizing i with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    obtain ⟨le, mem⟩ := ih (max i x)
    exact ⟨(le_max_left _ _).trans le, (le_max_right _ _).trans le, mem⟩

private theorem firstInsertion (k s i : ℕ) (σ : List Op) (o : Op) (hs : 2 ≤ s)
    (seq : RestrictedSeq k s σ) (op : σ[i]? = some o) (empty : editHistory σ i = []) :
    i = 0 ∧ ∃ a : ℕ, o = .ins 0 a ∧ a ≤ maxWord σ := by
  have lt := (List.getElem?_eq_some_iff.mp op).1
  obtain ⟨p, a, ins⟩ := seq.2.2.2.1 0 (by omega)
  have ha : a ≤ maxWord σ := (wordMax (σ.flatMap Op.words) 0).2 a
    (List.mem_flatMap.mpr ⟨_, List.mem_of_getElem? ins, by simp [Op.words]⟩)
  cases σ with
  | nil => simp at ins
  | cons x xs =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at ins
    subst x
    have hpos : p ≤ ([] : List ℕ).length := seq.1.1
    have zero : p = 0 := Nat.eq_zero_of_le_zero hpos
    subst p
    cases i with
    | zero => exact ⟨rfl, a, (Option.some.inj op).symm, ha⟩
    | succ i => simp [editHistory, isEdit] at empty

private theorem suffix {w b s : ℕ} (z : Config w)
    (h : ∀ j, directory+5*levels b s ≤ j → z.mem j = 0) :
    usedCells z ≤ ((directory+5*levels b s : ℕ) : ℕ∞) := by
  have sub : {j | z.mem j ≠ 0} ⊆ (↑(Finset.range (directory+5*levels b s)) : Set ℕ) :=
    fun j hj => Finset.mem_range.mpr (lt_of_not_ge (fun ge => hj (h j ge)))
  exact (Set.encard_le_encard sub).trans_eq (by rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_range])

private theorem spaceOf {b s N X E M C : ℕ} {space : ℝ} {cells actual : ℕ∞}
    (old : cells ≤ ((directory+5*levels b s : ℕ) : ℕ∞)) (x : firstSource b s ≤ X)
    (room : ((129+X+N*E+2*M+8+C : ℕ) : ℝ) ≤ space) (h : actual ≤ cells + C) :
    LeReal actual space := by
  have bound : actual ≤ ((129+X+N*E+2*M+8+C : ℕ) : ℕ∞) := by
    refine (h.trans (add_le_add_left old _)).trans ?_
    rw [← Nat.cast_add]
    exact Nat.cast_le.mpr (by unfold firstSource at x; omega)
  have fin := ne_top_of_le_ne_top (ENat.natCast_ne_top _) bound
  obtain ⟨m, rfl⟩ := ENat.ne_top_iff_exists.mp fin
  exact ⟨m, rfl, (Nat.cast_le.mpr (ENat.natCast_le_natCast.mp bound)).trans room⟩

private theorem reserve (b s : ℕ) (hs : 2 ≤ s) : firstSource b s ≤ (192+30*(b+16))*s := by
  have scale : Nat.clog 2 s ≤ s :=
    (Nat.clog_le_iff_le_pow (by decide)).mpr (Nat.lt_two_pow_self.le)
  unfold firstSource directory levels rounds
  linarith only [Nat.mul_le_mul_left (b+16) scale, hs]

private theorem onEntry : NativeInitialWindow.Entry := by
  intro w b p k s entry upd hard i M X E C σ o space v hk seq op img ctr x dispatch gate room
  have hs : 2 ≤ s := (show 2^1 ≤ 2^k from Nat.pow_le_pow_right (by decide) hk).trans seq.2.1
  obtain ⟨es, _, coins, z, init, agree⟩ := img
  obtain ⟨rfl, a, rfl, size⟩ := firstInsertion k s i σ o hs seq op es
  obtain ⟨_, _, head, rows, free⟩ := init
  have empty (j : ℕ) (hj : directory+5*levels b s ≤ j) : v.mem j = 0 := by
    have lo : 128 ≤ j := by unfold directory at hj; omega
    rw [agree j lo (by unfold header; unfold directory at hj; omega)]
    apply BitVec.eq_of_toNat_eq
    exact free j (Or.inr lo) (by omega)
      (Or.inr (by unfold directory at hj; unfold header; omega)) (Or.inr hj)
  have vSize := suffix v empty
  refine ⟨rfl, spaceOf vSize x room (add_le_add_right (Nat.cast_le.mpr dispatch) _), a, rfl, size, ?_⟩
  intro u handoff
  obtain ⟨⟨tag, _, _, _, position, letter, input, output, heap⟩, coin, _⟩ := handoff
  have freeU (j : ℕ) (h : directory+5*levels b s ≤ j) : u.mem j = 0 := by
    rw [heap j (by unfold directory at h; omega)]
    exact empty j h
  refine ⟨spaceOf (suffix u freeU) x room (add_le_add_right (Nat.cast_le.mpr gate) _), ?_⟩
  intro pc c after
  have frame (j : ℕ) (hj : 128 ≤ j) : c.mem j = v.mem j :=
    (after.mem j (Or.inr hj) (by omega) (by omega)).trans (heap j hj)
  have kept (j : ℕ) (hj : 128 ≤ j) (ne : j ≠ header+2) :
      (c.mem j).toNat = (observe z).mem j :=
    congrArg BitVec.toNat ((frame j hj).trans (agree j hj ne))
  have freeC (j : ℕ) (hj : directory+5*levels b s ≤ j) : c.mem j = 0 :=
    (frame j (by unfold directory at hj; omega)).trans (empty j hj)
  have cSize := suffix c freeC
  have roundsPos : 0 < rounds b s := by
    have logPos := Nat.clog_pos (b := 2) (by decide) hs
    unfold rounds
    positivity
  refine ⟨?_, after.output.trans output, ?_, fun _ h => spaceOf cSize x room h⟩
  · exact {
      input := after.input.trans input
      coins := after.coins.trans (coin.trans coins)
      tag := (congrArg BitVec.toNat (after.mem 4 (Or.inl (by decide)) (by decide) (by decide))).trans tag
      position := (congrArg BitVec.toNat (after.mem 45 (Or.inl (by decide)) (by decide) (by decide))).trans position
      letter := (congrArg BitVec.toNat (after.mem 46 (Or.inl (by decide)) (by decide) (by decide))).trans letter
      threshold := (kept header (by decide) (by decide)).trans (head 0)
      scale := (kept (header+1) (by decide) (by decide)).trans (head 1)
      counter := (congrArg BitVec.toNat (frame (header+2) (by decide))).trans ctr
      length := (kept (header+3) (by decide) (by decide)).trans (head 3)
      dictionary := (kept (header+9) (by decide) (by decide)).trans (head 9)
      root := (kept directory (by decide) (by decide)).trans ((rows 0 roundsPos).1 0)
      flag := (kept flagCell (by decide) (by decide)).trans (head 12)
      free := freeC
    }
  · intro A
    have le : cellsIn c.mem A ≤ usedCells c := Set.encard_le_encard (fun _ h => h.2)
    refine (add_le_add_left (le.trans cSize) _).trans ?_
    exact_mod_cast x

theorem solution : NativeInitialWindow.Spec := by
  refine ⟨?_, ?_, ?_, reserve, onEntry⟩
  · intro w b p k s es ts coins m n h eq
    obtain ⟨hist, text, pos, z, init, keep⟩ := h
    exact ⟨hist, text, pos, z, init, fun j lo ne => (eq j lo ne).trans (keep j lo ne)⟩
  · intro w b p k s z init
    exact ⟨rfl, rfl, rfl, z, init, fun _ _ _ => rfl⟩
  · intro w b p k s es ts coins m h
    obtain ⟨_, _, _, z, init, keep⟩ := h
    rw [keep flagCell (by decide) (by decide)]
    exact init.2.2.1 12
