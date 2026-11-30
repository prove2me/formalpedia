-- Prove2me | solution 1 for MSTCuts2027.Parallel.Impl.merge_queries_spec
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T18:17:37.150084+00:00
-- url     : https://prove2.me/submissions/5dd4315b-063a-4461-b37c-bf967f54a63c

import Mathlib
import Definitions.hex_16.hex_62.Def_FlowsNetworks_MultiTerminal_SpanningSubtree
import Definitions.hex_12.hex_b5.Def_MSTCuts2027_Parallel_CutModel
import Definitions.hex_de.hex_c3.Def_MSTCuts2027_Parallel_Machine
import Definitions.hex_c6.hex_0f.Def_MSTCuts2027_Parallel_Algorithms
import Definitions.hex_0c.hex_ab.Def_MSTCuts2027_Parallel_ProgramLogic
import Definitions.hex_82.hex_7b.Def_MSTCuts2027_Parallel_Invariants

open MSTCuts2027.Parallel Prog

private theorem roundsBase_le_W (n : ℕ) : roundsBase n + n * n ≤ wordBound n := by
  apply pow6_bound
  have hq : (n+1)^4 = n*n*n*n + 4*(n*n*n) + 6*(n*n) + 4*n + 1 := by ring
  unfold roundsBase cutBase treeBase; nlinarith [hq]

set_option maxHeartbeats 1000000 in
/-- One mergeQuery call. -/
private theorem query_spec {n : ℕ} (P : Oracle ℝ n) (σ : Store ℝ) (x a : Fin n) (l r : ℕ)
    (hσ : IsReady n σ) (hxa : x ≠ a) (hl : l < n) (hr : r < n)
    (hro : σ.mem (roundsAddr n x l) = (r : ℤ)) (htr : σ.mem (treeAddr n x l r 0) = ((a : ℕ) : ℤ)) :
    ∃ o, Halts (machine P) algorithms pMergeQuery [((x : ℕ) : ℤ), (l : ℤ)] σ o ∧
      o.store.mem (tableAddr n x a) = (cutAddr n x a : ℤ) ∧
      o.store.mem (tableAddr n a x) = (cutAddr n x a : ℤ) ∧
      (∀ w : Fin n, o.store.mem (cutAddr n x a + w) = if w ∈ (P x a).cut then 1 else 0) ∧
      o.store.rmem (lamAddr n x a) = (P x a).value ∧
      o.store.rmem (lamAddr n a x) = (P x a).value ∧
      o.writes = answerWrites n (cutAddr n x a) (lamAddr n x a) ∪
        {Loc.word (tableAddr n x a), Loc.word (tableAddr n a x), Loc.real (lamAddr n a x)} ∧
      o.reads ⊆ {Loc.word 0, Loc.word (roundsAddr n x l), Loc.word (treeAddr n x l r 0),
        Loc.real (lamAddr n x a)} ∧
      o.work = (P x a).work + 5 ∧ o.depth = (P x a).depth + 5 := by
  have hW : (n + 2) ^ 6 ≤ (machine P).wordMax := le_rfl
  have hRB := roundsBase_le_W n
  have hx := x.2; have ha := a.2
  apply spec_of_halts (body := mergeQueryBody) rfl
  set S : Finset Loc := {Loc.word 0, Loc.word (roundsAddr n x l), Loc.word (treeAddr n x l r 0),
        Loc.real (lamAddr n x a)} with hSdef
  have h0S : Loc.word 0 ∈ S := by simp [S]
  set vars := frame [((x : ℕ) : ℤ), (l : ℤ)]
  have hv0 : vars 0 = ((x : ℕ) : ℤ) := rfl
  have hv1 : vars 1 = (l : ℤ) := rfl
  have bW : ∀ t, t ≤ roundsBase n + n * n → t ≤ (machine P).wordMax := fun t ht =>
    le_trans ht hRB
  -- step 1
  have e0 : EvalTo (machine P) σ vars (.var 0) ((x : ℕ) : ℤ) S := evalTo_natVar hv0 (bW _ (by
    unfold roundsBase cutBase treeBase; nlinarith))
  have e1 : EvalTo (machine P) σ vars (.var 1) (l : ℤ) S := evalTo_natVar hv1 (bW _ (by
    unfold roundsBase cutBase treeBase; nlinarith))
  have eR := evalTo_eRounds hσ.1 h0S hW e0 e1 hx.le hl.le
  have eRr : EvalTo (machine P) σ vars (.read (eRounds (.var 0) (.var 1))) (r : ℤ) S :=
    evalTo_natRead eR (bW _ (roundsAddr_lt hx hl).le) (by simp [S]) hro (bW _ (by
      unfold roundsBase cutBase treeBase; nlinarith))
  have e00 : EvalTo (machine P) σ vars (0 : Expr) ((0 : ℕ) : ℤ) S := evalTo_natConst 0 (Nat.zero_le _)
  have eT := evalTo_eTree hσ.1 h0S hW e0 e1 eRr e00 hx.le hl.le hr.le (Nat.zero_le _)
  have eTr : EvalTo (machine P) σ vars (.read (eTree (.var 0) (.var 1)
      (.read (eRounds (.var 0) (.var 1))) 0)) ((a : ℕ) : ℤ) S :=
    evalTo_natRead eT (bW _ (le_trans (treeAddr_lt hx hl hr (by omega)).le
      (by unfold roundsBase; omega))) (by simp [S]) htr (bW _ (by
      unfold roundsBase cutBase treeBase; nlinarith))
  show Spec _ _ (.seq _ (.seq _ (.seq _ (.seq _ _)))) _ _ _
  refine spec_seq (spec_setVar eTr fun r1 hr1 => ?_)
  set vars2 := Function.update vars 2 ((a : ℕ) : ℤ)
  have f0 : EvalTo (machine P) σ vars2 (.var 0) ((x : ℕ) : ℤ) S := evalTo_natVar (by simp [vars2, hv0])
    (bW _ (by unfold roundsBase cutBase treeBase; nlinarith))
  have f2 : EvalTo (machine P) σ vars2 (.var 2) ((a : ℕ) : ℤ) S := evalTo_natVar (by simp [vars2])
    (bW _ (by unfold roundsBase cutBase treeBase; nlinarith))
  have fC := evalTo_eCut hσ.1 h0S hW f0 f2 hx.le ha.le
  have fL := evalTo_eLam hσ.1 h0S hW f0 f2 hx.le ha.le
  refine spec_seq (spec_oracle f0 f2 fC fL hxa (bW _ (by have := cutAddr_add_le hx ha; omega))
    (bW _ (by have := lamAddr_lt hx ha; unfold roundsBase cutBase treeBase; omega)) fun r2 hr2 => ?_)
  set σ1 := storeAnswer σ ((machine P).oracle x a) (cutAddr n x a) (lamAddr n x a) with hσ1
  have hkd : 0 < cutAddr n x a := by have := cutAddr_ge (n := n) x a 0; unfold cutBase treeBase at this; omega
  have hσ1lt : ∀ c, c < cutAddr n x a → σ1.mem c = σ.mem c := by
    intro c hc; simp only [σ1, storeAnswer]; rw [dif_neg (by omega)]
  have h01 : σ1.mem 0 = n := by rw [hσ1lt 0 hkd]; exact hσ.1
  have g0 : EvalTo (machine P) σ1 vars2 (.var 0) ((x : ℕ) : ℤ) S := evalTo_natVar (by simp [vars2, hv0])
    (bW _ (by unfold roundsBase cutBase treeBase; nlinarith))
  have g2 : EvalTo (machine P) σ1 vars2 (.var 2) ((a : ℕ) : ℤ) S := evalTo_natVar (by simp [vars2])
    (bW _ (by unfold roundsBase cutBase treeBase; nlinarith))
  have gT := evalTo_eTable h01 h0S hW g0 g2 hx.le ha.le
  have gC := evalTo_eCut h01 h0S hW g0 g2 hx.le ha.le
  have htl : tableAddr n x a < 1 + n * n := tableAddr_lt hx ha
  refine spec_seq (spec_write gT (bW _ (by unfold roundsBase cutBase treeBase; omega)) gC
    fun r3 hr3 => ?_)
  set σ2 : Store ℝ := { σ1 with mem := Function.update σ1.mem (tableAddr n x a) (cutAddr n x a : ℤ) }
  have h02 : σ2.mem 0 = n := by
    simp only [σ2, Function.update]; rw [dif_neg (by have := one_le_tableAddr (n := n) x a; omega)]
    exact h01
  have k0 : EvalTo (machine P) σ2 vars2 (.var 0) ((x : ℕ) : ℤ) S := evalTo_natVar (by simp [vars2, hv0])
    (bW _ (by unfold roundsBase cutBase treeBase; nlinarith))
  have k2 : EvalTo (machine P) σ2 vars2 (.var 2) ((a : ℕ) : ℤ) S := evalTo_natVar (by simp [vars2])
    (bW _ (by unfold roundsBase cutBase treeBase; nlinarith))
  have kT := evalTo_eTable h02 h0S hW k2 k0 ha.le hx.le
  have kC := evalTo_eCut h02 h0S hW k0 k2 hx.le ha.le
  have htl' : tableAddr n a x < 1 + n * n := tableAddr_lt ha hx
  refine spec_seq (spec_write kT (bW _ (by unfold roundsBase cutBase treeBase; omega)) kC
    fun r4 hr4 => ?_)
  set σ3 : Store ℝ := { σ2 with mem := Function.update σ2.mem (tableAddr n a x) (cutAddr n x a : ℤ) }
  have h03 : σ3.mem 0 = n := by
    simp only [σ3, Function.update]; rw [dif_neg (by have := one_le_tableAddr (n := n) a x; omega)]
    exact h02
  have m0 : EvalTo (machine P) σ3 vars2 (.var 0) ((x : ℕ) : ℤ) S := evalTo_natVar (by simp [vars2, hv0])
    (bW _ (by unfold roundsBase cutBase treeBase; nlinarith))
  have m2 : EvalTo (machine P) σ3 vars2 (.var 2) ((a : ℕ) : ℤ) S := evalTo_natVar (by simp [vars2])
    (bW _ (by unfold roundsBase cutBase treeBase; nlinarith))
  have mL1 := evalTo_eLam h03 h0S hW m2 m0 ha.le hx.le
  have mL2 := evalTo_eLam h03 h0S hW m0 m2 hx.le ha.le
  have hll : lamAddr n a x < n * n := lamAddr_lt ha hx
  have hll' : lamAddr n x a < n * n := lamAddr_lt hx ha
  refine spec_rcopy mL1 mL2 (bW _ (by unfold roundsBase cutBase treeBase; omega))
    (bW _ (by unfold roundsBase cutBase treeBase; omega)) (by simp [S]) fun r5 hr5 => ?_
  have hne1 : tableAddr n a x ≠ tableAddr n x a := fun h =>
    hxa (Fin.ext (tableAddr_inj (n := n) hx ha h).1.symm)
  have hne2 : lamAddr n a x ≠ lamAddr n x a := fun h =>
    hxa (Fin.ext (lamAddr_inj (n := n) hx ha h).1.symm)
  have hcutge : ∀ w : ℕ, 1 + n * n ≤ cutAddr n x a + w := fun w => by
    have := cutAddr_ge (n := n) x a w; have := table_lt_treeBase (n := n)
    have := treeBase_le_cutBase (n := n); omega
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [σ3, σ2, Function.update, hne1.symm]
  · simp [σ3, σ2, Function.update]
  · intro w
    have h1 : tableAddr n a x ≠ cutAddr n x a + w := by have := hcutge w; omega
    have h2 : tableAddr n x a ≠ cutAddr n x a + w := by have := hcutge w; omega
    have e3 : σ3.mem (cutAddr n x a + w) = σ1.mem (cutAddr n x a + w) := by
      dsimp only [σ3, σ2]
      rw [Function.update_of_ne h1.symm, Function.update_of_ne h2.symm]
    rw [e3]
    dsimp only [σ1, storeAnswer]
    rw [dif_pos (by omega)]
    have hw : ∀ h, (⟨cutAddr n x a + ↑w - cutAddr n x a, h⟩ : Fin n) = w := fun h =>
      Fin.ext (Nat.add_sub_cancel_left _ _)
    simp only [hw]
    rfl
  · rw [Function.update_of_ne hne2.symm]
    show σ1.rmem (lamAddr n x a) = _
    dsimp only [σ1, storeAnswer]
    rw [if_pos rfl]; rfl
  · rw [Function.update_self]
    show σ1.rmem (lamAddr n x a) = _
    dsimp only [σ1, storeAnswer]
    rw [if_pos rfl]; rfl
  · ext ℓ
    simp only [Finset.empty_union, Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
  · intro ℓ hℓ
    simp only [Finset.mem_union] at hℓ
    rcases hℓ with h | h | h | h | h
    · exact hr1 h
    · exact hr2 h
    · exact hr3 h
    · exact hr4 h
    · exact hr5 h
  · show 1 + ((P x a).work + 1 + (1 + (1 + 1))) = _; omega
  · show 1 + ((P x a).depth + 1 + (1 + (1 + 1))) = _; omega

/-- Locations a query thread for `(x, a)` writes. -/
private def QW (n : ℕ) (x a : ℕ) (ℓ : Loc) : Prop :=
  ℓ ∈ slotCells n x a ∨ ℓ = Loc.word (tableAddr n x a) ∨ ℓ = Loc.word (tableAddr n a x) ∨
    ℓ = Loc.real (lamAddr n x a) ∨ ℓ = Loc.real (lamAddr n a x)

/-- Locations a query thread reads. -/
private def QR (n : ℕ) (i x lb r a : ℕ) (ℓ : Loc) : Prop :=
  ℓ = Loc.word 0 ∨ ℓ = Loc.word (ordAddr n i) ∨ ℓ = Loc.word (roundsAddr n x lb) ∨
    ℓ = Loc.word (treeAddr n x lb r 0) ∨ ℓ = Loc.real (lamAddr n x a)

private theorem qw_of_mem {n : ℕ} {x a : ℕ} {ℓ : Loc}
    (h : ℓ ∈ answerWrites n (cutAddr n x a) (lamAddr n x a) ∪
        {Loc.word (tableAddr n x a), Loc.word (tableAddr n a x), Loc.real (lamAddr n a x)}) :
    QW n x a ℓ := by
  simp only [answerWrites, Finset.mem_union, Finset.mem_insert, Finset.mem_image, Finset.mem_range,
    Finset.mem_singleton] at h
  rcases h with (h | ⟨w, hw, rfl⟩) | h | h | h
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inl ⟨w, hw, rfl⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

/-- Writes of two threads are disjoint. -/
private theorem qw_qw {n : ℕ} {x a x' a' : ℕ} (hx : x < n) (ha : a < n) (hx' : x' < n)
    (ha' : a' < n) (hxx : x ≠ x') (hxa : x ≠ a') (hax : a ≠ x') {ℓ : Loc}
    (h1 : QW n x a ℓ) (h2 : QW n x' a' ℓ) : False := by
  have tcut : ∀ y z w u v, y < n → z < n → w < n → u < n → v < n →
      cutAddr n y z + w ≠ tableAddr n u v := fun y z w u v hy hz hw hu hv h => by
    have := cutAddr_ge (n := n) y z w; have := tableAddr_lt hu hv
    have := table_lt_treeBase (n := n); have := treeBase_le_cutBase (n := n); omega
  rcases h1 with ⟨w, hw, rfl⟩ | rfl | rfl | rfl | rfl <;>
    rcases h2 with ⟨w', hw', h⟩ | h | h | h | h <;> simp only [Loc.word.injEq, Loc.real.injEq,
      reduceCtorEq] at h
  · exact hxx (cutAddr_inj ha hw ha' hw' h).1
  · exact tcut _ _ _ _ _ hx ha hw hx' ha' h
  · exact tcut _ _ _ _ _ hx ha hw ha' hx' h
  · exact tcut _ _ _ _ _ hx' ha' hw' hx ha h.symm
  · exact hxx (tableAddr_inj ha ha' h).1
  · exact hxa (tableAddr_inj ha hx' h).1
  · exact tcut _ _ _ _ _ hx' ha' hw' ha hx h.symm
  · exact hax (tableAddr_inj hx ha' h).1
  · exact hxx (tableAddr_inj hx hx' h).2
  · exact hxx (lamAddr_inj ha ha' h).1
  · exact hxa (lamAddr_inj ha hx' h).1
  · exact hax (lamAddr_inj hx ha' h).1
  · exact hxx (lamAddr_inj hx hx' h).2

/-- Writes of one thread are disjoint from reads of another. -/
private theorem qw_qr {n : ℕ} {x a x' a' i lb r : ℕ} (hx : x < n) (ha : a < n) (hx' : x' < n)
    (ha' : a' < n) (hi : i < n) (hlb : lb < n) (hr : r < n) (hxx : x ≠ x') (hax : a ≠ x')
    {ℓ : Loc} (h1 : QW n x a ℓ) (h2 : QR n i x' lb r a' ℓ) : False := by
  have hTB := table_lt_treeBase (n := n); have hTC := treeBase_le_cutBase (n := n)
  have hCR := cutBase_le_roundsBase (n := n)
  have ho1 := ordAddr_ge (n := n) i; have ho2 := ordAddr_lt hi
  have hr1 := roundsAddr_ge (n := n) x' lb
  have ht1 := treeAddr_ge (n := n) x' lb r 0; have ht2 := treeAddr_lt (i := 0) hx' hlb hr (by omega)
  rcases h1 with ⟨w, hw, rfl⟩ | rfl | rfl | rfl | rfl <;>
    rcases h2 with h | h | h | h | h <;> simp only [Loc.word.injEq, Loc.real.injEq,
      reduceCtorEq] at h
  · have := cutAddr_ge (n := n) x a w; omega
  · have := cutAddr_ge (n := n) x a w; omega
  · have := cutAddr_lt hx ha hw; omega
  · have := cutAddr_ge (n := n) x a w; omega
  · have := one_le_tableAddr (n := n) x a; omega
  · have := tableAddr_lt hx ha; omega
  · have := tableAddr_lt hx ha; omega
  · have := tableAddr_lt hx ha; omega
  · have := one_le_tableAddr (n := n) a x; omega
  · have := tableAddr_lt ha hx; omega
  · have := tableAddr_lt ha hx; omega
  · have := tableAddr_lt ha hx; omega
  · exact hxx (lamAddr_inj ha ha' h).1
  · exact hax (lamAddr_inj hx ha' h).1

theorem solution : ∃ c : ℕ, ∀ (n : ℕ) (F : Finset (Fin n) → ℝ) (P : Oracle ℝ n)
    (DP WP : ℕ) (σ : Store ℝ) (la lb : ℕ) (LA LB : List (Fin n)),
    IsMincutOracle F P → (∀ u v : Fin n, u ≠ v → (P u v).depth ≤ DP ∧ (P u v).work ≤ WP) →
    IsReady n σ → OrdOK σ la LA → Disjoint LA.toFinset LB.toFinset → lb < n →
    (∀ x ∈ LA, ∃ r < n, ∃ a ∈ LB, σ.mem (roundsAddr n x lb) = (r : ℤ) ∧
      σ.mem (treeAddr n x lb r 0) = ((a : ℕ) : ℤ)) →
    ∃ o, Halts (machine P) algorithms Prog.pMergeQueries [(la : ℤ), (LA.length : ℤ), (lb : ℤ)] σ o ∧
      (∀ x ∈ LA, ∀ a : Fin n, rootValue n σ.mem x lb = ((a : ℕ) : ℤ) →
        GoodEntry F o.store {x, a} x a) ∧
      (∀ ℓ ∈ o.writes, ∃ x ∈ LA, ∃ a ∈ LB, rootValue n σ.mem x lb = ((a : ℕ) : ℤ) ∧
        (ℓ ∈ slotCells n x a ∨ ℓ = Loc.word (tableAddr n x a) ∨ ℓ = Loc.word (tableAddr n a x) ∨
          ℓ = Loc.real (lamAddr n x a) ∨ ℓ = Loc.real (lamAddr n a x))) ∧
      (∀ ℓ ∈ o.reads, ℓ ∈ SharedLoc n ∨ ∃ x ∈ LA, ℓ ∈ treeCells n x lb ∨
        ℓ = Loc.word (roundsAddr n x lb) ∨ ∃ a ∈ LB, ℓ = Loc.real (lamAddr n x a)) ∧
      o.work ≤ LA.length * (WP + c) + c ∧ o.depth ≤ DP + c := by
  refine ⟨7, ?_⟩
  intro n F P DP WP σ la lb LA LB hP hbd hσ hord hdisj hlb hroot
  choose! rf hrf af haf hro htr using hroot
  have hnd := hord.1
  have hlen := hord.2.1
  have hW : (n + 2) ^ 6 ≤ (machine P).wordMax := le_rfl
  have hRB := roundsBase_le_W n
  have bW : ∀ t, t ≤ roundsBase n + n * n → t ≤ (machine P).wordMax := fun t ht =>
    le_trans ht hRB
  have hxa : ∀ x ∈ LA, x ≠ af x := fun x hx h => by
    have h1 : x ∈ LA.toFinset := List.mem_toFinset.2 hx
    have h2 : af x ∈ LB.toFinset := List.mem_toFinset.2 (haf x hx)
    rw [← h] at h2; exact Finset.disjoint_left.1 hdisj h1 h2
  have hroot : ∀ x ∈ LA, rootValue n σ.mem x lb = ((af x : ℕ) : ℤ) := by
    intro x hx; unfold rootValue; rw [hro x hx]; simp only [Int.toNat_natCast]; exact htr x hx
  set m := LA.length with hmdef
  set vars : ℕ → ℤ := frame [(la : ℤ), (m : ℤ), (lb : ℤ)]
  -- thread property
  let TP : ℕ → Fin n → Outcome ℝ → Prop := fun k x o =>
    o.store.mem (tableAddr n x (af x)) = (cutAddr n x (af x) : ℤ) ∧
    o.store.mem (tableAddr n (af x) x) = (cutAddr n x (af x) : ℤ) ∧
    (∀ w : Fin n, o.store.mem (cutAddr n x (af x) + w) = if w ∈ (P x (af x)).cut then 1 else 0) ∧
    o.store.rmem (lamAddr n x (af x)) = (P x (af x)).value ∧
    o.store.rmem (lamAddr n (af x) x) = (P x (af x)).value ∧
    o.writes = answerWrites n (cutAddr n x (af x)) (lamAddr n x (af x)) ∪
        {Loc.word (tableAddr n x (af x)), Loc.word (tableAddr n (af x) x),
          Loc.real (lamAddr n (af x) x)} ∧
    (∀ ℓ ∈ o.reads, QR n (la + k) x lb (rf x) (af x) ℓ) ∧
    o.work ≤ WP + 6 ∧ o.depth ≤ DP + 6
  have hthread : ∀ k, ∃ o, ∀ hk : k < m,
      Runs (machine P) algorithms (.call pMergeQuery [.read (eOrd (.var 0 + .var 3)), .var 2]) σ
        (Function.update vars 3 (((0 : ℕ) : ℤ) + k)) o ∧ TP k (LA[k]'hk) o := by
    intro k
    by_cases hk : k < m
    swap
    · exact ⟨⟨σ, vars, ∅, ∅, 0, 0⟩, fun h => absurd h hk⟩
    set x := LA[k]'hk with hxdef
    have hxm : x ∈ LA := List.getElem_mem hk
    set vt := Function.update vars 3 (((0 : ℕ) : ℤ) + k)
    set St : Finset Loc := {Loc.word 0, Loc.word (ordAddr n (la + k))}
    have h0S : Loc.word 0 ∈ St := by simp [St]
    have v0 : EvalTo (machine P) σ vt (.var 0) (la : ℤ) St :=
      evalTo_natVar (by simp [vt, vars, frame]) (bW _ (by
        unfold roundsBase cutBase treeBase; nlinarith))
    have v3 : EvalTo (machine P) σ vt (.var 3) (k : ℤ) St :=
      evalTo_natVar (by simp [vt]) (bW _ (by unfold roundsBase cutBase treeBase; nlinarith))
    have v2 : EvalTo (machine P) σ vt (.var 2) (lb : ℤ) St :=
      evalTo_natVar (by simp [vt, vars, frame]) (bW _ (by
        unfold roundsBase cutBase treeBase; nlinarith))
    have vO := evalTo_eOrd hσ.1 h0S hW (evalTo_natAdd v0 v3 (bW _ (by
      unfold roundsBase cutBase treeBase; nlinarith))) (by omega)
    have vR : EvalTo (machine P) σ vt (.read (eOrd (.var 0 + .var 3))) ((x : ℕ) : ℤ) St :=
      evalTo_natRead vO (bW _ (by
        have := ordAddr_lt (n := n) (i := la + k) (by omega)
        have := treeBase_le_cutBase (n := n); have := cutBase_le_roundsBase (n := n); omega)) (by simp [St]) (hord.2.2 k hk) (bW _ (by
        have := x.2; have := table_lt_treeBase (n := n); have := treeBase_le_cutBase (n := n)
        have := cutBase_le_roundsBase (n := n); nlinarith))
    have hargs := evalListTo_cons vR (evalListTo_cons v2 evalListTo_nil)
    obtain ⟨o, ho, hq⟩ := spec_call_halts (Q := fun o => TP k x o) hargs
      (query_spec P σ x (af x) lb (rf x) hσ (hxa x hxm) hlb (hrf x hxm) (hro x hxm) (htr x hxm))
      (by
        intro o ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9⟩ r hr
        have hb := hbd x (af x) (hxa x hxm)
        refine ⟨q1, q2, q3, q4, q5, q6, ?_, by simp only; omega, by simp only; omega⟩
        intro ℓ hℓ
        simp only [Finset.mem_union] at hℓ
        rcases hℓ with h | h
        · have := hr h
          simp only [St, Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with h' | h'
          · exact Or.inl h'
          · exact Or.inr (Or.inl h')
        · have := q7 h
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with h' | h' | h' | h'
          · exact Or.inl h'
          · exact Or.inr (Or.inr (Or.inl h'))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
          · exact Or.inr (Or.inr (Or.inr (Or.inr h'))))
    exact ⟨o, fun _ => ⟨ho, hq⟩⟩
  choose g hg using hthread
  have hgk : ∀ k (hk : k < m), TP k (LA[k]'hk) (g k) := fun k hk => (hg k hk).2
  have hLAB : ∀ y ∈ LA, ∀ z ∈ LB, (y : ℕ) ≠ (z : ℕ) := fun y hy z hz h => by
    have h1 : y ∈ LA.toFinset := List.mem_toFinset.2 hy
    have h2 : z ∈ LB.toFinset := List.mem_toFinset.2 hz
    rw [← Fin.ext h] at h2; exact Finset.disjoint_left.1 hdisj h1 h2
  have hc : ((List.range m).map g).Pairwise Compatible := by
    rw [List.pairwise_map]
    refine (List.pairwise_lt_range (n := m)).imp_of_mem ?_
    intro a b ha hb hab
    have ha' := List.mem_range.1 ha; have hb' := List.mem_range.1 hb
    obtain ⟨-, -, -, -, -, wa, ra, -, -⟩ := hgk a ha'
    obtain ⟨-, -, -, -, -, wb, rb, -, -⟩ := hgk b hb'
    have hxm : LA[a] ∈ LA := List.getElem_mem ha'
    have hym : LA[b] ∈ LA := List.getElem_mem hb'
    have hne : ((LA[a] : Fin n) : ℕ) ≠ ((LA[b] : Fin n) : ℕ) := fun h => by
      have := (hnd.getElem_inj_iff).1 (Fin.ext h); omega
    have h1 := hLAB _ hxm _ (haf _ hym)
    have h2 := hLAB _ hym _ (haf _ hxm)
    refine ⟨Finset.disjoint_left.2 fun ℓ p q => ?_, Finset.disjoint_left.2 fun ℓ p q => ?_,
      Finset.disjoint_left.2 fun ℓ p q => ?_⟩
    · rw [wa] at p; rw [wb] at q
      exact qw_qw (LA[a]).2 (af _).2 (LA[b]).2 (af _).2 hne h1 (Ne.symm h2) (qw_of_mem p)
        (qw_of_mem q)
    · rw [wa] at p
      exact qw_qr (LA[a]).2 (af _).2 (LA[b]).2 (af _).2 (by omega) hlb (hrf _ hym) hne
        (Ne.symm h2) (qw_of_mem p) (rb ℓ q)
    · rw [wb] at q
      exact qw_qr (LA[b]).2 (af _).2 (LA[a]).2 (af _).2 (by omega) hlb (hrf _ hxm) (Ne.symm hne)
        (Ne.symm h1) (qw_of_mem q) (ra ℓ p)
  have hlo := evalTo_natConst (M := machine P) (σ := σ) (vars := vars) (S := ∅) 0 (Nat.zero_le _)
  have hhi : EvalTo (machine P) σ vars (.var 1) (m : ℤ) ∅ :=
    evalTo_natVar (by simp [vars, frame]) (bW _ (by unfold roundsBase cutBase treeBase; nlinarith))
  have hm : ((m : ℤ) - ((0 : ℕ) : ℤ)).toNat = m := by simp
  refine spec_of_halts (body := mergeQueriesBody) rfl ?_
  refine spec_parFor (i := 3) (a := ((0 : ℕ) : ℤ)) (b := (m : ℤ)) hlo hhi g ?_ (by rw [hm]; exact hc) ?_
  · intro k hk; rw [hm] at hk; exact (hg k hk).1
  intro r hr
  rw [hm]
  set outs := (List.range m).map g with houts
  have hdw : outs.Pairwise (fun o o' => Disjoint o.writes o'.writes) :=
    compatible_pairwise_disjoint hc
  have hmemo : ∀ o ∈ outs, ∃ k, ∃ hk : k < m, o = g k := by
    intro o ho; rw [houts, List.mem_map] at ho
    obtain ⟨k, hk, rfl⟩ := ho; exact ⟨k, List.mem_range.1 hk, rfl⟩
  have hgin : ∀ k < m, g k ∈ outs := fun k hk => List.mem_map_of_mem (List.mem_range.2 hk)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx a ha
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    have hae : a = af LA[k] := by
      rw [hroot _ hx] at ha; exact Fin.ext (by exact_mod_cast ha.symm)
    subst hae
    obtain ⟨t1, t2, t3, t4, t5, t6, -, -, -⟩ := hgk k hk
    have hP1 := hP LA[k] (af LA[k]) (hxa _ hx)
    have hcut : cutAt n (parStore σ outs).mem (cutAddr n LA[k] (af LA[k])) = (P LA[k] (af LA[k])).cut := by
      ext w
      rw [mem_cutAt, parStore_mem_of _ outs σ hdw (g k) (hgin k hk) (by
        rw [t6]; exact Finset.mem_union_left _ (Finset.mem_insert_of_mem
          (Finset.mem_image.2 ⟨w, Finset.mem_range.2 w.2, rfl⟩))), t3 w]
      split_ifs with hw <;> simp [hw]
    have hlam := (lam_eq_of_isMincut F hP1.1)
    refine ⟨LA[k], by simp, af LA[k], by simp, ?_, ?_, ?_, ?_, ?_⟩
    · show (parStore σ outs).mem _ = _
      rw [parStore_mem_of _ outs σ hdw (g k) (hgin k hk) (by rw [t6]; simp), t1]
    · show (parStore σ outs).mem _ = _
      rw [parStore_mem_of _ outs σ hdw (g k) (hgin k hk) (by rw [t6]; simp), t2]
    · show IsMincut F _ _ (cutAt n (parStore σ outs).mem _)
      rw [hcut]; exact hP1.1
    · show (parStore σ outs).rmem _ = _
      rw [parStore_rmem_of _ outs σ hdw (g k) (hgin k hk) (by
        rw [t6]; exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)), t4, hP1.2, hlam]
    · show (parStore σ outs).rmem _ = _
      rw [parStore_rmem_of _ outs σ hdw (g k) (hgin k hk) (by rw [t6]; simp), t5, hP1.2, hlam]
  · intro ℓ hℓ
    have hℓ' : ℓ ∈ outs.foldl (fun w o => w ∪ o.writes) ∅ := hℓ
    rcases (mem_foldl_union (fun o : Outcome ℝ => o.writes) ℓ outs ∅).1 hℓ' with h | ⟨o', ho', h⟩
    · simp at h
    obtain ⟨k, hk, rfl⟩ := hmemo o' ho'
    have hxm : LA[k] ∈ LA := List.getElem_mem hk
    have t6 := (hgk k hk).2.2.2.2.2.1
    rw [t6] at h
    exact ⟨_, hxm, _, haf _ hxm, hroot _ hxm, qw_of_mem h⟩
  · intro ℓ hℓ
    have hℓ' : ℓ ∈ outs.foldl (fun w o => w ∪ o.reads) r := hℓ
    rcases (mem_foldl_union (fun o : Outcome ℝ => o.reads) ℓ outs r).1 hℓ' with h | ⟨o', ho', h⟩
    · simpa using hr h
    obtain ⟨k, hk, rfl⟩ := hmemo o' ho'
    have hxm : LA[k] ∈ LA := List.getElem_mem hk
    have hn0 : 0 < n := by have := (LA[k]).2; omega
    rcases (hgk k hk).2.2.2.2.2.2.1 ℓ h with h | h | h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨la + k, by omega, h⟩)
    · exact Or.inr ⟨_, hxm, Or.inr (Or.inl h)⟩
    · exact Or.inr ⟨_, hxm, Or.inl ⟨rf _, hrf _ hxm, 0, hn0, h⟩⟩
    · exact Or.inr ⟨_, hxm, Or.inr (Or.inr ⟨_, haf _ hxm, h⟩)⟩
  · show (outs.map Outcome.work).sum + 1 ≤ m * (WP + 7) + 7
    have hs : (outs.map Outcome.work).sum ≤ (outs.map Outcome.work).length • (WP + 6) :=
      List.sum_le_card_nsmul _ _ (by
        intro w hw; rw [List.mem_map] at hw; obtain ⟨o', ho', rfl⟩ := hw
        obtain ⟨k, hk, rfl⟩ := hmemo o' ho'; exact (hgk k hk).2.2.2.2.2.2.2.1)
    have hl' : (outs.map Outcome.work).length = m := by simp [houts]
    rw [hl', smul_eq_mul] at hs
    have := Nat.mul_le_mul_left m (show WP + 6 ≤ WP + 7 by omega); omega
  · show (outs.map Outcome.depth).foldr max 0 + 1 ≤ DP + 7
    have : (outs.map Outcome.depth).foldr max 0 ≤ DP + 6 := by
      apply foldr_max_le
      intro d hd; rw [List.mem_map] at hd
      obtain ⟨o', ho', rfl⟩ := hd; obtain ⟨k, hk, rfl⟩ := hmemo o' ho'
      exact (hgk k hk).2.2.2.2.2.2.2.2
    omega
