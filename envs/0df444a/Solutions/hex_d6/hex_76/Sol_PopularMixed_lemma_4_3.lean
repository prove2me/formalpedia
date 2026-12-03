-- Prove2me | solution 1 for PopularMixed.lemma_4_3
-- status  : ACCEPTED   (prove)
-- author  : @sockpaprika
-- created : 2026-12-03T05:42:26.408723+00:00
-- url     : https://prove2.me/submissions/0bab36fc-bd0c-4cfe-9136-027dda802b5a

import Mathlib
import Definitions.hex_27.hex_b5.Def_PopularMixed_Model
import Definitions.hex_d4.hex_09.Def_PopularMixed_Fractional
import Definitions.hex_55.hex_ea.Def_PopularMixed_Double

open PopularMixed

private theorem eraseGuard {I : Type*} [Fintype I] (x : I → ℝ) (ok cmp : I → Prop)
    [DecidablePred ok] [DecidablePred cmp] (off : ∀ j, ¬ok j → x j = 0) :
    (∑ j ∈ Finset.univ.filter (fun j => ok j ∧ cmp j), x j) =
      ∑ j, if cmp j then x j else 0 := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  by_cases ho : ok j <;> simp [ho, off]

private theorem onlyOk {I : Type*} [Fintype I] (x : I → ℝ) (ok : I → Prop)
    [DecidablePred ok] (off : ∀ j, ¬ok j → x j = 0) :
    (∑ j ∈ Finset.univ.filter ok, x j) = ∑ j, x j := by
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl (fun j _ => by by_cases h : ok j <;> simp [h, off])


private theorem rowParts {I : Type*} [Fintype I] [DecidableEq I] (x : I → ℝ) (r : I → ℕ)
    (ok : I → Prop) [DecidablePred ok] (off : ∀ j, ¬ok j → x j = 0)
    (i : I) (uniq : ∀ j, ok j → r j = r i → j = i) :
    (∑ j ∈ Finset.univ.filter (fun j => ok j ∧ r j < r i), x j) +
    (∑ j ∈ Finset.univ.filter (fun j => ok j ∧ r i < r j), x j) + x i = ∑ j, x j := by
  simp_rw [eraseGuard x ok _ off]
  have hx : x i = ∑ j, if i = j then x j else 0 := by simp
  rw [hx, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases he : i = j
  · simp [he]
  · rcases lt_trichotomy (r i) (r j) with h | h | h
    · simp [he,h,h.not_gt]
    · have ho : ¬ok j := fun hj => he (uniq j hj h.symm).symm
      simp [he,off j ho]
    · simp [he,h,h.not_gt]

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
private theorem inDouble (G : Instance A B) (u v) : (u,v) ∈ G.double.E ↔ G.dAdj u v := by
  change _ ∈ Finset.univ.filter _ ↔ _
  rw [Finset.mem_filter]; simp
private theorem normalA (G : Instance A B) (x : A → B → ℝ) (hx : G.InMG x) (a : A) (b : B) (h : (a,b) ∈ G.E) :
    G.voteA x a (some b) = 2 * (∑ j ∈ Finset.univ.filter (fun j => (a,j) ∈ G.E ∧ G.rankA a j < G.rankA a b), x a j) + x a b - 1 := by
  have hp := rowParts (x a) (G.rankA a) (fun j => (a,j) ∈ G.E) (hx.2.1 a) b (fun j hj => G.rankA_inj a j b hj h)
  unfold Instance.voteA lrA; linarith only [hp]
private theorem normalB (G : Instance A B) (x : A → B → ℝ) (hx : G.InMG x) (b : B) (a : A) (h : (a,b) ∈ G.E) :
    G.voteB x b (some a) = 2 * (∑ i ∈ Finset.univ.filter (fun i => (i,b) ∈ G.E ∧ G.rankB b i < G.rankB b a), x i b) + x a b - 1 := by
  have hp := rowParts (fun i => x i b) (G.rankB b) (fun i => (i,b) ∈ G.E) (fun i => hx.2.1 i b) a (fun i hi => G.rankB_inj b i a hi h)
  unfold Instance.voteB lrB; linarith only [hp]


private theorem projMG {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (G : Instance A B) (z : A ⊕ B → B ⊕ A → ℝ) (hz : G.double.InMG z) : G.InMG (hMap z) := by
  classical
  have row u := hz.2.2.1 u; have col v := hz.2.2.2 v
  simp only [Fintype.sum_sum_type] at row col
  refine ⟨fun a b => div_nonneg (add_nonneg (hz.1 ..) (hz.1 ..)) (by norm_num),?_,?_,?_⟩
  · intro a b off
    have h0 : (Sum.inl a,Sum.inl b) ∉ G.double.E := fun h => off ((inDouble _ _ _).mp h)
    have h1 : (Sum.inr b,Sum.inr a) ∉ G.double.E := fun h => off ((inDouble _ _ _).mp h)
    simp [hMap,hz.2.1 _ _ h0,hz.2.1 _ _ h1]
  · intro a; simp only [hMap, ← Finset.sum_div,Finset.sum_add_distrib]
    linarith only [row (.inl a),col (.inr a),Finset.sum_nonneg (s := Finset.univ) (fun i _ => hz.1 (.inl a) (.inr i)),
      Finset.sum_nonneg (s := Finset.univ) (fun i _ => hz.1 (.inl i) (.inr a))]
  · intro b; simp only [hMap, ← Finset.sum_div,Finset.sum_add_distrib]
    linarith only [row (.inr b),col (.inl b),Finset.sum_nonneg (s := Finset.univ) (fun j _ => hz.1 (.inr b) (.inl j)),
      Finset.sum_nonneg (s := Finset.univ) (fun j _ => hz.1 (.inr j) (.inl b))]

private theorem finishVote {I J : Type*} [Fintype I] [Fintype J]
    (q : I → Prop) [DecidablePred q] (v : I → ℝ) (s : J → Prop) [DecidablePred s] (w : J → ℝ) (u : J)
    (iffTwin : ∀ j, s j ↔ j = u ∧ ∀ i, ¬q i) (absent : ℝ) :
    ((∑ i, if q i then v i else 0) + ∑ j, if s j then w j else 0) +
      (if (∀ i, ¬q i) ∧ (∀ j, ¬s j) then absent else 0) =
      (∑ i, if q i then v i else 0) + (if ∀ i, ¬q i then w u else 0) := by
  classical
  simp_rw [iffTwin]; by_cases h : ∀ i, ¬q i <;> simp [h]

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
private theorem drealAinl (G : Instance A B) (z : A ⊕ B → B ⊕ A → ℝ) (hz : G.double.InMG z) (a : A) (b : B) (h : (a,b) ∈ G.E) :
    G.double.voteA z (Sum.inl a) (some (Sum.inl b)) = 2 * (∑ k ∈ Finset.univ.filter (fun k => (a,k) ∈ G.E ∧ G.rankA a k < G.rankA a b), z (Sum.inl a) (Sum.inl k)) + z (Sum.inl a) (Sum.inl b) - 1 := by
  have hd : ((Sum.inl a),(Sum.inl b)) ∈ G.double.E := (inDouble _ _ _).mpr h
  rw [normalA _ _ hz _ _ hd]
  simp only [Finset.sum_filter,Fintype.sum_sum_type,inDouble]
  simp [Instance.double,Instance.dAdj,Instance.dRankA,(G.rankA_lt_topA a b).not_gt]
  <;> rfl
private theorem dtwinAinl (G : Instance A B) (z : A ⊕ B → B ⊕ A → ℝ) (hz : G.double.InMG z) (a : A) :
    G.double.voteA z (Sum.inl a) (some (Sum.inr a)) ≤ ∑ k, z (Sum.inl a) (Sum.inl k) := by
  have hd : ((Sum.inl a),(Sum.inr a)) ∈ G.double.E := (inDouble _ _ _).mpr rfl
  rw [normalA _ _ hz _ _ hd]
  simp only [Finset.sum_filter,Fintype.sum_sum_type,inDouble]
  simp [Instance.double,Instance.dAdj,Instance.dRankA,G.rankA_lt_topA]
  have row := hz.2.2.1 (Sum.inl a)
  rw [Fintype.sum_sum_type] at row
  have part : (∑ k, if (a,k) ∈ G.E then z (Sum.inl a) (Sum.inl k) else 0) ≤ ∑ k, z (Sum.inl a) (Sum.inl k) := by
    apply Finset.sum_le_sum; intro k _; split <;> first | exact le_rfl | exact hz.1 ..
  have twin : z (Sum.inl a) (Sum.inr a) ≤ ∑ k, z (Sum.inl a) (Sum.inr k) := Finset.single_le_sum (s := Finset.univ) (f := fun k : A => z (Sum.inl a) (Sum.inr k)) (fun i _ => hz.1 ..) (Finset.mem_univ a)
  linarith only [part,row,twin]
private theorem drealAinr (G : Instance A B) (z : A ⊕ B → B ⊕ A → ℝ) (hz : G.double.InMG z) (b : B) (a : A) (h : (a,b) ∈ G.E) :
    G.double.voteA z (Sum.inr b) (some (Sum.inr a)) = 2 * (∑ k ∈ Finset.univ.filter (fun k => (k,b) ∈ G.E ∧ G.rankB b k < G.rankB b a), z (Sum.inr b) (Sum.inr k)) + z (Sum.inr b) (Sum.inr a) - 1 := by
  have hd : ((Sum.inr b),(Sum.inr a)) ∈ G.double.E := (inDouble _ _ _).mpr h
  rw [normalA _ _ hz _ _ hd]
  simp only [Finset.sum_filter,Fintype.sum_sum_type,inDouble]
  simp [Instance.double,Instance.dAdj,Instance.dRankA,(G.rankB_lt_topB b a).not_gt]
  <;> rfl
private theorem dtwinAinr (G : Instance A B) (z : A ⊕ B → B ⊕ A → ℝ) (hz : G.double.InMG z) (b : B) :
    G.double.voteA z (Sum.inr b) (some (Sum.inl b)) ≤ ∑ k, z (Sum.inr b) (Sum.inr k) := by
  have hd : ((Sum.inr b),(Sum.inl b)) ∈ G.double.E := (inDouble _ _ _).mpr rfl
  rw [normalA _ _ hz _ _ hd]
  simp only [Finset.sum_filter,Fintype.sum_sum_type,inDouble]
  simp [Instance.double,Instance.dAdj,Instance.dRankA,G.rankB_lt_topB]
  have row := hz.2.2.1 (Sum.inr b)
  rw [Fintype.sum_sum_type] at row
  have part : (∑ k, if (k,b) ∈ G.E then z (Sum.inr b) (Sum.inr k) else 0) ≤ ∑ k, z (Sum.inr b) (Sum.inr k) := by
    apply Finset.sum_le_sum; intro k _; split <;> first | exact le_rfl | exact hz.1 ..
  have twin : z (Sum.inr b) (Sum.inl b) ≤ ∑ k, z (Sum.inr b) (Sum.inl k) := Finset.single_le_sum (s := Finset.univ) (f := fun k : B => z (Sum.inr b) (Sum.inl k)) (fun i _ => hz.1 ..) (Finset.mem_univ b)
  linarith only [part,row,twin]
private theorem drealBinl (G : Instance A B) (z : A ⊕ B → B ⊕ A → ℝ) (hz : G.double.InMG z) (b : B) (a : A) (h : (a,b) ∈ G.E) :
    G.double.voteB z (Sum.inl b) (some (Sum.inl a)) = 2 * (∑ k ∈ Finset.univ.filter (fun k => (k,b) ∈ G.E ∧ G.rankB b k < G.rankB b a), z (Sum.inl k) (Sum.inl b)) + z (Sum.inl a) (Sum.inl b) - 1 := by
  have hd : ((Sum.inl a),(Sum.inl b)) ∈ G.double.E := (inDouble _ _ _).mpr h
  rw [normalB _ _ hz _ _ hd]
  simp only [Finset.sum_filter,Fintype.sum_sum_type,inDouble]
  simp [Instance.double,Instance.dAdj,Instance.dRankB,(G.rankB_lt_topB b a).not_gt]
  <;> rfl
private theorem dtwinBinl (G : Instance A B) (z : A ⊕ B → B ⊕ A → ℝ) (hz : G.double.InMG z) (b : B) :
    G.double.voteB z (Sum.inl b) (some (Sum.inr b)) ≤ ∑ k, z (Sum.inl k) (Sum.inl b) := by
  have hd : ((Sum.inr b),(Sum.inl b)) ∈ G.double.E := (inDouble _ _ _).mpr rfl
  rw [normalB _ _ hz _ _ hd]
  simp only [Finset.sum_filter,Fintype.sum_sum_type,inDouble]
  simp [Instance.double,Instance.dAdj,Instance.dRankB,G.rankB_lt_topB]
  have row := hz.2.2.2 (Sum.inl b)
  rw [Fintype.sum_sum_type] at row
  have part : (∑ k, if (k,b) ∈ G.E then z (Sum.inl k) (Sum.inl b) else 0) ≤ ∑ k, z (Sum.inl k) (Sum.inl b) := by
    apply Finset.sum_le_sum; intro k _; split <;> first | exact le_rfl | exact hz.1 ..
  have twin : z (Sum.inr b) (Sum.inl b) ≤ ∑ k, z (Sum.inr k) (Sum.inl b) := Finset.single_le_sum (s := Finset.univ) (f := fun k : B => z (Sum.inr k) (Sum.inl b)) (fun i _ => hz.1 ..) (Finset.mem_univ b)
  linarith only [part,row,twin]
private theorem drealBinr (G : Instance A B) (z : A ⊕ B → B ⊕ A → ℝ) (hz : G.double.InMG z) (a : A) (b : B) (h : (a,b) ∈ G.E) :
    G.double.voteB z (Sum.inr a) (some (Sum.inr b)) = 2 * (∑ k ∈ Finset.univ.filter (fun k => (a,k) ∈ G.E ∧ G.rankA a k < G.rankA a b), z (Sum.inr k) (Sum.inr a)) + z (Sum.inr b) (Sum.inr a) - 1 := by
  have hd : ((Sum.inr b),(Sum.inr a)) ∈ G.double.E := (inDouble _ _ _).mpr h
  rw [normalB _ _ hz _ _ hd]
  simp only [Finset.sum_filter,Fintype.sum_sum_type,inDouble]
  simp [Instance.double,Instance.dAdj,Instance.dRankB,(G.rankA_lt_topA a b).not_gt]
  <;> rfl
private theorem dtwinBinr (G : Instance A B) (z : A ⊕ B → B ⊕ A → ℝ) (hz : G.double.InMG z) (a : A) :
    G.double.voteB z (Sum.inr a) (some (Sum.inl a)) ≤ ∑ k, z (Sum.inr k) (Sum.inr a) := by
  have hd : ((Sum.inl a),(Sum.inr a)) ∈ G.double.E := (inDouble _ _ _).mpr rfl
  rw [normalB _ _ hz _ _ hd]
  simp only [Finset.sum_filter,Fintype.sum_sum_type,inDouble]
  simp [Instance.double,Instance.dAdj,Instance.dRankB,G.rankA_lt_topA]
  have row := hz.2.2.2 (Sum.inr a)
  rw [Fintype.sum_sum_type] at row
  have part : (∑ k, if (a,k) ∈ G.E then z (Sum.inr k) (Sum.inr a) else 0) ≤ ∑ k, z (Sum.inr k) (Sum.inr a) := by
    apply Finset.sum_le_sum; intro k _; split <;> first | exact le_rfl | exact hz.1 ..
  have twin : z (Sum.inl a) (Sum.inr a) ≤ ∑ k, z (Sum.inl k) (Sum.inr a) := Finset.single_le_sum (s := Finset.univ) (f := fun k : A => z (Sum.inl k) (Sum.inr a)) (fun i _ => hz.1 ..) (Finset.mem_univ a)
  linarith only [part,row,twin]
private theorem pairA (G : Instance A B) (z : A ⊕ B → B ⊕ A → ℝ) (hz : G.double.InMG z) (a : A) (b : B) (h : (a,b) ∈ G.E) :
    G.double.voteA z (Sum.inl a) (some (Sum.inl b)) + G.double.voteB z (Sum.inr a) (some (Sum.inr b)) = 2 * G.voteA (hMap z) a (some b) := by
  rw [drealAinl _ _ hz _ _ h, drealBinr _ _ hz _ _ h,normalA _ _ (projMG _ _ hz) _ _ h]
  simp only [hMap,← Finset.sum_div,Finset.sum_add_distrib]; ring
private theorem lastA (G : Instance A B) (z : A ⊕ B → B ⊕ A → ℝ) (hz : G.double.InMG z) (a : A) :
    G.double.voteA z (Sum.inl a) (some (.inr a)) + G.double.voteB z (Sum.inr a) (some (.inl a)) ≤ 2 * G.voteA (hMap z) a none := by
  have eq : G.voteA (hMap z) a none = ∑ b, hMap z a b := onlyOk _ _ (fun b => (projMG _ _ hz).2.1 a b)
  rw [eq]; simp only [hMap, ← Finset.sum_div,Finset.sum_add_distrib]
  linarith only [dtwinAinl _ _ hz a,dtwinBinr _ _ hz a]
private theorem pairB (G : Instance A B) (z : A ⊕ B → B ⊕ A → ℝ) (hz : G.double.InMG z) (a : A) (b : B) (h : (a,b) ∈ G.E) :
    G.double.voteB z (Sum.inl b) (some (Sum.inl a)) + G.double.voteA z (Sum.inr b) (some (Sum.inr a)) = 2 * G.voteB (hMap z) b (some a) := by
  rw [drealBinl _ _ hz _ _ h, drealAinr _ _ hz _ _ h,normalB _ _ (projMG _ _ hz) _ _ h]
  simp only [hMap,← Finset.sum_div,Finset.sum_add_distrib]; ring
private theorem lastB (G : Instance A B) (z : A ⊕ B → B ⊕ A → ℝ) (hz : G.double.InMG z) (b : B) :
    G.double.voteB z (Sum.inl b) (some (.inr b)) + G.double.voteA z (Sum.inr b) (some (.inl b)) ≤ 2 * G.voteB (hMap z) b none := by
  have eq : G.voteB (hMap z) b none = ∑ a, hMap z a b := onlyOk _ _ (fun a => (projMG _ _ hz).2.1 a b)
  rw [eq]; simp only [hMap, ← Finset.sum_div,Finset.sum_add_distrib]
  linarith only [dtwinBinl _ _ hz b,dtwinAinr _ _ hz b]

theorem solution {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (G : Instance A B)
    (z : A ⊕ B → B ⊕ A → ℝ) (hz : G.double.InPG z) :
    G.InPG (hMap z) := by
  classical
  refine ⟨projMG G z hz.1,?_⟩
  intro S hm
  let L : A ⊕ B → B ⊕ A → Prop
    | .inl a, .inl b => (a,b) ∈ S
    | .inr b, .inr a => (a,b) ∈ S
    | .inl a, .inr c => a = c ∧ ∀ b, (a,b) ∉ S
    | .inr b, .inl d => b = d ∧ ∀ a, (a,b) ∉ S
  let M := Finset.univ.filter (fun p : (A ⊕ B) × (B ⊕ A) => L p.1 p.2)
  have mem (u v) : (u,v) ∈ M ↔ L u v := by simp [M]
  have adj (u v) : (u,v) ∈ G.double.E ↔ G.dAdj u v := by simp [Instance.double]
  have sameA (a : A) (b d : B) (hb : (a,b) ∈ S) (hd : (a,d) ∈ S) : b = d := congrArg Prod.snd (hm.2.1 _ hb _ hd rfl)
  have sameB (b : B) (a c : A) (ha : (a,b) ∈ S) (hc : (c,b) ∈ S) : a = c := congrArg Prod.fst (hm.2.2 _ ha _ hc rfl)
  have matching : G.double.IsMatching M := by
    refine ⟨?_,?_,?_⟩
    · rintro ⟨u,v⟩ h; apply (adj _ _).mpr; have h' := (mem _ _).mp h
      cases u <;> cases v <;> simp only [L, Instance.dAdj] at * <;> first | exact hm.1 h' | exact h'.1
    · rintro ⟨u,v⟩ h ⟨_,w⟩ h' rfl
      have hv := (mem _ _).mp h; have hw := (mem _ _).mp h'
      refine Prod.ext rfl ?_; change v = w
      cases u <;> cases v <;> cases w <;> simp only [L,Sum.inl.injEq,Sum.inr.injEq] at hv hw ⊢ <;> grind
    · rintro ⟨u,v⟩ h ⟨w,_⟩ h' rfl
      have hu := (mem _ _).mp h; have hw := (mem _ _).mp h'
      refine Prod.ext ?_ rfl; change u = w
      cases u <;> cases v <;> cases w <;> simp only [L,Sum.inl.injEq,Sum.inr.injEq] at hu hw ⊢ <;> grind
  have finAinl (a : A) : G.double.voteAM z (Sum.inl a) M =
      (∑ b, if (a,b) ∈ S then G.double.voteA z (Sum.inl a) (some (Sum.inl b)) else 0) +
      if ∀ b, (a,b) ∉ S then G.double.voteA z (Sum.inl a) (some (Sum.inr a)) else 0 := by
    have real (b : B) : ((Sum.inl a),(Sum.inl b)) ∈ M ↔ (a,b) ∈ S := mem _ _
    have self (i : A) : ((Sum.inl a),(Sum.inr i)) ∈ M ↔ i = a ∧ ∀ b, (a,b) ∉ S := by
      rw [mem]; change (a = i ∧ ∀ b, (a,b) ∉ S) ↔ _
      constructor <;> rintro ⟨rfl,h⟩ <;> exact ⟨rfl,h⟩
    have hh := finishVote (fun b : B => (a,b) ∈ S) (fun b => G.double.voteA z (Sum.inl a) (some (Sum.inl b)))
      (fun i : A => ((Sum.inl a),(Sum.inr i)) ∈ M) (fun i => G.double.voteA z (Sum.inl a) (some (Sum.inr i))) _ self (G.double.voteA z (Sum.inl a) none)
    simpa only [Instance.voteAM,Finset.sum_filter,Fintype.sum_sum_type,Sum.forall,real] using hh
  have finAinr (b : B) : G.double.voteAM z (Sum.inr b) M =
      (∑ a, if (a,b) ∈ S then G.double.voteA z (Sum.inr b) (some (Sum.inr a)) else 0) +
      if ∀ a, (a,b) ∉ S then G.double.voteA z (Sum.inr b) (some (Sum.inl b)) else 0 := by
    have real (a : A) : ((Sum.inr b),(Sum.inr a)) ∈ M ↔ (a,b) ∈ S := mem _ _
    have self (i : B) : ((Sum.inr b),(Sum.inl i)) ∈ M ↔ i = b ∧ ∀ a, (a,b) ∉ S := by
      rw [mem]; change (b = i ∧ ∀ a, (a,b) ∉ S) ↔ _
      constructor <;> rintro ⟨rfl,h⟩ <;> exact ⟨rfl,h⟩
    have hh := finishVote (fun a : A => (a,b) ∈ S) (fun a => G.double.voteA z (Sum.inr b) (some (Sum.inr a)))
      (fun i : B => ((Sum.inr b),(Sum.inl i)) ∈ M) (fun i => G.double.voteA z (Sum.inr b) (some (Sum.inl i))) _ self (G.double.voteA z (Sum.inr b) none)
    simpa only [Instance.voteAM,Finset.sum_filter,Fintype.sum_sum_type,Sum.forall,real,add_comm (∑ i : B, _),and_comm] using hh
  have finBinl (b : B) : G.double.voteBM z (Sum.inl b) M =
      (∑ a, if (a,b) ∈ S then G.double.voteB z (Sum.inl b) (some (Sum.inl a)) else 0) +
      if ∀ a, (a,b) ∉ S then G.double.voteB z (Sum.inl b) (some (Sum.inr b)) else 0 := by
    have real (a : A) : ((Sum.inl a),(Sum.inl b)) ∈ M ↔ (a,b) ∈ S := mem _ _
    have self (i : B) : ((Sum.inr i),(Sum.inl b)) ∈ M ↔ i = b ∧ ∀ a, (a,b) ∉ S := by
      rw [mem]; change (i = b ∧ ∀ a, (a,i) ∉ S) ↔ _
      constructor <;> rintro ⟨rfl,h⟩ <;> exact ⟨rfl,h⟩
    have hh := finishVote (fun a : A => (a,b) ∈ S) (fun a => G.double.voteB z (Sum.inl b) (some (Sum.inl a)))
      (fun i : B => ((Sum.inr i),(Sum.inl b)) ∈ M) (fun i => G.double.voteB z (Sum.inl b) (some (Sum.inr i))) _ self (G.double.voteB z (Sum.inl b) none)
    simpa only [Instance.voteBM,Finset.sum_filter,Fintype.sum_sum_type,Sum.forall,real] using hh
  have finBinr (a : A) : G.double.voteBM z (Sum.inr a) M =
      (∑ b, if (a,b) ∈ S then G.double.voteB z (Sum.inr a) (some (Sum.inr b)) else 0) +
      if ∀ b, (a,b) ∉ S then G.double.voteB z (Sum.inr a) (some (Sum.inl a)) else 0 := by
    have real (b : B) : ((Sum.inr b),(Sum.inr a)) ∈ M ↔ (a,b) ∈ S := mem _ _
    have self (i : A) : ((Sum.inl i),(Sum.inr a)) ∈ M ↔ i = a ∧ ∀ b, (a,b) ∉ S := by
      rw [mem]; change (i = a ∧ ∀ b, (i,b) ∉ S) ↔ _
      constructor <;> rintro ⟨rfl,h⟩ <;> exact ⟨rfl,h⟩
    have hh := finishVote (fun b : B => (a,b) ∈ S) (fun b => G.double.voteB z (Sum.inr a) (some (Sum.inr b)))
      (fun i : A => ((Sum.inl i),(Sum.inr a)) ∈ M) (fun i => G.double.voteB z (Sum.inr a) (some (Sum.inl i))) _ self (G.double.voteB z (Sum.inr a) none)
    simpa only [Instance.voteBM,Finset.sum_filter,Fintype.sum_sum_type,Sum.forall,real,add_comm (∑ i : A, _),and_comm] using hh
  have combinedA (a : A) : G.double.voteAM z (.inl a) M + G.double.voteBM z (.inr a) M ≤ 2 * G.voteAM (hMap z) a S := by
    rw [finAinl,finBinr]; unfold Instance.voteAM
    rw [Finset.sum_filter,mul_add,Finset.mul_sum]
    have hsum := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) (f := fun b : B =>
      (if (a,b) ∈ S then G.double.voteA z (.inl a) (some (.inl b)) else 0) + (if (a,b) ∈ S then G.double.voteB z (.inr a) (some (.inr b)) else 0))
      (g := fun b : B => 2 * (if (a,b) ∈ S then G.voteA (hMap z) a (some b) else 0)) rfl
      (fun b _ => by by_cases h : (a,b) ∈ S <;> simp [h]; try exact pairA G z hz.1 a b (hm.1 h))
    rw [Finset.sum_add_distrib] at hsum
    by_cases h : ∀ b, (a,b) ∉ S
    · simp only [if_pos h]; linarith only [hsum,lastA G z hz.1 a]
    · simp only [if_neg h,mul_zero,add_zero]; exact hsum.le
  have combinedB (b : B) : G.double.voteBM z (.inl b) M + G.double.voteAM z (.inr b) M ≤ 2 * G.voteBM (hMap z) b S := by
    rw [finBinl,finAinr]; unfold Instance.voteBM
    rw [Finset.sum_filter,mul_add,Finset.mul_sum]
    have hsum := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) (f := fun a : A =>
      (if (a,b) ∈ S then G.double.voteB z (.inl b) (some (.inl a)) else 0) + (if (a,b) ∈ S then G.double.voteA z (.inr b) (some (.inr a)) else 0))
      (g := fun a : A => 2 * (if (a,b) ∈ S then G.voteB (hMap z) b (some a) else 0)) rfl
      (fun a _ => by by_cases h : (a,b) ∈ S <;> simp [h]; try exact pairB G z hz.1 a b (hm.1 h))
    rw [Finset.sum_add_distrib] at hsum
    by_cases h : ∀ a, (a,b) ∉ S
    · simp only [if_pos h]; linarith only [hsum,lastB G z hz.1 b]
    · simp only [if_neg h,mul_zero,add_zero]; exact hsum.le
  have hp := hz.2 M matching
  have ha := Finset.sum_le_sum (s := Finset.univ) (fun a _ => combinedA a)
  have hb := Finset.sum_le_sum (s := Finset.univ) (fun b _ => combinedB b)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at ha hb
  simp only [Instance.deltaFrac,Fintype.sum_sum_type] at hp
  unfold Instance.deltaFrac; linarith only [hp,ha,hb]
