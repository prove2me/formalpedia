-- Prove2me | solution 1 for TarskiQuasiFPT.UpperBound.Recursion.lemma_12_tree
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:13:49.214723+00:00
-- url     : https://prove2.me/submissions/f4a912c9-d939-44af-bed5-12b60d8eab6e

import Mathlib
import Definitions.hex_ae.hex_fb.Def_QAlgorithms_Defs_Classical
import Definitions.hex_e3.hex_d6.Def_TarskiQuasiFPT_UpperBound_Grid
import Definitions.hex_ae.hex_3f.Def_TarskiQuasiFPT_UpperBound_QueryComplexity
import Definitions.hex_8a.hex_5e.Def_TarskiQuasiFPT_UpperBound_QueryAnswerSets
import Theorems.hex_f9.hex_bc.Thm_TarskiQuasiFPT_UpperBound_lemma_6
import Theorems.hex_6f.hex_a1.Thm_TarskiQuasiFPT_UpperBound_lemma_11
import Theorems.hex_33.hex_44.Thm_TarskiQuasiFPT_UpperBound_Recursion_safe_pad

set_option autoImplicit false

open QAlgorithms

namespace TarskiQuasiFPT.UpperBound.L12aux

def simThen {ι κ α ι' κ' β : Type*} (φ : ι → ι') (ψ : κ' → κ) (cont : α → DecisionTree ι' κ' β) :
    DecisionTree ι κ α → DecisionTree ι' κ' β
  | .leaf a => cont a
  | .node i next => .node (φ i) (fun r => simThen φ ψ cont (next (ψ r)))

theorem simThen_spec {ι κ α ι' κ' β : Type*} (φ : ι → ι') (ψ : κ' → κ)
    (cont : α → DecisionTree ι' κ' β) (U : DecisionTree ι κ α) (f : ι' → κ') :
    (simThen φ ψ cont U).queries f = U.queries (fun i => ψ (f (φ i))) +
        (cont (U.eval (fun i => ψ (f (φ i))))).queries f ∧
    queriedPoints (simThen φ ψ cont U) f = (queriedPoints U (fun i => ψ (f (φ i)))).map φ ++
        queriedPoints (cont (U.eval (fun i => ψ (f (φ i))))) f := by
  induction U with
  | leaf a => simp [simThen, DecisionTree.queries, DecisionTree.eval, queriedPoints]
  | node i next ih =>
    obtain ⟨h1, h2⟩ := ih (ψ (f (φ i)))
    refine ⟨?_, ?_⟩
    · simp only [simThen, DecisionTree.queries, DecisionTree.eval]
      rw [h1]; omega
    · simp only [simThen, queriedPoints, DecisionTree.eval, List.map_cons, List.cons_append]
      rw [h2]

variable {n k : ℕ}

def σ (F : Finset (Fin k)) (j : Fin F.card) : Fin k := ((F.orderIsoOfFin rfl) j : Fin k)

theorem σ_mem (F : Finset (Fin k)) (j : Fin F.card) : σ F j ∈ F := ((F.orderIsoOfFin rfl) j).2

theorem exists_σ (F : Finset (Fin k)) (i : Fin k) (h : i ∈ F) : ∃ j, σ F j = i :=
  ⟨(F.orderIsoOfFin rfl).symm ⟨i, h⟩, by simp [σ]⟩

def emb (F : Finset (Fin k)) (t : Point n k) (w : Point n F.card) : Point n k :=
  fun i => if h : i ∈ F then w ((F.orderIsoOfFin rfl).symm ⟨i, h⟩) else t i

def prj (F : Finset (Fin k)) (x : Point n k) : Point n F.card := fun j => x (σ F j)

def liftSlice (F : Finset (Fin k)) (t : Point n k) (s' : Slice n F.card) : Slice n k :=
  fun i => if h : i ∈ F then s' ((F.orderIsoOfFin rfl).symm ⟨i, h⟩) else some (t i)

theorem emb_σ (F : Finset (Fin k)) (t : Point n k) (w : Point n F.card) (j : Fin F.card) :
    emb F t w (σ F j) = w j := by
  unfold emb
  rw [dif_pos (σ_mem F j)]
  have e : (⟨σ F j, σ_mem F j⟩ : {x // x ∈ F}) = (F.orderIsoOfFin rfl) j := Subtype.ext rfl
  rw [e, OrderIso.symm_apply_apply]

theorem emb_not (F : Finset (Fin k)) (t : Point n k) (w : Point n F.card) (i : Fin k)
    (h : i ∉ F) : emb F t w i = t i := by
  simp [emb, h]

theorem lift_σ (F : Finset (Fin k)) (t : Point n k) (s' : Slice n F.card) (j : Fin F.card) :
    liftSlice F t s' (σ F j) = s' j := by
  unfold liftSlice
  rw [dif_pos (σ_mem F j)]
  have e : (⟨σ F j, σ_mem F j⟩ : {x // x ∈ F}) = (F.orderIsoOfFin rfl) j := Subtype.ext rfl
  rw [e, OrderIso.symm_apply_apply]

theorem lift_not (F : Finset (Fin k)) (t : Point n k) (s' : Slice n F.card) (i : Fin k)
    (h : i ∉ F) : liftSlice F t s' i = some (t i) := by
  simp [liftSlice, h]

theorem prj_emb (F : Finset (Fin k)) (t : Point n k) (w : Point n F.card) :
    prj F (emb F t w) = w := by
  funext j; simp only [prj, emb_σ]

theorem emb_prj (F : Finset (Fin k)) (t : Point n k) (x : Point n k)
    (hx : ∀ i, i ∉ F → x i = t i) : emb F t (prj F x) = x := by
  funext i
  by_cases h : i ∈ F
  · obtain ⟨j, rfl⟩ := exists_σ F i h
    rw [emb_σ]; rfl
  · rw [emb_not F t _ i h, hx i h]

theorem emb_mono (F : Finset (Fin k)) (t : Point n k) : Monotone (emb (n := n) F t) := by
  intro w w' hw i
  by_cases h : i ∈ F
  · obtain ⟨j, rfl⟩ := exists_σ F i h
    rw [emb_σ, emb_σ]; exact hw j
  · rw [emb_not F t _ i h, emb_not F t _ i h]

open Classical in
noncomputable def ψ (F : Finset (Fin k)) (P : Point n k × Label → Prop) (r : Point n k × Label) :
    Point n F.card × Label :=
  (prj F r.1, if P r then Label.pos else Label.neg)

theorem ψ_mono (F : Finset (Fin k)) (P : Point n k × Label → Prop)
    (hP : ∀ r r' : Point n k × Label, r ≤ r' → P r → P r') : Monotone (ψ F P) := by
  intro r r' hr
  refine Prod.mk_le_mk.2 ⟨fun j => hr.1 (σ F j), ?_⟩
  by_cases h : P r
  · have h' := hP r r' hr h
    simp [h, h']
  · by_cases h' : P r'
    · simp [h, h', Label.neg_lt_pos.le]
    · simp [h, h']

theorem ind_safe (F : Finset (Fin k)) (t : Point n k) (P : Point n k × Label → Prop)
    (hP : ∀ r r' : Point n k × Label, r ≤ r' → P r → P r')
    (g : Point n k → Point n k × Label) (hg : IsSafe g) :
    IsSafe (fun w => ψ F P (g (emb F t w))) := by
  refine ⟨fun w w' hw => ψ_mono F P hP (hg.1 (emb_mono F t hw)), ?_⟩
  intro s'
  obtain ⟨x, ⟨hxs, hxf⟩, huniq⟩ := hg.2 (liftSlice F t s')
  have hxt : ∀ i, i ∉ F → x i = t i := fun i h => hxs i (t i) (lift_not F t s' i h)
  have hex : emb F t (prj F x) = x := emb_prj F t x hxt
  refine ⟨prj F x, ⟨?_, ?_⟩, ?_⟩
  · intro j a ha
    exact hxs (σ F j) a (by rw [lift_σ]; exact ha)
  · intro j hj
    show (prj F (g (emb F t (prj F x))).1) j = prj F x j
    rw [hex]
    exact hxf (σ F j) (by rw [lift_σ]; exact hj)
  · intro w' ⟨hw's, hw'f⟩
    have hs : InSlice (liftSlice F t s') (emb F t w') := by
      intro i a ha
      by_cases h : i ∈ F
      · obtain ⟨j, rfl⟩ := exists_σ F i h
        rw [lift_σ] at ha
        rw [emb_σ]; exact hw's j a ha
      · rw [lift_not F t s' i h] at ha
        rw [emb_not F t _ i h]; exact Option.some_injective _ ha
    have hf : IsSliceFixed g (liftSlice F t s') (emb F t w') := by
      intro i hi
      by_cases h : i ∈ F
      · obtain ⟨j, rfl⟩ := exists_σ F i h
        rw [lift_σ] at hi
        rw [emb_σ]
        exact hw'f j hi
      · rw [lift_not F t s' i h] at hi; exact absurd hi (by simp)
    have := huniq _ ⟨hs, hf⟩
    rw [← this, prj_emb]

theorem slice_query (F : Finset (Fin k)) (hF : F.card ≤ k / 2 - 1) (t : Point n k)
    (P : Point n k × Label → Prop) (hP : ∀ r r' : Point n k × Label, r ≤ r' → P r → P r')
    (B : ℕ)
    (hB : 1 ≤ k / 2 - 1 →
      ∃ U : DecisionTree (Point n (k / 2 - 1)) (Point n (k / 2 - 1) × Label) (Point n (k / 2 - 1)),
        ∀ g : Point n (k / 2 - 1) → Point n (k / 2 - 1) × Label, IsSafe g →
          IsSolution g (U.eval g) ∧ U.queries g ≤ B) :
    ∃ T : DecisionTree (Point n k) (Point n k × Label) Unit,
      ∀ g : Point n k → Point n k × Label, IsSafe g →
        T.queries g ≤ B + 1 ∧ ∃ y ∈ queriedPoints T g, (∀ i, i ∉ F → y i = t i) ∧
          (((∀ i ∈ F, y i ≤ (g y).1 i) ∧ P (g y)) ∨ ((∀ i ∈ F, (g y).1 i ≤ y i) ∧ ¬ P (g y))) := by
  by_cases hF0 : F.card = 0
  · have hFe : F = ∅ := Finset.card_eq_zero.1 hF0
    subst hFe
    refine ⟨.node t (fun _ => .leaf ()), fun g _ => ⟨?_, t, ?_, fun i _ => rfl, ?_⟩⟩
    · simp [DecisionTree.queries]
    · simp [queriedPoints]
    · by_cases h : P (g t)
      · exact Or.inl ⟨by simp, h⟩
      · exact Or.inr ⟨by simp, h⟩
  · obtain ⟨U, hU⟩ := hB (by omega)
    obtain ⟨U', hU'⟩ := Recursion.safe_pad (n := n) (d := F.card) (m := k / 2 - 1)
      (by omega) hF B ⟨U, hU⟩
    refine ⟨simThen (emb F t) (ψ F P) (fun w => .node (emb F t w) (fun _ => .leaf ())) U',
      fun g hg => ?_⟩
    have hs := ind_safe F t P hP g hg
    obtain ⟨hsol, hq⟩ := hU' _ hs
    obtain ⟨h1, h2⟩ := simThen_spec (emb F t) (ψ F P)
      (fun w => .node (emb F t w) (fun _ => .leaf ())) U' g
    set w := U'.eval (fun i => ψ F P (g (emb F t i))) with hw
    refine ⟨?_, emb F t w, ?_, fun i hi => emb_not F t w i hi, ?_⟩
    · rw [h1]; simp only [DecisionTree.queries]; omega
    · rw [h2]; simp [queriedPoints]
    · rcases hsol with ⟨hle, hlab⟩ | ⟨hle, hlab⟩
      · have hPy : P (g (emb F t w)) := by
          by_contra hc
          simp [ψ, hc] at hlab
        refine Or.inl ⟨fun i hi => ?_, hPy⟩
        obtain ⟨j, rfl⟩ := exists_σ F i hi
        rw [emb_σ]; exact hle j
      · have hPy : ¬ P (g (emb F t w)) := by
          intro hc
          simp [ψ, hc] at hlab
        refine Or.inr ⟨fun i hi => ?_, hPy⟩
        obtain ⟨j, rfl⟩ := exists_σ F i hi
        rw [emb_σ]; exact hle j

theorem Q'_facts (Q : QASet n k) (g : Point n k → Point n k × Label) (hg : IsSafe g)
    (hgQ : Consistent g Q) (L : List (Point n k)) (y : Point n k) (hy : y ∈ L) :
    IsSafeQA (extendQA Q g L) ∧ extendQA Q g L y = some (g y) ∧
      ∀ h : Point n k → Point n k × Label, Consistent h (extendQA Q g L) → h y = g y := by
  have hQy : extendQA Q g L y = some (g y) := by simp [extendQA, hy]
  refine ⟨⟨g, hg, fun x r hx => ?_⟩, hQy, fun h hc => hc y (g y) hQy⟩
  unfold extendQA at hx
  split_ifs at hx with hxL
  · exact Option.some_injective _ hx
  · exact hgQ x r hx

theorem pos_le (a : Label) (h : Label.pos ≤ a) : a = Label.pos := by
  cases a
  · exact absurd h (not_le.mpr Label.neg_lt_pos)
  · rfl

end TarskiQuasiFPT.UpperBound.L12aux

open TarskiQuasiFPT.UpperBound TarskiQuasiFPT.UpperBound.L12aux in
theorem solution {n k : ℕ} [NeZero n] (hk : 2 ≤ k) (c : Fin k)
    (hc : (c : ℕ) + 1 = k)
    (Q : QASet n k) (hQ : IsSafeQA Q) (Sm Sp : Finset (Point n k))
    (hSm : Sm ⊆ FixMinus Q) (hSp : Sp ⊆ FixPlus Q)
    (hSm_ne : Sm.Nonempty) (hSp_ne : Sp.Nonempty) (hanti : IsAntipodal c Sm Sp) (B : ℕ)
    (hB : 1 ≤ k / 2 - 1 →
      ∃ U : DecisionTree (Point n (k / 2 - 1)) (Point n (k / 2 - 1) × Label) (Point n (k / 2 - 1)),
        ∀ g : Point n (k / 2 - 1) → Point n (k / 2 - 1) × Label, IsSafe g →
          IsSolution g (U.eval g) ∧ U.queries g ≤ B) :
    ∃ T : DecisionTree (Point n k) (Point n k × Label) Unit,
      ∀ g : Point n k → Point n k × Label, IsSafe g → Consistent g Q →
        T.queries g ≤ B + 1 ∧
        (Sm ∩ FixMinus (extendQA Q g (queriedPoints T g)) = ∅ ∨
          Sp ∩ FixPlus (extendQA Q g (queriedPoints T g)) = ∅) := by
  obtain ⟨Jset, t, hcJ, hsep, hcx⟩ := hanti
  obtain ⟨x0, hx0⟩ := hSm_ne
  obtain ⟨y0, hy0⟩ := hSp_ne
  have hSmJ : ∀ x ∈ Sm, ∀ i, (i ∈ Jset → x i ≤ t i) ∧ (i ∉ Jset → t i ≤ x i) :=
    fun x hx i => ⟨fun h => ((hsep x hx y0 hy0 i).1 h).1, fun h => ((hsep x hx y0 hy0 i).2 h).1⟩
  have hSpJ : ∀ y ∈ Sp, ∀ i, (i ∈ Jset → t i ≤ y i) ∧ (i ∉ Jset → y i ≤ t i) :=
    fun y hy i => ⟨fun h => ((hsep x0 hx0 y hy i).1 h).2, fun h => ((hsep x0 hx0 y hy i).2 h).2⟩
  have hcardH : Jsetᶜ.card = k - Jset.card := by
    rw [Finset.card_compl, Fintype.card_fin]
  have hJle : Jset.card ≤ k := by
    have := Finset.card_le_univ Jset; simpa using this
  have hcH : c ∈ Jsetᶜ := Finset.mem_compl.2 hcJ
  have hHpos : 1 ≤ Jsetᶜ.card := Finset.card_pos.2 ⟨c, hcH⟩
  by_cases hJ0 : Jset = ∅
  · -- J = ∅ : query t
    subst hJ0
    obtain ⟨T, hT⟩ := slice_query (n := n) ∅ (by simp) t (fun r => r.2 = Label.pos)
      (fun r r' hr h => pos_le _ (h ▸ hr.2)) B hB
    refine ⟨T, fun g hg hgQ => ⟨(hT g hg).1, ?_⟩⟩
    obtain ⟨y, hyL, hyt, hout⟩ := (hT g hg).2
    obtain ⟨hQ', hQy, hcons⟩ := Q'_facts Q g hg hgQ _ y hyL
    have hyt' : y = t := funext fun i => hyt i (Finset.notMem_empty i)
    subst hyt'
    by_cases hl : (g y).2 = Label.pos
    · left
      refine Finset.eq_empty_iff_forall_notMem.2 fun x hx => ?_
      obtain ⟨hxS, hxF⟩ := Finset.mem_inter.1 hx
      simp only [FixMinus, Finset.mem_filter] at hxF
      exact hxF.2 ⟨y, g y, hQy, fun i => (hSmJ x hxS i).2 (Finset.notMem_empty i), hl⟩
    · right
      have hl' : (g y).2 = Label.neg := by cases h : (g y).2 <;> simp_all
      refine Finset.eq_empty_iff_forall_notMem.2 fun x hx => ?_
      obtain ⟨hxS, hxF⟩ := Finset.mem_inter.1 hx
      simp only [FixPlus, Finset.mem_filter] at hxF
      exact hxF.2 ⟨y, g y, hQy, fun i => (hSpJ x hxS i).2 (Finset.notMem_empty i), hl'⟩
  by_cases hcase : Jset.card ≤ Jsetᶜ.card
  · -- case 0 < |J| ≤ |H|
    obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.2 hJ0
    have hFc : (Jset.erase j).card ≤ k / 2 - 1 := by
      rw [Finset.card_erase_of_mem hj]; omega
    obtain ⟨T, hT⟩ := slice_query (n := n) (Jset.erase j) hFc t
      (fun r => t j < r.1 j ∨ (r.1 j = t j ∧ r.2 = Label.pos))
      (by
        intro r r' hr h
        have h1 : r.1 j ≤ r'.1 j := hr.1 j
        rcases h with h | ⟨h, h2⟩
        · exact Or.inl (lt_of_lt_of_le h h1)
        · rcases lt_or_eq_of_le h1 with h3 | h3
          · exact Or.inl (h ▸ h3)
          · exact Or.inr ⟨h3 ▸ h, pos_le _ (h2 ▸ hr.2)⟩) B hB
    refine ⟨T, fun g hg hgQ => ⟨(hT g hg).1, ?_⟩⟩
    obtain ⟨y, hyL, hyt, hout⟩ := (hT g hg).2
    obtain ⟨hQ', hQy, hcons⟩ := Q'_facts Q g hg hgQ _ y hyL
    have hyj : y j = t j := hyt j (Finset.notMem_erase j Jset)
    have hyH : ∀ i, i ∉ Jset → y i = t i := fun i hi => hyt i (fun h => hi (Finset.mem_of_mem_erase h))
    rcases hout with ⟨hle, hP⟩ | ⟨hle, hP⟩
    · left
      refine Finset.eq_empty_iff_forall_notMem.2 fun x hx => ?_
      obtain ⟨hxS, hxF⟩ := Finset.mem_inter.1 hx
      simp only [FixMinus, Finset.mem_filter] at hxF
      have hxFix := hxF.1
      have hJ : ∀ i ∈ Jset, y i ≤ (g y).1 i := by
        intro i hi
        by_cases hij : i = j
        · subst hij
          rw [hyj]
          rcases hP with h | ⟨h, _⟩
          · exact h.le
          · exact h.ge
        · exact hle i (Finset.mem_erase.2 ⟨hij, hi⟩)
      have hyx : y ≤ x := by
        intro i
        by_cases hi : i ∈ Jset
        · by_contra hlt
          exact (lemma_11 _ hQ' y Jset).1
            (fun h _ hc i hi => by rw [hcons h hc]; exact hJ i hi) x
            (fun i hi => (hyH i hi).symm ▸ (hSmJ x hxS i).2 hi) ⟨i, hi, lt_of_not_ge hlt⟩ hxFix
        · rw [hyH i hi]; exact (hSmJ x hxS i).2 hi
      have hxj : x j = t j := le_antisymm ((hSmJ x hxS j).1 hj) (hyj ▸ hyx j)
      by_cases hl : (g y).2 = Label.pos
      · exact hxF.2 ⟨y, g y, hQy, hyx, hl⟩
      · have hlt : t j < (g y).1 j := by
          rcases hP with h | ⟨_, h⟩
          · exact h
          · exact absurd h hl
        exact lemma_6 _ hQ' x j (Or.inl fun h hm hc => by
          have := (hm hyx).1 j
          rw [hcons h hc] at this
          rw [hxj]; exact lt_of_lt_of_le hlt this) hxFix
    · right
      refine Finset.eq_empty_iff_forall_notMem.2 fun x hx => ?_
      obtain ⟨hxS, hxF⟩ := Finset.mem_inter.1 hx
      simp only [FixPlus, Finset.mem_filter] at hxF
      have hxFix := hxF.1
      have hPj : (g y).1 j ≤ t j := by
        by_contra h
        exact hP (Or.inl (lt_of_not_ge h))
      have hJ : ∀ i ∈ Jset, (g y).1 i ≤ y i := by
        intro i hi
        by_cases hij : i = j
        · subst hij
          rw [hyj]; exact hPj
        · exact hle i (Finset.mem_erase.2 ⟨hij, hi⟩)
      have hxy : x ≤ y := by
        intro i
        by_cases hi : i ∈ Jset
        · by_contra hlt
          exact (lemma_11 _ hQ' y Jset).2
            (fun h _ hc i hi => by rw [hcons h hc]; exact hJ i hi) x
            (fun i hi => (hyH i hi).symm ▸ (hSpJ x hxS i).2 hi) ⟨i, hi, lt_of_not_ge hlt⟩ hxFix
        · rw [hyH i hi]; exact (hSpJ x hxS i).2 hi
      have hxj : x j = t j := le_antisymm (hyj ▸ hxy j) ((hSpJ x hxS j).1 hj)
      by_cases hl : (g y).2 = Label.neg
      · exact hxF.2 ⟨y, g y, hQy, hxy, hl⟩
      · have hlt : (g y).1 j < t j := by
          rcases lt_or_eq_of_le hPj with h | h
          · exact h
          · exfalso
            have hl' : (g y).2 = Label.pos := by cases h' : (g y).2 <;> simp_all
            exact hP (Or.inr ⟨h, hl'⟩)
        exact lemma_6 _ hQ' x j (Or.inr fun h hm hc => by
          have := (hm hxy).1 j
          rw [hcons h hc] at this
          rw [hxj]; exact lt_of_le_of_lt this hlt) hxFix
  · -- case |H| < |J|
    have hFc : (Jsetᶜ.erase c).card ≤ k / 2 - 1 := by
      rw [Finset.card_erase_of_mem hcH]; omega
    obtain ⟨T, hT⟩ := slice_query (n := n) (Jsetᶜ.erase c) hFc t
      (fun r => t c < r.1 c)
      (fun r r' hr h => lt_of_lt_of_le h (hr.1 c)) B hB
    refine ⟨T, fun g hg hgQ => ⟨(hT g hg).1, ?_⟩⟩
    obtain ⟨y, hyL, hyt, hout⟩ := (hT g hg).2
    obtain ⟨hQ', hQy, hcons⟩ := Q'_facts Q g hg hgQ _ y hyL
    have hyc : y c = t c := hyt c (Finset.notMem_erase c _)
    have hyJ : ∀ i, i ∈ Jset → y i = t i :=
      fun i hi => hyt i (fun h => (Finset.mem_compl.1 (Finset.mem_of_mem_erase h)) hi)
    rcases hout with ⟨hle, hP⟩ | ⟨hle, hP⟩
    · right
      refine Finset.eq_empty_iff_forall_notMem.2 fun x hx => ?_
      obtain ⟨hxS, hxF⟩ := Finset.mem_inter.1 hx
      simp only [FixPlus, Finset.mem_filter] at hxF
      have hxFix := hxF.1
      have hH : ∀ i ∈ Jsetᶜ, y i ≤ (g y).1 i := by
        intro i hi
        by_cases hic : i = c
        · subst hic; rw [hyc]; exact hP.le
        · exact hle i (Finset.mem_erase.2 ⟨hic, hi⟩)
      have hyx : y ≤ x := by
        intro i
        by_cases hi : i ∈ Jsetᶜ
        · by_contra hlt
          exact (lemma_11 _ hQ' y Jsetᶜ).1
            (fun h _ hc i hi => by rw [hcons h hc]; exact hH i hi) x
            (fun i hi => by
              have hi' : i ∈ Jset := by simpa using hi
              rw [hyJ i hi']; exact (hSpJ x hxS i).1 hi') ⟨i, hi, lt_of_not_ge hlt⟩ hxFix
        · have hi' : i ∈ Jset := by simpa using hi
          rw [hyJ i hi']; exact (hSpJ x hxS i).1 hi'
      have hxc : x c = t c := le_antisymm ((hSpJ x hxS c).2 hcJ) (hyc ▸ hyx c)
      exact lemma_6 _ hQ' x c (Or.inl fun h hm hc => by
        have := (hm hyx).1 c
        rw [hcons h hc] at this
        rw [hxc]; exact lt_of_lt_of_le hP this) hxFix
    · left
      refine Finset.eq_empty_iff_forall_notMem.2 fun x hx => ?_
      obtain ⟨hxS, hxF⟩ := Finset.mem_inter.1 hx
      simp only [FixMinus, Finset.mem_filter] at hxF
      have hxFix := hxF.1
      have hH : ∀ i ∈ Jsetᶜ, (g y).1 i ≤ y i := by
        intro i hi
        by_cases hic : i = c
        · subst hic; rw [hyc]; exact le_of_not_gt hP
        · exact hle i (Finset.mem_erase.2 ⟨hic, hi⟩)
      exact (lemma_11 _ hQ' y Jsetᶜ).2
        (fun h _ hc i hi => by rw [hcons h hc]; exact hH i hi) x
        (fun i hi => by
          have hi' : i ∈ Jset := by simpa using hi
          rw [hyJ i hi']; exact (hSmJ x hxS i).1 hi')
        ⟨c, hcH, hyc ▸ hcx x hxS⟩ hxFix
