-- Prove2me | solution 1 for SeqLoss.TreeRules.off_path_not_liable
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-13T01:31:20.222373+00:00
-- url     : https://prove2.me/submissions/cc3845c8-61af-46c4-9522-bb80567c9889

import Mathlib
import Definitions.hex_74.hex_c1.Def_SeqLoss_TreeRules_Setting
import Definitions.hex_7a.hex_3d.Def_SeqLoss_TreeRules_Axioms

open SeqLoss.TreeRules

/-- tree with a prescribed root -/
def w14_seq_TreeAt (T : Finset (ℕ × ℕ)) (r : ℕ) : Prop :=
  r ∈ V T ∧ (∀ e ∈ T, e.2 ≠ r) ∧ (∀ v ∈ V T, v ≠ r → ∃! u, (u, v) ∈ T) ∧
    ∀ v ∈ V T, Relation.ReflTransGen (Edge T) r v

theorem w14_seq_memV {T : Finset (ℕ × ℕ)} {v : ℕ} :
    v ∈ V T ↔ ∃ e ∈ T, e.1 = v ∨ e.2 = v := by
  unfold V
  simp only [Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩)
    · exact ⟨e, he, Or.inl rfl⟩
    · exact ⟨e, he, Or.inr rfl⟩
  · rintro ⟨e, he, h | h⟩
    · exact Or.inl ⟨e, he, h⟩
    · exact Or.inr ⟨e, he, h⟩

theorem w14_seq_V_mono {S T : Finset (ℕ × ℕ)} (h : S ⊆ T) : V S ⊆ V T := by
  intro v hv
  rw [w14_seq_memV] at hv ⊢
  obtain ⟨e, he, h'⟩ := hv
  exact ⟨e, h he, h'⟩

theorem w14_seq_rtg_mono {S T : Finset (ℕ × ℕ)} (h : S ⊆ T) {a b : ℕ}
    (hab : Relation.ReflTransGen (Edge S) a b) : Relation.ReflTransGen (Edge T) a b := by
  induction hab with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail (h hbc)

/-- there is an edge of `T \ S` attached to `S` -/
theorem w14_seq_exists_edge {T S : Finset (ℕ × ℕ)} {r : ℕ} (hT : w14_seq_TreeAt T r)
    (hS : w14_seq_TreeAt S r) (hST : S ⊆ T) (hne : S ≠ T) :
    ∃ e' ∈ T, e' ∉ S ∧ e'.1 ∈ V S := by
  have key : ∀ w, Relation.ReflTransGen (Edge T) r w →
      w ∈ V S ∨ ∃ e' ∈ T, e' ∉ S ∧ e'.1 ∈ V S := by
    intro w hw
    induction hw with
    | refl => exact Or.inl hS.1
    | @tail a b _ hab ih =>
      rcases ih with ha | h
      · by_cases hmem : (a, b) ∈ S
        · exact Or.inl (w14_seq_memV.2 ⟨(a, b), hmem, Or.inr rfl⟩)
        · exact Or.inr ⟨(a, b), hab, hmem, ha⟩
      · exact Or.inr h
  obtain ⟨f, hfT, hfS⟩ : ∃ f ∈ T, f ∉ S := by
    by_contra hcon
    exact hne (Finset.Subset.antisymm hST (fun f hf => by_contra (fun hfS => hcon ⟨f, hf, hfS⟩)))
  rcases key f.1 (hT.2.2.2 f.1 (w14_seq_memV.2 ⟨f, hfT, Or.inl rfl⟩)) with h | h
  · exact ⟨f, hfT, hfS, h⟩
  · exact h

theorem w14_seq_head_notin {T S : Finset (ℕ × ℕ)} {r : ℕ} (hT : w14_seq_TreeAt T r)
    (hS : w14_seq_TreeAt S r) (hST : S ⊆ T) {e' : ℕ × ℕ} (he'T : e' ∈ T) (he'S : e' ∉ S) :
    e'.2 ∉ V S := by
  intro hv
  have hne : e'.2 ≠ r := hT.2.1 e' he'T
  obtain ⟨u, hu, -⟩ := hS.2.2.1 e'.2 hv hne
  obtain ⟨u', -, huniq⟩ := hT.2.2.1 e'.2 (w14_seq_V_mono hST hv) hne
  have h1 : u = u' := huniq u (hST hu)
  have h2 : e'.1 = u' := huniq e'.1 he'T
  have : e' = (u, e'.2) := by rw [h1, ← h2]
  rw [this] at he'S
  exact he'S hu

theorem w14_seq_insert_tree {T S : Finset (ℕ × ℕ)} {r : ℕ} (hT : w14_seq_TreeAt T r)
    (hS : w14_seq_TreeAt S r) (hST : S ⊆ T) {e' : ℕ × ℕ} (he'T : e' ∈ T)
    (he'1 : e'.1 ∈ V S) : w14_seq_TreeAt (insert e' S) r := by
  have hsub : insert e' S ⊆ T := Finset.insert_subset he'T hST
  have hSi : S ⊆ insert e' S := Finset.subset_insert _ _
  refine ⟨w14_seq_V_mono hSi hS.1, fun e he => hT.2.1 e (hsub he), ?_, ?_⟩
  · intro v hv hne
    obtain ⟨u', -, huniq⟩ := hT.2.2.1 v (w14_seq_V_mono hsub hv) hne
    have hex : ∃ u, (u, v) ∈ insert e' S := by
      by_cases hvS : v ∈ V S
      · obtain ⟨u, hu, -⟩ := hS.2.2.1 v hvS hne
        exact ⟨u, hSi hu⟩
      · obtain ⟨f, hf, hf'⟩ := w14_seq_memV.1 hv
        rcases Finset.mem_insert.1 hf with rfl | hfS
        · rcases hf' with h | h
          · exact absurd (h ▸ he'1) hvS
          · exact ⟨f.1, by rw [← h]; exact Finset.mem_insert_self _ _⟩
        · exact absurd (w14_seq_memV.2 ⟨f, hfS, hf'⟩) hvS
    obtain ⟨u, hu⟩ := hex
    refine ⟨u, hu, fun y hy => ?_⟩
    rw [huniq y (hsub hy), huniq u (hsub hu)]
  · intro v hv
    by_cases hvS : v ∈ V S
    · exact w14_seq_rtg_mono hSi (hS.2.2.2 v hvS)
    · obtain ⟨f, hf, hf'⟩ := w14_seq_memV.1 hv
      rcases Finset.mem_insert.1 hf with rfl | hfS
      · rcases hf' with h | h
        · exact absurd (h ▸ he'1) hvS
        · have h1 := w14_seq_rtg_mono hSi (hS.2.2.2 f.1 he'1)
          refine h1.tail ?_
          show (f.1, v) ∈ insert f S
          rw [← h]; exact Finset.mem_insert_self _ _
      · exact absurd (w14_seq_memV.2 ⟨f, hfS, hf'⟩) hvS

theorem w14_seq_isTree {T : Finset (ℕ × ℕ)} {r : ℕ} (h : w14_seq_TreeAt T r) : IsTree T :=
  ⟨r, h.1, h.2.1, h.2.2.1, h.2.2.2⟩

theorem w14_seq_N_mono {S T : Finset (ℕ × ℕ)} (h : S ⊆ T) : N S ⊆ N T :=
  Finset.image_subset_image h

/-- growing a subtree by zero-loss edges does not change the liabilities -/
theorem w14_seq_grow (φ : Finset (ℕ × ℕ) → (ℕ × ℕ → ℝ) → ℕ → ℝ)
    (hzt : TreeZeroTruncation φ) (T : Finset (ℕ × ℕ)) (r : ℕ) (hT : w14_seq_TreeAt T r)
    (ℓ : ℕ × ℕ → ℝ) (hℓ : IsTreeLoss ℓ) :
    ∀ k : ℕ, ∀ S : Finset (ℕ × ℕ), (T \ S).card = k → w14_seq_TreeAt S r → S ⊆ T →
      (∀ f ∈ T, f ∉ S → ℓ f = 0) → ∀ v ∈ N S, φ S ℓ v = φ T ℓ v := by
  intro k
  induction k with
  | zero =>
    intro S hk hS hST _ v _
    have : T ⊆ S := by
      rw [← Finset.sdiff_eq_empty_iff_subset]; exact Finset.card_eq_zero.1 hk
    rw [Finset.Subset.antisymm hST this]
  | succ k ih =>
    intro S hk hS hST hz v hv
    have hne : S ≠ T := by
      rintro rfl
      simp at hk
    obtain ⟨e', he'T, he'S, he'1⟩ := w14_seq_exists_edge hT hS hST hne
    have htree := w14_seq_insert_tree hT hS hST he'T he'1
    have h2 := w14_seq_head_notin hT hS hST he'T he'S
    have hstep := hzt S (w14_seq_isTree hS) ℓ hℓ e' (w14_seq_isTree htree) h2 (hz e' he'T he'S) v hv
    rw [hstep]
    have hsub : insert e' S ⊆ T := Finset.insert_subset he'T hST
    refine ih (insert e' S) ?_ htree hsub ?_ v
      (w14_seq_N_mono (Finset.subset_insert _ _) hv)
    · have : T \ insert e' S = (T \ S).erase e' := by
        ext x; simp [Finset.mem_sdiff, Finset.mem_erase]; tauto
      rw [this, Finset.card_erase_of_mem (Finset.mem_sdiff.2 ⟨he'T, he'S⟩), hk]
      rfl
    · intro f hf hf'
      exact hz f hf (fun h => hf' (Finset.mem_insert_of_mem h))

theorem w14_seq_mem_subtree {T : Finset (ℕ × ℕ)} {v : ℕ} {e : ℕ × ℕ} :
    e ∈ subtreeAt T v ↔ e ∈ T ∧ Relation.ReflTransGen (Edge T) v e.1 := by
  classical
  unfold subtreeAt
  simp only [Finset.mem_filter]

theorem w14_seq_cut_tree {T : Finset (ℕ × ℕ)} {r : ℕ} (hT : w14_seq_TreeAt T r) (i : ℕ)
    (e : ℕ × ℕ) (he : e ∈ T) (hoff : e ∉ subtreeAt T i) :
    w14_seq_TreeAt (T \ subtreeAt T i) r := by
  have hST : T \ subtreeAt T i ⊆ T := Finset.sdiff_subset
  have hmem : ∀ f, f ∈ T \ subtreeAt T i ↔ f ∈ T ∧ ¬ Relation.ReflTransGen (Edge T) i f.1 := by
    intro f
    rw [Finset.mem_sdiff, w14_seq_mem_subtree]; tauto
  have key : ∀ w, Relation.ReflTransGen (Edge T) r w → ¬ Relation.ReflTransGen (Edge T) i w →
      Relation.ReflTransGen (Edge (T \ subtreeAt T i)) r w := by
    intro w hw
    induction hw with
    | refl => intro _; exact Relation.ReflTransGen.refl
    | @tail a b _ hab ih =>
      intro hnb
      have hna : ¬ Relation.ReflTransGen (Edge T) i a := fun h => hnb (h.tail hab)
      exact (ih hna).tail ((hmem (a, b)).2 ⟨hab, hna⟩)
  have heS : e ∈ T \ subtreeAt T i := Finset.mem_sdiff.2 ⟨he, hoff⟩
  have hne1 : ¬ Relation.ReflTransGen (Edge T) i e.1 := ((hmem e).1 heS).2
  have hr : r ∈ V (T \ subtreeAt T i) := by
    have h1 := key e.1 (hT.2.2.2 e.1 (w14_seq_memV.2 ⟨e, he, Or.inl rfl⟩)) hne1
    rcases Relation.ReflTransGen.cases_head h1 with h | ⟨c, hc, -⟩
    · exact w14_seq_memV.2 ⟨e, heS, Or.inl h.symm⟩
    · exact w14_seq_memV.2 ⟨(r, c), hc, Or.inl rfl⟩
  refine ⟨hr, fun f hf => hT.2.1 f (hST hf), ?_, ?_⟩
  · intro v hv hne
    obtain ⟨u', hu', huniq⟩ := hT.2.2.1 v (w14_seq_V_mono hST hv) hne
    refine ⟨u', ?_, fun y hy => huniq y (hST hy)⟩
    obtain ⟨f, hf, hf'⟩ := w14_seq_memV.1 hv
    have hfT := (hmem f).1 hf
    rcases hf' with h | h
    · refine (hmem (u', v)).2 ⟨hu', fun hi => hfT.2 ?_⟩
      rw [h]
      exact hi.tail hu'
    · have : f.1 = u' := huniq f.1 (by rw [← h]; exact hfT.1)
      have hfe : f = (u', v) := by rw [← this, ← h]
      rw [← hfe]; exact hf
  · intro v hv
    obtain ⟨f, hf, hf'⟩ := w14_seq_memV.1 hv
    have hfT := (hmem f).1 hf
    have h1 := key f.1 (hT.2.2.2 f.1 (w14_seq_memV.2 ⟨f, hfT.1, Or.inl rfl⟩)) hfT.2
    rcases hf' with h | h
    · rw [← h]; exact h1
    · refine h1.tail ?_
      show (f.1, v) ∈ T \ subtreeAt T i
      rw [← h]; exact hf

theorem solution (φ : Finset (ℕ × ℕ) → (ℕ × ℕ → ℝ) → ℕ → ℝ)
    (hφ : IsTreeRule φ) (hzt : TreeZeroTruncation φ) (T : Finset (ℕ × ℕ)) (hT : IsTree T)
    (e : ℕ × ℕ) (he : e ∈ T) (i : ℕ) (hi : i ∈ N T) (hoff : e ∉ subtreeAt T i) :
    φ T (Pi.single e 1) i = 0 := by
  classical
  obtain ⟨r, h1, h2, h3, h4⟩ := hT
  have hTr : w14_seq_TreeAt T r := ⟨h1, h2, h3, h4⟩
  set S := T \ subtreeAt T i with hS
  have hSr : w14_seq_TreeAt S r := w14_seq_cut_tree hTr i e he hoff
  have hST : S ⊆ T := Finset.sdiff_subset
  have heS : e ∈ S := Finset.mem_sdiff.2 ⟨he, hoff⟩
  set ℓ : ℕ × ℕ → ℝ := Pi.single e 1 with hℓdef
  have hℓ : IsTreeLoss ℓ := by
    intro f
    by_cases hf : f = e
    · subst hf; simp [hℓdef]
    · simp [hℓdef, hf]
  have hgrow := w14_seq_grow φ hzt T r hTr ℓ hℓ _ S rfl hSr hST
    (by
      intro f _ hfS
      have : f ≠ e := fun h => hfS (h ▸ heS)
      simp [hℓdef, this])
  obtain ⟨hnn, hsumT, -, -⟩ := hφ T (w14_seq_isTree hTr) ℓ hℓ
  obtain ⟨-, hsumS, -, -⟩ := hφ S (w14_seq_isTree hSr) ℓ hℓ
  have htot : ∀ U : Finset (ℕ × ℕ), e ∈ U → ∑ f ∈ U, ℓ f = 1 := by
    intro U hU
    rw [Finset.sum_eq_single_of_mem e hU]
    · simp [hℓdef]
    · intro f _ hf; simp [hℓdef, hf]
  rw [htot T he] at hsumT
  rw [htot S heS] at hsumS
  have hNS : N S ⊆ N T := w14_seq_N_mono hST
  have hiS : i ∉ N S := by
    intro h
    obtain ⟨f, hf, hfi⟩ := Finset.mem_image.1 h
    have := (Finset.mem_sdiff.1 hf).2
    apply this
    rw [w14_seq_mem_subtree]
    exact ⟨(Finset.mem_sdiff.1 hf).1, by rw [hfi]⟩
  have hsplit := Finset.sum_sdiff (f := fun v => φ T ℓ v) hNS
  have heq : ∑ v ∈ N S, φ T ℓ v = 1 := by
    rw [← hsumS]
    exact Finset.sum_congr rfl (fun v hv => (hgrow v hv).symm)
  have hzero : ∑ v ∈ N T \ N S, φ T ℓ v = 0 := by linarith
  have hall := (Finset.sum_eq_zero_iff_of_nonneg
    (fun v hv => hnn v (Finset.mem_sdiff.1 hv).1)).1 hzero
  exact hall i (Finset.mem_sdiff.2 ⟨hi, hiS⟩)
