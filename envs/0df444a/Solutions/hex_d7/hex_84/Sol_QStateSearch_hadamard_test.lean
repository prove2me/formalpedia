-- Prove2me | solution 1 for QStateSearch.hadamard_test
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:57:21.133134+00:00
-- url     : https://prove2.me/submissions/b71ccca1-f198-490d-a6aa-9f73ae01027a

import Mathlib
import Definitions.hex_96.hex_91.Def_OptimalSpectrum_Entangled_uniformSphere
import Definitions.hex_17.hex_21.Def_QStateSearch_Verifier
import Definitions.hex_65.hex_55.Def_QStateSearch_numQueries
import Definitions.hex_df.hex_36.Def_QStateSearch_proverBits
import Definitions.hex_f1.hex_4f.Def_QStateSearch_AccW
import Definitions.hex_74.hex_b7.Def_QStateSearch_val
import Definitions.hex_93.hex_d1.Def_QStateSearch_refl
import Definitions.hex_9a.hex_47.Def_QStateSearch_fid
import Definitions.hex_54.hex_60.Def_QStateSearch_overlap
import Definitions.hex_44.hex_8f.Def_QStateSearch_bitsBefore
import Definitions.hex_83.hex_65.Def_QStateSearch_consistent
import Definitions.hex_2b.hex_8c.Def_QStateSearch_prefixBranch
import Definitions.hex_74.hex_3a.Def_QStateSearch_prefixTranscripts
import Definitions.hex_8b.hex_fd.Def_QStateSearch_IsMeasurableProverFamily
import Definitions.hex_3b.hex_a1.Def_QStateSearch_hyb

-- ===== from Solutions/QS4_CoreProof.lean =====

/-!
# Core model lemmas for the QStateSearch protocol model (shared by all QS4 pieces).

Proved version of QS4_Core (same statements).
Everything here is in namespace `QStateSearch.QS4`.
-/

open Matrix MeasureTheory

namespace QStateSearch.QS4

variable {D : ℕ} {W : Type} [Fintype W] [DecidableEq W]

/-- Kraus completeness of every verifier message of a step list. -/
def KrausOK (l : List (Step D W)) : Prop :=
  ∀ (m : ℕ) (K : Fin m → Matrix (Reg D W) (Reg D W) ℂ), Step.vmsg m K ∈ l → ∑ a, (K a)ᴴ * K a = 1

theorem krausOK_verifier (V : Verifier D W) : KrausOK V.steps := V.kraus_complete

/-- Number of query steps of a step list. -/
def nq (l : List (Step D W)) : ℕ :=
  l.countP fun s => match s with
    | .query => true
    | _ => false

theorem numQueries_eq_nq (V : Verifier D W) : numQueries V = nq V.steps := rfl

end QStateSearch.QS4


open Matrix MeasureTheory

namespace QStateSearch.QS4

variable {D : ℕ} {W : Type} [Fintype W] [DecidableEq W]

theorem krausOK_tail {s : Step D W} {l : List (Step D W)} (h : KrausOK (s :: l)) : KrausOK l :=
  fun m K hm => h m K (List.mem_cons_of_mem _ hm)

theorem mem_transcripts_prefix' {l : List (Step D W)} {h g : List ℕ} :
    g ∈ transcripts l h → h <+: g := by
  induction l generalizing h with
  | nil => intro hg; simp [transcripts] at hg; subst hg; exact List.prefix_refl _
  | cons st rest ih =>
    cases st with
    | unitary U => intro hg; exact ih hg
    | query => intro hg; exact ih hg
    | vmsg m K =>
      intro hg
      simp only [transcripts, Finset.mem_biUnion, Finset.mem_univ, true_and] at hg
      obtain ⟨a, ha⟩ := hg
      exact (List.prefix_append h [a.val]).trans (ih ha)
    | pmsg b U =>
      intro hg
      simp only [transcripts, Finset.mem_biUnion, Finset.mem_univ, true_and] at hg
      obtain ⟨a, ha⟩ := hg
      exact (List.prefix_append h [a.val]).trans (ih ha)

theorem prefix_append_single_inj {h g : List ℕ} {x y : ℕ} (hx : h ++ [x] <+: g)
    (hy : h ++ [y] <+: g) : x = y := by
  have := List.prefix_of_prefix_length_le hx hy (by simp)
  have h2 : h ++ [x] = h ++ [y] := List.IsPrefix.eq_of_length this (by simp)
  simpa using h2

theorem branch_eq_zero' (O : ℕ → Matrix (Fin D) (Fin D) ℂ) (P : Prover) (l : List (Step D W))
    (φ : Reg D W → ℂ) (h : List ℕ) (s : ℕ) (g : List ℕ) (hg : g ∉ transcripts l h) :
    branch O P l φ h s g = 0 := by
  induction l generalizing φ h s with
  | nil =>
    simp only [transcripts, Finset.mem_singleton] at hg
    simp [branch, hg]
  | cons st rest ih =>
    cases st with
    | unitary U => exact ih _ _ _ hg
    | query => exact ih _ _ _ hg
    | vmsg m K =>
      simp only [transcripts, Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists] at hg
      simp only [branch]
      exact Finset.sum_eq_zero fun a _ => ih _ _ _ (hg a)
    | pmsg b U =>
      simp only [transcripts, Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists] at hg
      exact ih _ _ _ (hg _)

theorem mem_prefixTranscripts_prefix' {l : List (Step D W)} {t : ℕ} {h g : List ℕ} :
    g ∈ prefixTranscripts l t h → h <+: g := by
  induction l generalizing h t with
  | nil => intro hg; simp [prefixTranscripts] at hg; subst hg; exact List.prefix_refl _
  | cons st rest ih =>
    cases st with
    | unitary U => intro hg; exact ih hg
    | query =>
      cases t with
      | zero => intro hg; simp [prefixTranscripts] at hg; subst hg; exact List.prefix_refl _
      | succ t => intro hg; exact ih hg
    | vmsg m K =>
      intro hg
      simp only [prefixTranscripts, Finset.mem_biUnion, Finset.mem_univ, true_and] at hg
      obtain ⟨a, ha⟩ := hg
      exact (List.prefix_append h [a.val]).trans (ih ha)
    | pmsg b U =>
      intro hg
      simp only [prefixTranscripts, Finset.mem_biUnion, Finset.mem_univ, true_and] at hg
      obtain ⟨a, ha⟩ := hg
      exact (List.prefix_append h [a.val]).trans (ih ha)

theorem prefixBranch_eq_zero' (l : List (Step D W)) (t : ℕ) (φ : Reg D W → ℂ) (h g : List ℕ)
    (hg : g ∉ prefixTranscripts l t h) : prefixBranch l t φ h g = 0 := by
  induction l generalizing φ h t with
  | nil =>
    simp only [prefixTranscripts, Finset.mem_singleton] at hg
    simp [prefixBranch, hg]
  | cons st rest ih =>
    cases st with
    | unitary U => exact ih _ _ _ hg
    | query =>
      cases t with
      | zero =>
        simp only [prefixTranscripts, Finset.mem_singleton] at hg
        simp [prefixBranch, hg]
      | succ t => exact ih _ _ _ hg
    | vmsg m K =>
      simp only [prefixTranscripts, Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists] at hg
      simp only [prefixBranch]
      exact Finset.sum_eq_zero fun a _ => ih _ _ _ (hg a)
    | pmsg b U =>
      simp only [prefixTranscripts, Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists] at hg
      simp only [prefixBranch]
      exact Finset.sum_eq_zero fun a _ => ih _ _ _ (hg a)

/-! matrix facts -/

theorem inner_mulVec_of (M : Matrix (Reg D W) (Reg D W) ℂ) (hM : Mᴴ * M = 1) (φ φ' : Reg D W → ℂ) :
    star (M *ᵥ φ) ⬝ᵥ (M *ᵥ φ') = star φ ⬝ᵥ φ' := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hM, one_mulVec]

theorem unitary_ct_mul {n : Type} [Fintype n] [DecidableEq n] (U : Matrix.unitaryGroup n ℂ) :
    (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 := by
  have := (mem_unitaryGroup_iff'.mp U.2)
  exact this

omit [Fintype W] in
theorem ctrlQuery_one : ctrlQuery (W := W) (1 : Matrix (Fin D) (Fin D) ℂ) = 1 := by
  ext x y
  obtain ⟨c, i, w⟩ := x
  obtain ⟨c', i', w'⟩ := y
  simp only [ctrlQuery, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hc : c = c' <;> by_cases hw : w = w' <;> by_cases hi : i = i' <;> simp [hc, hw, hi]

theorem ctrlQuery_ct_mul (O : Matrix (Fin D) (Fin D) ℂ) (hO : Oᴴ * O = 1) :
    (ctrlQuery (W := W) O)ᴴ * ctrlQuery (W := W) O = 1 := by
  ext x y
  obtain ⟨c, i, w⟩ := x
  obtain ⟨c', i', w'⟩ := y
  have hOij : ∀ i i', ∑ k, star (O k i) * O k i' = if i = i' then 1 else 0 := by
    intro i i'
    have := congrFun (congrFun hO i) i'
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, ctrlQuery, Matrix.of_apply,
    Matrix.one_apply, Prod.mk.injEq, Fintype.sum_prod_type]
  by_cases hc : c = c'
  · subst hc
    by_cases hw : w = w'
    · subst hw
      rw [Finset.sum_eq_single c (fun b _ hb => by simp [hb]) (by simp)]
      fin_cases c
      · simp only [Fin.zero_eta, Fin.isValue, true_and, if_true]
        rw [Finset.sum_comm]
        rw [Finset.sum_eq_single w (fun b _ hb => by simp [hb]) (by simp)]
        by_cases hi : i = i' <;> simp [hi, eq_comm]
      · simp only [Fin.mk_one, Fin.isValue, true_and, one_ne_zero, if_false]
        rw [Finset.sum_comm]
        rw [Finset.sum_eq_single w (fun b _ hb => by simp [hb]) (by simp)]
        simpa using hOij i i'
    · rw [if_neg (by simp [hw])]
      apply Finset.sum_eq_zero; intro b _
      apply Finset.sum_eq_zero; intro j _
      apply Finset.sum_eq_zero; intro v _
      by_cases h1 : b = c <;> by_cases h2 : v = w <;> simp_all
  · rw [if_neg (by simp [hc])]
    apply Finset.sum_eq_zero; intro b _
    apply Finset.sum_eq_zero; intro j _
    apply Finset.sum_eq_zero; intro v _
    by_cases h1 : b = c <;> by_cases h2 : b = c' <;> simp_all

end QStateSearch.QS4


open Matrix MeasureTheory

namespace QStateSearch.QS4

variable {D : ℕ} {W : Type} [Fintype W] [DecidableEq W]

theorem transcripts_disjoint (l : List (Step D W)) (h : List ℕ) {x y : ℕ} (hxy : x ≠ y) :
    Disjoint (transcripts l (h ++ [x])) (transcripts l (h ++ [y])) := by
  rw [Finset.disjoint_left]
  intro g h1 h2
  exact hxy (prefix_append_single_inj (mem_transcripts_prefix' h1) (mem_transcripts_prefix' h2))

theorem prefixTranscripts_disjoint (l : List (Step D W)) (t : ℕ) (h : List ℕ) {x y : ℕ}
    (hxy : x ≠ y) :
    Disjoint (prefixTranscripts l t (h ++ [x])) (prefixTranscripts l t (h ++ [y])) := by
  rw [Finset.disjoint_left]
  intro g h1 h2
  exact hxy (prefix_append_single_inj (mem_prefixTranscripts_prefix' h1)
    (mem_prefixTranscripts_prefix' h2))

theorem pwd_transcripts (l : List (Step D W)) (h : List ℕ) (m : ℕ) :
    (↑(Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint
      (fun a : Fin m => transcripts l (h ++ [a.val])) := by
  intro a _ b _ hab
  exact transcripts_disjoint l h (fun e => hab (Fin.ext e))

theorem pwd_prefixTranscripts (l : List (Step D W)) (t : ℕ) (h : List ℕ) (m : ℕ) :
    (↑(Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint
      (fun a : Fin m => prefixTranscripts l t (h ++ [a.val])) := by
  intro a _ b _ hab
  exact prefixTranscripts_disjoint l t h (fun e => hab (Fin.ext e))

/-- For `g` in the `a`-th subtree, only the `a`-th term of a vmsg-sum is nonzero. -/
theorem branch_sum_single (O : ℕ → Matrix (Fin D) (Fin D) ℂ) (P : Prover) (rest : List (Step D W))
    {m : ℕ} (ψ : Fin m → Reg D W → ℂ) (h : List ℕ) (s : ℕ) (a : Fin m) (g : List ℕ)
    (hg : g ∈ transcripts rest (h ++ [a.val])) :
    ∑ a', branch O P rest (ψ a') (h ++ [a'.val]) s g = branch O P rest (ψ a) (h ++ [a.val]) s g := by
  rw [Finset.sum_eq_single a]
  · intro b _ hb
    apply branch_eq_zero'
    intro hg'
    exact hb (Fin.ext (prefix_append_single_inj (mem_transcripts_prefix' hg')
      (mem_transcripts_prefix' hg)))
  · simp

theorem prefixBranch_sum_single (rest : List (Step D W)) (t : ℕ)
    {m : ℕ} (ψ : Fin m → Reg D W → ℂ) (h : List ℕ) (a : Fin m) (g : List ℕ)
    (hg : g ∈ prefixTranscripts rest t (h ++ [a.val])) :
    ∑ a', prefixBranch rest t (ψ a') (h ++ [a'.val]) g = prefixBranch rest t (ψ a) (h ++ [a.val]) g := by
  rw [Finset.sum_eq_single a]
  · intro b _ hb
    apply prefixBranch_eq_zero'
    intro hg'
    exact hb (Fin.ext (prefix_append_single_inj (mem_prefixTranscripts_prefix' hg')
      (mem_prefixTranscripts_prefix' hg)))
  · simp

theorem kraus_inner {m : ℕ} (K : Fin m → Matrix (Reg D W) (Reg D W) ℂ)
    (hK : ∑ a, (K a)ᴴ * K a = 1) (φ φ' : Reg D W → ℂ) :
    ∑ a, star (K a *ᵥ φ) ⬝ᵥ (K a *ᵥ φ') = star φ ⬝ᵥ φ' := by
  have : ∀ a, star (K a *ᵥ φ) ⬝ᵥ (K a *ᵥ φ') = star φ ⬝ᵥ (((K a)ᴴ * K a) *ᵥ φ') := by
    intro a
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]
  simp_rw [this, ← dotProduct_sum]
  rw [← Matrix.sum_mulVec, hK, one_mulVec]

theorem branch_inner' (O O' : ℕ → Matrix (Fin D) (Fin D) ℂ) (P : Prover) (l : List (Step D W))
    (hK : KrausOK l) (s : ℕ) (hO : ∀ s', s ≤ s' → O s' = O' s')
    (hU : ∀ s', s ≤ s' → O s' ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (φ φ' : Reg D W → ℂ) (h : List ℕ) :
    ∑ g ∈ transcripts l h, star (branch O P l φ h s g) ⬝ᵥ branch O' P l φ' h s g
      = star φ ⬝ᵥ φ' := by
  induction l generalizing φ φ' h s with
  | nil => simp [transcripts, branch]
  | cons st rest ih =>
    have hK' := krausOK_tail hK
    cases st with
    | unitary U =>
      simp only [transcripts, branch]
      rw [ih hK' s hO hU]
      exact inner_mulVec_of _ (unitary_ct_mul U) φ φ'
    | query =>
      simp only [transcripts, branch]
      rw [ih hK' (s + 1) (fun s' hs' => hO s' (by omega)) (fun s' hs' => hU s' (by omega))]
      rw [← hO s le_rfl]
      exact inner_mulVec_of _ (ctrlQuery_ct_mul _ (mem_unitaryGroup_iff'.mp (hU s le_rfl))) φ φ'
    | vmsg m K =>
      simp only [transcripts, branch]
      rw [Finset.sum_biUnion (pwd_transcripts rest h m)]
      have : ∀ a : Fin m, ∑ g ∈ transcripts rest (h ++ [a.val]),
          star (∑ a', branch O P rest (K a' *ᵥ φ) (h ++ [a'.val]) s g) ⬝ᵥ
            (∑ a', branch O' P rest (K a' *ᵥ φ') (h ++ [a'.val]) s g)
          = star (K a *ᵥ φ) ⬝ᵥ (K a *ᵥ φ') := by
        intro a
        rw [← ih hK' s hO hU (K a *ᵥ φ) (K a *ᵥ φ') (h ++ [a.val])]
        apply Finset.sum_congr rfl
        intro g hg
        rw [branch_sum_single O P rest (fun a' => K a' *ᵥ φ) h s a g hg,
          branch_sum_single O' P rest (fun a' => K a' *ᵥ φ') h s a g hg]
      rw [Finset.sum_congr rfl (fun a _ => this a)]
      exact kraus_inner K (hK m K (by simp)) φ φ'
    | pmsg b U =>
      simp only [transcripts, branch]
      rw [Finset.sum_biUnion (pwd_transcripts rest h (2 ^ b))]
      rw [Finset.sum_eq_single (P h b)]
      · rw [ih hK' s hO hU]
        exact inner_mulVec_of _ (unitary_ct_mul _) φ φ'
      · intro z _ hz
        apply Finset.sum_eq_zero
        intro g hg
        rw [branch_eq_zero' O P rest _ _ s g]
        · simp
        · intro hg'
          exact hz (Fin.ext (prefix_append_single_inj (mem_transcripts_prefix' hg)
            (mem_transcripts_prefix' hg')))
      · simp

end QStateSearch.QS4


open Matrix MeasureTheory

namespace QStateSearch.QS4

variable {D : ℕ} {W : Type} [Fintype W] [DecidableEq W]

omit [Fintype W] [DecidableEq W] in
theorem consistent_nil_right' (P : Prover) [Fintype W] [DecidableEq W] (l : List (Step D W)) (hp : List ℕ) :
    consistent P l hp [] = true := by
  cases l <;> simp [consistent]

theorem consistent_unitary' (P : Prover) (U : Matrix.unitaryGroup (Reg D W) ℂ) (rest : List (Step D W))
    (hp hr : List ℕ) : consistent P (.unitary U :: rest) hp hr = consistent P rest hp hr := by
  cases hr with
  | nil => simp [consistent_nil_right']
  | cons x hr => simp [consistent]

theorem consistent_query' (P : Prover) (rest : List (Step D W))
    (hp hr : List ℕ) : consistent P (.query :: rest) hp hr = consistent P rest hp hr := by
  cases hr with
  | nil => simp [consistent_nil_right']
  | cons x hr => simp [consistent]

theorem nq_cons_query (rest : List (Step D W)) : nq (.query :: rest) = nq rest + 1 := by
  simp [nq]

theorem nq_cons_unitary (U : Matrix.unitaryGroup (Reg D W) ℂ) (rest : List (Step D W)) :
    nq (.unitary U :: rest) = nq rest := by
  simp [nq]

theorem nq_cons_vmsg (m : ℕ) (K : Fin m → Matrix (Reg D W) (Reg D W) ℂ) (rest : List (Step D W)) :
    nq (.vmsg m K :: rest) = nq rest := by
  simp [nq]

theorem nq_cons_pmsg (b : ℕ) (U : Fin (2 ^ b) → Matrix.unitaryGroup (Reg D W) ℂ) (rest : List (Step D W)) :
    nq (.pmsg b U :: rest) = nq rest := by
  simp [nq]

theorem drop_of_prefix {h g : List ℕ} {x : ℕ} (hg : h ++ [x] <+: g) :
    g.drop h.length = x :: g.drop (h ++ [x]).length := by
  obtain ⟨r, rfl⟩ := hg
  simp

theorem dot_self_eq (φ : Reg D W → ℂ) : star φ ⬝ᵥ φ = ((∑ x, ‖φ x‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
  apply Finset.sum_congr rfl
  intro x _
  rw [Complex.star_def, Complex.conj_mul']

theorem branch_inner_hyb_gen (O O' : ℕ → Matrix (Fin D) (Fin D) ℂ) (P : Prover)
    (l : List (Step D W)) (hK : KrausOK l) (s t' : ℕ) (ht : t' < nq l)
    (hpre : ∀ s', s' < s + t' → O s' = 1 ∧ O' s' = 1)
    (hpost : ∀ s', s + t' < s' → O s' = O' s')
    (hU : ∀ s', s + t' < s' → O s' ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (φ : Reg D W → ℂ) (h : List ℕ) :
    ∑ g ∈ transcripts l h, star (branch O P l φ h s g) ⬝ᵥ branch O' P l φ h s g
      = ∑ g ∈ prefixTranscripts l t' h,
          if consistent P l h (g.drop h.length) then
            star (ctrlQuery (O (s + t')) *ᵥ prefixBranch l t' φ h g) ⬝ᵥ
              (ctrlQuery (O' (s + t')) *ᵥ prefixBranch l t' φ h g)
          else 0 := by
  induction l generalizing φ h s t' with
  | nil => simp [nq] at ht
  | cons st rest ih =>
    have hK' := krausOK_tail hK
    cases st with
    | unitary U =>
      rw [nq_cons_unitary] at ht
      simp only [transcripts, branch, prefixTranscripts, prefixBranch, consistent_unitary']
      exact ih hK' s t' ht hpre hpost hU _ h
    | query =>
      cases t' with
      | zero =>
        simp only [transcripts, branch, prefixTranscripts, prefixBranch, Nat.add_zero,
          Finset.sum_singleton, List.drop_length, consistent_nil_right', if_true]
        rw [branch_inner' O O' P rest hK' (s + 1) (fun s' hs' => hpost s' (by omega))
          (fun s' hs' => hU s' (by omega))]
      | succ t' =>
        rw [nq_cons_query] at ht
        have h1 := hpre s (by omega)
        simp only [transcripts, branch, prefixTranscripts, prefixBranch, consistent_query']
        rw [h1.1, h1.2]
        have e : s + (t' + 1) = s + 1 + t' := by omega
        rw [e]
        exact ih hK' (s + 1) t' (by omega) (fun s' hs' => hpre s' (by omega))
          (fun s' hs' => hpost s' (by omega)) (fun s' hs' => hU s' (by omega)) _ h
    | vmsg m K =>
      rw [nq_cons_vmsg] at ht
      simp only [transcripts, branch, prefixTranscripts, prefixBranch]
      rw [Finset.sum_biUnion (pwd_transcripts rest h m),
        Finset.sum_biUnion (pwd_prefixTranscripts rest t' h m)]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_congr rfl (fun g hg => by
        rw [branch_sum_single O P rest (fun a' => K a' *ᵥ φ) h s a g hg,
          branch_sum_single O' P rest (fun a' => K a' *ᵥ φ) h s a g hg])]
      rw [ih hK' s t' ht hpre hpost hU (K a *ᵥ φ) (h ++ [a.val])]
      apply Finset.sum_congr rfl
      intro g hg
      rw [prefixBranch_sum_single rest t' (fun a' => K a' *ᵥ φ) h a g hg,
        drop_of_prefix (mem_prefixTranscripts_prefix' hg)]
      simp [consistent]
    | pmsg b U =>
      rw [nq_cons_pmsg] at ht
      simp only [transcripts, branch, prefixTranscripts, prefixBranch]
      rw [Finset.sum_biUnion (pwd_transcripts rest h (2 ^ b)),
        Finset.sum_biUnion (pwd_prefixTranscripts rest t' h (2 ^ b))]
      rw [Finset.sum_eq_single (P h b), Finset.sum_eq_single (P h b)]
      · rw [ih hK' s t' ht hpre hpost hU _ (h ++ [(P h b).val])]
        apply Finset.sum_congr rfl
        intro g hg
        rw [prefixBranch_sum_single rest t' (fun z => (U z : Matrix (Reg D W) (Reg D W) ℂ) *ᵥ φ) h
          (P h b) g hg, drop_of_prefix (mem_prefixTranscripts_prefix' hg)]
        simp [consistent]
      · intro z _ hz
        apply Finset.sum_eq_zero
        intro g hg
        rw [drop_of_prefix (mem_prefixTranscripts_prefix' hg)]
        have : (P h b).val ≠ z.val := fun e => hz (Fin.ext e).symm
        simp [consistent, this]
      · simp
      · intro z _ hz
        apply Finset.sum_eq_zero
        intro g hg
        rw [branch_eq_zero' O P rest _ _ s g]
        · simp
        · intro hg'
          exact hz (Fin.ext (prefix_append_single_inj (mem_transcripts_prefix' hg)
            (mem_transcripts_prefix' hg')))
      · simp

theorem prefix_weights_gen' (P : Prover) (l : List (Step D W)) (hK : KrausOK l) (t : ℕ)
    (φ : Reg D W → ℂ) (h : List ℕ) :
    ∑ g ∈ prefixTranscripts l t h,
        (if consistent P l h (g.drop h.length) then ∑ x, ‖prefixBranch l t φ h g x‖ ^ 2 else 0)
      = ∑ x, ‖φ x‖ ^ 2 := by
  induction l generalizing φ h t with
  | nil => simp [prefixTranscripts, prefixBranch, consistent_nil_right']
  | cons st rest ih =>
    have hK' := krausOK_tail hK
    have normU : ∀ M : Matrix (Reg D W) (Reg D W) ℂ, Mᴴ * M = 1 →
        ∑ x, ‖(M *ᵥ φ) x‖ ^ 2 = ∑ x, ‖φ x‖ ^ 2 := by
      intro M hM
      have := inner_mulVec_of M hM φ φ
      rw [dot_self_eq, dot_self_eq] at this
      exact_mod_cast this
    cases st with
    | unitary U =>
      simp only [prefixTranscripts, prefixBranch, consistent_unitary']
      rw [ih hK' t _ h, normU _ (unitary_ct_mul U)]
    | query =>
      cases t with
      | zero =>
        simp [prefixTranscripts, prefixBranch, consistent_nil_right']
      | succ t =>
        simp only [prefixTranscripts, prefixBranch, consistent_query']
        rw [ih hK' t _ h, ctrlQuery_one, one_mulVec]
    | vmsg m K =>
      simp only [prefixTranscripts, prefixBranch]
      rw [Finset.sum_biUnion (pwd_prefixTranscripts rest t h m)]
      have : ∀ a : Fin m, ∑ g ∈ prefixTranscripts rest t (h ++ [a.val]),
          (if consistent P (.vmsg m K :: rest) h (g.drop h.length) then
            ∑ x, ‖(∑ a', prefixBranch rest t (K a' *ᵥ φ) (h ++ [a'.val]) g) x‖ ^ 2 else 0)
          = ∑ x, ‖(K a *ᵥ φ) x‖ ^ 2 := by
        intro a
        rw [← ih hK' t (K a *ᵥ φ) (h ++ [a.val])]
        apply Finset.sum_congr rfl
        intro g hg
        rw [prefixBranch_sum_single rest t (fun a' => K a' *ᵥ φ) h a g hg,
          drop_of_prefix (mem_prefixTranscripts_prefix' hg)]
        simp [consistent]
      rw [Finset.sum_congr rfl (fun a _ => this a)]
      have hk := kraus_inner K (hK m K (by simp)) φ φ
      simp_rw [dot_self_eq] at hk
      exact_mod_cast hk
    | pmsg b U =>
      simp only [prefixTranscripts, prefixBranch]
      rw [Finset.sum_biUnion (pwd_prefixTranscripts rest t h (2 ^ b))]
      rw [Finset.sum_eq_single (P h b)]
      · rw [← normU _ (unitary_ct_mul (U (P h b))), ← ih hK' t _ (h ++ [(P h b).val])]
        apply Finset.sum_congr rfl
        intro g hg
        rw [prefixBranch_sum_single rest t (fun z => (U z : Matrix (Reg D W) (Reg D W) ℂ) *ᵥ φ) h
          (P h b) g hg, drop_of_prefix (mem_prefixTranscripts_prefix' hg)]
        simp [consistent]
      · intro z _ hz
        apply Finset.sum_eq_zero
        intro g hg
        rw [drop_of_prefix (mem_prefixTranscripts_prefix' hg)]
        have : (P h b).val ≠ z.val := fun e => hz (Fin.ext e).symm
        simp [consistent, this]
      · simp

end QStateSearch.QS4


open Matrix MeasureTheory
open scoped ComplexOrder

namespace QStateSearch.QS4

variable {D : ℕ} {W : Type} [Fintype W] [DecidableEq W]

theorem acc_nonneg_le_one' (V : Verifier D W) (O : ℕ → Matrix (Fin D) (Fin D) ℂ)
    (hU : ∀ s, O s ∈ Matrix.unitaryGroup (Fin D) ℂ) (P : Prover) :
    0 ≤ acc V O P ∧ acc V O P ≤ 1 := by
  have hpsd := V.accept_psd
  have hle := V.accept_le_one
  have key : ∀ v : Reg D W → ℂ, 0 ≤ (star v ⬝ᵥ (V.accept *ᵥ v)).re ∧
      (star v ⬝ᵥ (V.accept *ᵥ v)).re ≤ (star v ⬝ᵥ v).re := by
    intro v
    have h1 := (Complex.nonneg_iff.mp (hpsd.dotProduct_mulVec_nonneg v)).1
    have h2 := (Complex.nonneg_iff.mp (hle.dotProduct_mulVec_nonneg v)).1
    rw [sub_mulVec, one_mulVec, dotProduct_sub, Complex.sub_re] at h2
    exact ⟨h1, by linarith⟩
  have htot : ∑ g ∈ transcripts V.steps [],
      (star (branch O P V.steps V.init [] 0 g) ⬝ᵥ branch O P V.steps V.init [] 0 g).re = 1 := by
    rw [← Complex.re_sum, branch_inner' O O P V.steps (krausOK_verifier V) 0 (fun _ _ => rfl)
      (fun s _ => hU s), dot_self_eq, V.init_norm]
    simp
  unfold acc
  constructor
  · exact Finset.sum_nonneg fun g _ => (key _).1
  · calc _ ≤ _ := Finset.sum_le_sum fun g _ => (key _).2
      _ = 1 := htot

theorem branch_congr (O O' : ℕ → Matrix (Fin D) (Fin D) ℂ) (P : Prover) (l : List (Step D W))
    (φ : Reg D W → ℂ) (h : List ℕ) (s : ℕ)
    (hO : ∀ s', s ≤ s' → s' < s + nq l → O s' = O' s') :
    branch O P l φ h s = branch O' P l φ h s := by
  induction l generalizing φ h s with
  | nil => rfl
  | cons st rest ih =>
    cases st with
    | unitary U =>
      rw [nq_cons_unitary] at hO
      simp only [branch]; exact ih _ _ _ hO
    | query =>
      rw [nq_cons_query] at hO
      simp only [branch]
      rw [hO s le_rfl (by omega)]
      exact ih _ _ _ (fun s' h1 h2 => hO s' (by omega) (by omega))
    | vmsg m K =>
      rw [nq_cons_vmsg] at hO
      simp only [branch]
      funext g
      exact Finset.sum_congr rfl fun a _ => by rw [ih _ _ _ hO]
    | pmsg b U =>
      rw [nq_cons_pmsg] at hO
      simp only [branch]; exact ih _ _ _ hO

theorem acc_congr' (V : Verifier D W) (O O' : ℕ → Matrix (Fin D) (Fin D) ℂ) (P : Prover)
    (hO : ∀ s, s < numQueries V → O s = O' s) : acc V O P = acc V O' P := by
  unfold acc
  rw [branch_congr O O' P V.steps V.init [] 0 (fun s' _ h2 => hO s' (by simpa [numQueries_eq_nq] using h2))]

theorem dot_self_eq_fin (ψ : Fin D → ℂ) : star ψ ⬝ᵥ ψ = ((∑ x, ‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
  apply Finset.sum_congr rfl
  intro x _
  rw [Complex.star_def, Complex.conj_mul']

theorem refl_mem_unitary' (ψ : EuclideanSpace ℂ (Fin D)) (hψ : ‖ψ‖ = 1) :
    refl ψ ∈ Matrix.unitaryGroup (Fin D) ℂ := by
  have hs : ∑ i, ‖ψ i‖ ^ 2 = 1 := by
    have := EuclideanSpace.norm_eq ψ
    rw [hψ] at this
    have h2 := congrArg (· ^ 2) this
    simp only [one_pow] at h2
    rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)] at h2
    exact h2.symm
  have hn : star (⇑ψ) ⬝ᵥ (⇑ψ) = 1 := by
    rw [dot_self_eq_fin]; exact_mod_cast hs
  set Q := vecMulVec (⇑ψ) (star ⇑ψ) with hQdef
  have hQ : Q * Q = Q := by
    rw [hQdef, vecMulVec_mul_vecMulVec, hn, one_smul]
  have hQh : Qᴴ = Q := by
    rw [hQdef, conjTranspose_vecMulVec, star_star]
  rw [mem_unitaryGroup_iff']
  unfold refl
  rw [← hQdef, star_eq_conjTranspose, conjTranspose_sub, conjTranspose_one,
    conjTranspose_smul, hQh]
  have h2 : star (2 : ℂ) = 2 := by simp
  rw [h2, sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, smul_mul_smul_comm, hQ]
  module

theorem continuous_refl' : Continuous fun ψ : EuclideanSpace ℂ (Fin D) => refl ψ := by
  unfold refl
  have hc : Continuous fun ψ : EuclideanSpace ℂ (Fin D) => (⇑ψ : Fin D → ℂ) :=
    PiLp.continuous_ofLp 2 _
  exact continuous_const.sub (Continuous.const_smul (hc.matrix_vecMulVec (continuous_star.comp hc)) (2 : ℂ))

theorem continuous_ctrlQuery {X : Type*} [TopologicalSpace X] (O : X → Matrix (Fin D) (Fin D) ℂ)
    (hO : Continuous O) : Continuous fun x => ctrlQuery (W := W) (O x) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [ctrlQuery, Matrix.of_apply]
  split_ifs
  · exact continuous_const
  · exact continuous_const
  · exact hO.matrix_elem _ _
  · exact continuous_const

theorem continuous_branch {X : Type*} [TopologicalSpace X] (O : X → ℕ → Matrix (Fin D) (Fin D) ℂ)
    (hO : ∀ s, Continuous fun x => O x s) (P : Prover) (l : List (Step D W)) :
    ∀ (φ : X → Reg D W → ℂ), Continuous φ → ∀ (h : List ℕ) (s : ℕ) (g : List ℕ),
      Continuous fun x => branch (O x) P l (φ x) h s g := by
  induction l with
  | nil =>
    intro φ hφ h s g
    simp only [branch]
    split_ifs
    · exact hφ
    · exact continuous_const
  | cons st rest ih =>
    intro φ hφ h s g
    cases st with
    | unitary U => exact ih _ (continuous_const.matrix_mulVec hφ) _ _ _
    | query => exact ih _ ((continuous_ctrlQuery _ (hO s)).matrix_mulVec hφ) _ _ _
    | vmsg m K =>
      simp only [branch]
      exact continuous_finsetSum _ fun a _ => ih _ (continuous_const.matrix_mulVec hφ) _ _ _
    | pmsg b U => exact ih _ (continuous_const.matrix_mulVec hφ) _ _ _

theorem continuous_acc' {X : Type*} [TopologicalSpace X] (V : Verifier D W)
    (O : X → ℕ → Matrix (Fin D) (Fin D) ℂ) (hO : ∀ s, Continuous fun x => O x s) (P : Prover) :
    Continuous fun x => acc V (O x) P := by
  unfold acc
  refine continuous_finsetSum _ fun g _ => ?_
  have hb := continuous_branch O hO P V.steps (fun _ => V.init) continuous_const [] 0 g
  exact Complex.continuous_re.comp (hb.star.dotProduct (continuous_const.matrix_mulVec hb))

/-- Queried (transcript, length) pairs. -/
def queries : List (Step D W) → List ℕ → Finset (List ℕ × ℕ)
  | [], _ => ∅
  | .unitary _ :: rest, h => queries rest h
  | .query :: rest, h => queries rest h
  | .vmsg m _ :: rest, h => Finset.univ.biUnion fun a : Fin m => queries rest (h ++ [a.val])
  | .pmsg b _ :: rest, h =>
      insert (h, b) (Finset.univ.biUnion fun z : Fin (2 ^ b) => queries rest (h ++ [z.val]))

theorem branch_eq_of_agree (O : ℕ → Matrix (Fin D) (Fin D) ℂ) (P P' : Prover)
    (l : List (Step D W)) (h : List ℕ)
    (hag : ∀ x ∈ queries l h, P x.1 x.2 = P' x.1 x.2) (φ : Reg D W → ℂ) (s : ℕ) :
    branch O P l φ h s = branch O P' l φ h s := by
  induction l generalizing φ h s with
  | nil => rfl
  | cons st rest ih =>
    cases st with
    | unitary U => simp only [branch]; exact ih _ hag _ _
    | query => simp only [branch]; exact ih _ hag _ _
    | vmsg m K =>
      simp only [branch]
      funext g
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [ih (h ++ [a.val]) (fun x hx => hag x (by
        simp only [queries, Finset.mem_biUnion, Finset.mem_univ, true_and]; exact ⟨a, hx⟩))]
    | pmsg b U =>
      simp only [branch]
      have e : P h b = P' h b := hag (h, b) (by simp [queries])
      rw [e]
      exact ih _ (fun x hx => hag x (by
        simp only [queries, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact Or.inr ⟨P' h b, hx⟩)) _ _

theorem finite_provers' (V : Verifier D W) : ∃ S : Finset Prover, ∀ P : Prover, ∃ P' ∈ S,
    ∀ O : ℕ → Matrix (Fin D) (Fin D) ℂ,
      branch O P V.steps V.init [] 0 = branch O P' V.steps V.init [] 0 := by
  classical
  let Q := queries V.steps []
  let rep : ((x : Q) → Fin (2 ^ x.1.2)) → Prover := fun k h b =>
    if hx : (h, b) ∈ Q then k ⟨(h, b), hx⟩ else ⟨0, Nat.two_pow_pos b⟩
  refine ⟨Finset.univ.image rep, fun P => ⟨rep (fun x => P x.1.1 x.1.2),
    Finset.mem_image_of_mem _ (Finset.mem_univ _), fun O => ?_⟩⟩
  apply branch_eq_of_agree
  intro x hx
  obtain ⟨h, b⟩ := x
  simp [rep, Q, hx]

end QStateSearch.QS4

open Matrix MeasureTheory
open scoped ComplexOrder

namespace QStateSearch.QS4

variable {D : ℕ} {W : Type} [Fintype W] [DecidableEq W]

/-! ## Support / prefix structure -/

theorem mem_transcripts_prefix {l : List (Step D W)} {h g : List ℕ} :
    g ∈ transcripts l h → h <+: g := mem_transcripts_prefix'

theorem branch_eq_zero (O : ℕ → Matrix (Fin D) (Fin D) ℂ) (P : Prover) (l : List (Step D W))
    (φ : Reg D W → ℂ) (h : List ℕ) (s : ℕ) (g : List ℕ) (hg : g ∉ transcripts l h) :
    branch O P l φ h s g = 0 := branch_eq_zero' O P l φ h s g hg

theorem mem_prefixTranscripts_prefix {l : List (Step D W)} {t : ℕ} {h g : List ℕ} :
    g ∈ prefixTranscripts l t h → h <+: g := mem_prefixTranscripts_prefix'

theorem prefixBranch_eq_zero (l : List (Step D W)) (t : ℕ) (φ : Reg D W → ℂ) (h g : List ℕ)
    (hg : g ∉ prefixTranscripts l t h) : prefixBranch l t φ h g = 0 := prefixBranch_eq_zero' l t φ h g hg

/-! ## Isometry of the run (fixed deterministic prover) -/

/-- The run is an isometry: inner products are preserved, summed over complete transcripts,
when the two schedules agree and are unitary on all slots `≥ s`. -/
theorem branch_inner (O O' : ℕ → Matrix (Fin D) (Fin D) ℂ) (P : Prover) (l : List (Step D W))
    (hK : KrausOK l) (s : ℕ) (hO : ∀ s', s ≤ s' → O s' = O' s')
    (hU : ∀ s', s ≤ s' → O s' ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (φ φ' : Reg D W → ℂ) (h : List ℕ) :
    ∑ g ∈ transcripts l h, star (branch O P l φ h s g) ⬝ᵥ branch O' P l φ' h s g
      = star φ ⬝ᵥ φ' := branch_inner' O O' P l hK s hO hU φ φ' h

/-- Hybrid inner product: two schedules that are the identity before slot `t` and agree
(and are unitary) after slot `t`. The total inner product of the two final runs is the sum over
identity-prefix transcripts consistent with `P` of the inner products of the two query outputs. -/
theorem branch_inner_hyb (O O' : ℕ → Matrix (Fin D) (Fin D) ℂ) (P : Prover)
    (l : List (Step D W)) (hK : KrausOK l) (t : ℕ) (ht : t < nq l)
    (hpre : ∀ s', s' < t → O s' = 1 ∧ O' s' = 1)
    (hpost : ∀ s', t < s' → O s' = O' s')
    (hU : ∀ s', t < s' → O s' ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (φ : Reg D W → ℂ) :
    ∑ g ∈ transcripts l [], star (branch O P l φ [] 0 g) ⬝ᵥ branch O' P l φ [] 0 g
      = ∑ g ∈ prefixTranscripts l t [],
          if consistent P l [] g then
            star (ctrlQuery (O t) *ᵥ prefixBranch l t φ [] g) ⬝ᵥ
              (ctrlQuery (O' t) *ᵥ prefixBranch l t φ [] g)
          else 0 := by
  have := branch_inner_hyb_gen O O' P l hK 0 t ht (by simpa using hpre) (by simpa using hpost)
    (by simpa using hU) φ []
  simpa using this

/-- Weights of the identity-prefix execution against a fixed prover sum to the squared norm of
the start vector (general prefix `h`). -/
theorem prefix_weights_gen (P : Prover) (l : List (Step D W)) (hK : KrausOK l) (t : ℕ)
    (φ : Reg D W → ℂ) (h : List ℕ) :
    ∑ g ∈ prefixTranscripts l t h,
        (if consistent P l h (g.drop h.length) then ∑ x, ‖prefixBranch l t φ h g x‖ ^ 2 else 0)
      = ∑ x, ‖φ x‖ ^ 2 := prefix_weights_gen' P l hK t φ h

theorem prefix_weights (P : Prover) (V : Verifier D W) (t : ℕ) :
    ∑ g ∈ prefixTranscripts V.steps t [],
        (if consistent P V.steps [] g then ∑ x, ‖prefixBranch V.steps t V.init [] g x‖ ^ 2 else 0)
      = 1 := by
  have := prefix_weights_gen P V.steps (krausOK_verifier V) t V.init []
  simpa [V.init_norm] using this

/-! ## Acceptance probabilities -/

theorem acc_nonneg_le_one (V : Verifier D W) (O : ℕ → Matrix (Fin D) (Fin D) ℂ)
    (hU : ∀ s, O s ∈ Matrix.unitaryGroup (Fin D) ℂ) (P : Prover) :
    0 ≤ acc V O P ∧ acc V O P ≤ 1 := acc_nonneg_le_one' V O hU P

/-- The run only looks at the slots `< numQueries V`. -/
theorem acc_congr (V : Verifier D W) (O O' : ℕ → Matrix (Fin D) (Fin D) ℂ) (P : Prover)
    (hO : ∀ s, s < numQueries V → O s = O' s) : acc V O P = acc V O' P := acc_congr' V O O' P hO

/-- Only finitely many provers matter: every prover has the same runs as one from a fixed
finite set. -/
theorem finite_provers (V : Verifier D W) : ∃ S : Finset Prover, ∀ P : Prover, ∃ P' ∈ S,
    ∀ O : ℕ → Matrix (Fin D) (Fin D) ℂ,
      branch O P V.steps V.init [] 0 = branch O P' V.steps V.init [] 0 := finite_provers' V

theorem refl_mem_unitary (ψ : EuclideanSpace ℂ (Fin D)) (hψ : ‖ψ‖ = 1) :
    refl ψ ∈ Matrix.unitaryGroup (Fin D) ℂ := refl_mem_unitary' ψ hψ

theorem continuous_refl : Continuous fun ψ : EuclideanSpace ℂ (Fin D) => refl ψ := continuous_refl'

/-- Continuity of acceptance probabilities in the oracle schedule entries. -/
theorem continuous_acc {X : Type*} [TopologicalSpace X] (V : Verifier D W)
    (O : X → ℕ → Matrix (Fin D) (Fin D) ℂ) (hO : ∀ s, Continuous fun x => O x s) (P : Prover) :
    Continuous fun x => acc V (O x) P := continuous_acc' V O hO P

end QStateSearch.QS4

-- ===== from Solutions/QS4_Fid.lean =====

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

namespace QStateSearch.QS4

variable {D : ℕ} {W : Type} [Fintype W] [DecidableEq W]

theorem f5nq_nil : nq ([] : List (Step D W)) = 0 := rfl
theorem f5nq_cons_unitary (U) (rest : List (Step D W)) : nq (Step.unitary U :: rest) = nq rest := by
  simp [nq]
theorem f5nq_cons_query (rest : List (Step D W)) : nq (Step.query :: rest) = nq rest + 1 := by
  simp [nq]
theorem f5nq_cons_vmsg (m K) (rest : List (Step D W)) : nq (Step.vmsg m K :: rest) = nq rest := by
  simp [nq]
theorem f5nq_cons_pmsg (b U) (rest : List (Step D W)) : nq (Step.pmsg b U :: rest) = nq rest := by
  simp [nq]

theorem prefix_single_inj {h g : List ℕ} {a a' : ℕ} (h1 : h ++ [a] <+: g) (h2 : h ++ [a'] <+: g) :
    a = a' := by
  obtain ⟨r1, hr1⟩ := h1
  obtain ⟨r2, hr2⟩ := h2
  rw [← hr2] at hr1
  simp at hr1
  exact hr1.1

theorem branch_zero_vec (O : ℕ → Matrix (Fin D) (Fin D) ℂ) (P : Prover) (l : List (Step D W)) :
    ∀ (h : List ℕ) (s : ℕ), branch O P l 0 h s = 0 := by
  induction l with
  | nil => intro h s; funext g; simp [branch]
  | cons st rest ih =>
    intro h s
    cases st with
    | unitary U => simp only [branch, mulVec_zero]; exact ih h s
    | query => simp only [branch, mulVec_zero]; exact ih h (s + 1)
    | vmsg m K => funext g; simp only [branch, mulVec_zero, ih]; simp
    | pmsg b U => simp only [branch, mulVec_zero]; exact ih _ s

theorem disj_vmsg (l : List (Step D W)) (h : List ℕ) (m : ℕ) :
    (Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin m)))
      fun a : Fin m => transcripts l (h ++ [a.val])) := by
  intro a _ a' _ hne
  refine Finset.disjoint_left.2 fun g h1 h2 => hne ?_
  exact Fin.ext (prefix_single_inj (mem_transcripts_prefix h1) (mem_transcripts_prefix h2))

theorem disj_pmsg (l : List (Step D W)) (h : List ℕ) (b : ℕ) :
    (Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (2 ^ b))))
      fun a : Fin (2 ^ b) => transcripts l (h ++ [a.val])) := disj_vmsg l h (2 ^ b)

/-- Composition of runs over an appended step list, for functionals vanishing at `0`. -/
theorem sum_branch_append (O : ℕ → Matrix (Fin D) (Fin D) ℂ) (P : Prover)
    (F : (Reg D W → ℂ) → ℝ) (hF : F 0 = 0) (l2 : List (Step D W)) (l1 : List (Step D W)) :
    ∀ (φ : Reg D W → ℂ) (h : List ℕ) (s : ℕ),
    ∑ g' ∈ transcripts (l1 ++ l2) h, F (branch O P (l1 ++ l2) φ h s g') =
      ∑ g ∈ transcripts l1 h, ∑ g' ∈ transcripts l2 g,
        F (branch O P l2 (branch O P l1 φ h s g) g (s + nq l1) g') := by
  induction l1 with
  | nil => intro φ h s; simp [branch, transcripts, f5nq_nil]
  | cons st rest ih =>
    intro φ h s
    cases st with
    | unitary U =>
      simp only [List.cons_append, branch, transcripts, f5nq_cons_unitary]
      exact ih _ h s
    | query =>
      simp only [List.cons_append, branch, transcripts, f5nq_cons_query]
      rw [ih _ h (s + 1)]
      apply Finset.sum_congr rfl; intro g _; apply Finset.sum_congr rfl; intro g' _
      rw [show s + 1 + nq rest = s + (nq rest + 1) by omega]
    | vmsg m K =>
      simp only [List.cons_append, branch, transcripts]
      rw [Finset.sum_biUnion (disj_vmsg _ h m), Finset.sum_biUnion (disj_vmsg _ h m),
        f5nq_cons_vmsg]
      apply Finset.sum_congr rfl
      intro a _
      have e1 : ∀ g' ∈ transcripts (rest ++ l2) (h ++ [a.val]),
          (∑ a' : Fin m, branch O P (rest ++ l2) (K a' *ᵥ φ) (h ++ [a'.val]) s g') =
            branch O P (rest ++ l2) (K a *ᵥ φ) (h ++ [a.val]) s g' := by
        intro g' hg'
        refine Finset.sum_eq_single a (fun a' _ hne => ?_) (by simp)
        apply branch_eq_zero
        intro hmem
        exact hne (Fin.ext (prefix_single_inj (mem_transcripts_prefix hmem)
          (mem_transcripts_prefix hg')))
      have e2 : ∀ g ∈ transcripts rest (h ++ [a.val]),
          (∑ a' : Fin m, branch O P rest (K a' *ᵥ φ) (h ++ [a'.val]) s g) =
            branch O P rest (K a *ᵥ φ) (h ++ [a.val]) s g := by
        intro g hg
        refine Finset.sum_eq_single a (fun a' _ hne => ?_) (by simp)
        apply branch_eq_zero
        intro hmem
        exact hne (Fin.ext (prefix_single_inj (mem_transcripts_prefix hmem)
          (mem_transcripts_prefix hg)))
      rw [Finset.sum_congr rfl (fun g' hg' => congrArg F (e1 g' hg'))]
      conv_rhs => rw [Finset.sum_congr rfl (fun g hg => by rw [e2 g hg])]
      exact ih _ _ s
    | pmsg b U =>
      simp only [List.cons_append, branch, transcripts, f5nq_cons_pmsg]
      set z0 := P h b
      have hsub1 : transcripts (rest ++ l2) (h ++ [z0.val]) ⊆
          Finset.univ.biUnion fun z : Fin (2 ^ b) => transcripts (rest ++ l2) (h ++ [z.val]) :=
        Finset.subset_biUnion_of_mem (fun z : Fin (2 ^ b) => transcripts (rest ++ l2) (h ++ [z.val]))
          (Finset.mem_univ z0)
      have hsub2 : transcripts rest (h ++ [z0.val]) ⊆
          Finset.univ.biUnion fun z : Fin (2 ^ b) => transcripts rest (h ++ [z.val]) :=
        Finset.subset_biUnion_of_mem (fun z : Fin (2 ^ b) => transcripts rest (h ++ [z.val]))
          (Finset.mem_univ z0)
      rw [← Finset.sum_subset hsub1 (fun g' _ hg' => by rw [branch_eq_zero _ _ _ _ _ _ _ hg', hF]),
        ← Finset.sum_subset hsub2 (fun g _ hg => by
          rw [branch_eq_zero _ _ _ _ _ _ _ hg, branch_zero_vec]; simp [hF])]
      exact ih _ _ s

/-! ## The test gadget -/

/-- Hadamard on the control qubit. -/
noncomputable def hc : Matrix (Fin 2) (Fin 2) ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • !![(1 : ℂ), 1; 1, -1]

noncomputable def Hm : Matrix (Reg D W) (Reg D W) ℂ := hc ⊗ₖ (1 : Matrix (Fin D × W) (Fin D × W) ℂ)

/-- Reset instrument: `Kr a` maps control value `a` to control `0`. -/
noncomputable def Kr (a : Fin 2) : Matrix (Reg D W) (Reg D W) ℂ :=
  Matrix.single 0 a (1 : ℂ) ⊗ₖ (1 : Matrix (Fin D × W) (Fin D × W) ℂ)

noncomputable def Acc1 : Matrix (Reg D W) (Reg D W) ℂ :=
  Matrix.diagonal fun x => if x.1 = 1 then 1 else 0

theorem sqrt2_inv_sq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  push_cast; ring

theorem hc_unitary : hcᴴ * hc = 1 := by
  have hs : star (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := Complex.conj_ofReal _
  have hM : (!![(1:ℂ), 1; 1, -1])ᴴ * !![(1:ℂ), 1; 1, -1] = (2:ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  rw [hc, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hM, smul_smul, smul_smul, hs]
  convert one_smul ℂ (1 : Matrix (Fin 2) (Fin 2) ℂ) using 2
  linear_combination 2 * sqrt2_inv_sq

theorem Hm_mem : (Hm : Matrix (Reg D W) (Reg D W) ℂ) ∈ Matrix.unitaryGroup (Reg D W) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  show (hc ⊗ₖ (1 : Matrix (Fin D × W) (Fin D × W) ℂ))ᴴ * (hc ⊗ₖ 1) = 1
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, hc_unitary, conjTranspose_one, one_mul,
    one_kronecker_one]

theorem Kr_complete : ∑ a, (Kr a : Matrix (Reg D W) (Reg D W) ℂ)ᴴ * Kr a = 1 := by
  simp only [Kr, conjTranspose_kronecker, ← mul_kronecker_mul, conjTranspose_one, one_mul,
    Fin.sum_univ_two]
  rw [← add_kronecker]
  have : (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ))ᴴ * Matrix.single 0 0 1 +
      (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ))ᴴ * Matrix.single 0 1 1 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply, Matrix.conjTranspose_apply]
  rw [this, one_kronecker_one]

theorem kron_one_mulVec (A : Matrix (Fin 2) (Fin 2) ℂ) (v : Reg D W → ℂ) (x : Reg D W) :
    ((A ⊗ₖ (1 : Matrix (Fin D × W) (Fin D × W) ℂ)) *ᵥ v) x = ∑ c, A x.1 c * v (c, x.2) := by
  simp only [mulVec, dotProduct]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro c _
  simp [kroneckerMap_apply, Matrix.one_apply, ite_mul, mul_ite]

theorem Kr_mulVec (a : Fin 2) (v : Reg D W → ℂ) (x : Reg D W) :
    (Kr a *ᵥ v) x = if x.1 = 0 then v (a, x.2) else 0 := by
  rw [Kr, kron_one_mulVec]
  obtain ⟨c, y⟩ := x
  fin_cases a <;> fin_cases c <;> simp [Matrix.single_apply, Fin.sum_univ_two]

theorem Hm_mulVec (v : Reg D W → ℂ) (x : Reg D W) :
    (Hm *ᵥ v) x = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
      (v (0, x.2) + (if x.1 = 0 then 1 else -1) * v (1, x.2)) := by
  rw [Hm, kron_one_mulVec, Fin.sum_univ_two]
  obtain ⟨c, y⟩ := x
  fin_cases c <;> simp [hc] <;> ring

theorem ctrlQuery_mulVec (O : Matrix (Fin D) (Fin D) ℂ) (v : Reg D W → ℂ) (x : Reg D W) :
    (ctrlQuery O *ᵥ v) x =
      if x.1 = 0 then v x else ∑ j, O x.2.1 j * v (x.1, j, x.2.2) := by
  obtain ⟨c, i, w⟩ := x
  simp only [mulVec, dotProduct, ctrlQuery, Matrix.of_apply]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single c (fun c' _ hc' => by
      apply Finset.sum_eq_zero; intro y _
      simp [Ne.symm hc']) (by simp)]
  rw [Fintype.sum_prod_type]
  split_ifs with h0
  · rw [Finset.sum_eq_single i (fun j _ hj => by
      apply Finset.sum_eq_zero; intro w' _; simp [Ne.symm hj]) (by simp)]
    rw [Finset.sum_eq_single w (fun w' _ hw => by simp [Ne.symm hw]) (by simp)]
    simp [h0]
  · apply Finset.sum_congr rfl; intro j _
    rw [Finset.sum_eq_single w (fun w' _ hw => by simp [Ne.symm hw]) (by simp)]
    simp [h0]

/-- The tail of the test: reset, Hadamard, controlled query, Hadamard. -/
noncomputable def tail : List (Step D W) :=
  [Step.vmsg 2 Kr, Step.unitary ⟨Hm, Hm_mem⟩, Step.query, Step.unitary ⟨Hm, Hm_mem⟩]

theorem tail_vec (O : Matrix (Fin D) (Fin D) ℂ) (a : Fin 2) (φ : Reg D W → ℂ) (y : Fin D × W) :
    (Hm *ᵥ (ctrlQuery O *ᵥ (Hm *ᵥ (Kr a *ᵥ φ)))) (1, y) =
      (1 / 2 : ℂ) * (φ (a, y) - ∑ j, O y.1 j * φ (a, j, y.2)) := by
  set r : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) with hr
  have h1 : Kr a *ᵥ φ = fun x => if x.1 = 0 then φ (a, x.2) else 0 := funext (Kr_mulVec a φ)
  have h2 : Hm *ᵥ (Kr a *ᵥ φ) = fun x => r * φ (a, x.2) := by
    funext x; rw [Hm_mulVec, h1]; simp [hr]
  have h3 : ctrlQuery O *ᵥ (Hm *ᵥ (Kr a *ᵥ φ)) = fun x =>
      if x.1 = 0 then r * φ (a, x.2) else ∑ j, O x.2.1 j * (r * φ (a, j, x.2.2)) := by
    funext x; rw [ctrlQuery_mulVec, h2]
  rw [Hm_mulVec, h3]
  simp only [if_true, show ((1 : Fin 2) = 0) = False by decide, if_false]
  have hs : ∑ j, O y.1 j * (r * φ (a, j, y.2)) = r * ∑ j, O y.1 j * φ (a, j, y.2) := by
    rw [Finset.mul_sum]; congr 1; funext j; ring
  rw [hs]
  linear_combination (φ (a, y) - ∑ j, O y.1 j * φ (a, j, y.2)) * sqrt2_inv_sq


theorem F_eq (v : Reg D W → ℂ) :
    (star v ⬝ᵥ (Acc1 *ᵥ v)).re = ∑ y : Fin D × W, ‖v (1, y)‖ ^ 2 := by
  simp only [Acc1, mulVec_diagonal, dotProduct]
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [Fin.isValue, show ((0 : Fin 2) = 1) = False by decide, if_false, zero_mul, mul_zero,
    Finset.sum_const_zero, zero_add, if_true, one_mul, Complex.re_sum]
  apply Finset.sum_congr rfl; intro y _
  rw [Pi.star_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

theorem tail_sum (O : Matrix (Fin D) (Fin D) ℂ) (P : Prover) (φ : Reg D W → ℂ) (g : List ℕ) (s : ℕ) :
    ∑ g' ∈ transcripts (tail (D := D) (W := W)) g,
        (star (branch (fun _ => O) P tail φ g s g') ⬝ᵥ (Acc1 *ᵥ branch (fun _ => O) P tail φ g s g')).re
      = ∑ a : Fin 2, ∑ y : Fin D × W, ‖(Hm *ᵥ (ctrlQuery O *ᵥ (Hm *ᵥ (Kr a *ᵥ φ)))) (1, y)‖ ^ 2 := by
  simp only [tail, transcripts]
  have hd : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 2)))
      fun a : Fin 2 => ({g ++ [a.val]} : Finset (List ℕ)) := by
    intro a _ a' _ hne
    simp only [Function.onFun, Finset.disjoint_singleton_left, Finset.mem_singleton]
    intro he; apply hne; simpa [Fin.ext_iff] using he
  rw [Finset.sum_biUnion hd]
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.sum_singleton]
  simp only [branch]
  rw [Finset.sum_eq_single a (fun a' _ hne => by
      rw [if_neg]; intro he; apply hne; simp at he; exact Fin.ext he.symm) (by simp)]
  rw [if_pos rfl, F_eq]

theorem refl_test_a (ψ : EuclideanSpace ℂ (Fin D)) (hψ : ‖ψ‖ = 1) (φ : Reg D W → ℂ) (a : Fin 2) :
    ∑ y : Fin D × W, ‖(Hm *ᵥ (ctrlQuery (refl ψ) *ᵥ (Hm *ᵥ (Kr a *ᵥ φ)))) (1, y)‖ ^ 2
      = ∑ w : W, ‖∑ i : Fin D, star (ψ i) * φ (a, i, w)‖ ^ 2 := by
  have hn : ∑ i, ‖ψ i‖ ^ 2 = 1 := by
    have := EuclideanSpace.norm_sq_eq ψ
    rw [hψ] at this; simpa using this.symm
  have key : ∀ y : Fin D × W, (Hm *ᵥ (ctrlQuery (refl ψ) *ᵥ (Hm *ᵥ (Kr a *ᵥ φ)))) (1, y) =
      ψ y.1 * ∑ j, star (ψ j) * φ (a, j, y.2) := by
    intro y
    rw [tail_vec]
    simp only [refl, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, sub_mul,
      Finset.sum_sub_distrib, Matrix.one_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, smul_eq_mul]
    rw [show φ (a, y) = φ (a, y.1, y.2) from rfl, sub_sub_cancel, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    simp only [Pi.star_apply]; ring
  simp_rw [key, norm_mul, mul_pow]
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul, hn, one_mul]

theorem refl_test (ψ : EuclideanSpace ℂ (Fin D)) (hψ : ‖ψ‖ = 1) (φ : Reg D W → ℂ) :
    ∑ a : Fin 2, ∑ y : Fin D × W, ‖(Hm *ᵥ (ctrlQuery (refl ψ) *ᵥ (Hm *ᵥ (Kr a *ᵥ φ)))) (1, y)‖ ^ 2
      = overlap ψ φ := by
  unfold overlap
  apply Finset.sum_congr rfl; intro a _
  exact refl_test_a ψ hψ φ a

theorem one_test_a (φ : Reg D W → ℂ) (a : Fin 2) :
    ∑ y : Fin D × W, ‖(Hm *ᵥ (ctrlQuery (1 : Matrix (Fin D) (Fin D) ℂ) *ᵥ
      (Hm *ᵥ (Kr a *ᵥ φ)))) (1, y)‖ ^ 2 = 0 := by
  apply Finset.sum_eq_zero; intro y _
  rw [tail_vec]
  simp [Matrix.one_apply]

theorem one_test (φ : Reg D W → ℂ) :
    ∑ a : Fin 2, ∑ y : Fin D × W, ‖(Hm *ᵥ (ctrlQuery (1 : Matrix (Fin D) (Fin D) ℂ) *ᵥ
      (Hm *ᵥ (Kr a *ᵥ φ)))) (1, y)‖ ^ 2 = 0 := by
  apply Finset.sum_eq_zero; intro a _
  exact one_test_a φ a

theorem fid_test_proof (V : Verifier D W) :
    ∃ V' : Verifier D W, numQueries V' = numQueries V + 1 ∧ proverBits V' = proverBits V ∧
      ∀ (P : Prover) (ψ : EuclideanSpace ℂ (Fin D)), ‖ψ‖ = 1 →
        AccW V' (refl ψ) P = fid V P ψ ∧ AccW V' 1 P = 0 := by
  classical
  let V' : Verifier D W :=
    { steps := V.steps ++ tail
      init := V.init
      accept := Acc1
      init_norm := V.init_norm
      kraus_complete := by
        intro m K hm
        rcases List.mem_append.1 hm with h | h
        · exact V.kraus_complete m K h
        · simp only [tail, List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with h | h | h | h
          · cases h; exact Kr_complete
          · cases h
          · cases h
          · cases h
      accept_psd := by
        apply Matrix.PosSemidef.diagonal
        intro x; simp only [Pi.zero_apply]; split_ifs <;> simp
      accept_le_one := by
        have : (1 : Matrix (Reg D W) (Reg D W) ℂ) - Acc1 =
            Matrix.diagonal fun x => if x.1 = 1 then 0 else 1 := by
          ext x y
          simp only [Acc1, Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply]
          split_ifs <;> simp_all
        rw [this]
        apply Matrix.PosSemidef.diagonal
        intro x; simp only [Pi.zero_apply]; split_ifs <;> simp }
  refine ⟨V', ?_, ?_, ?_⟩
  · show nq (V.steps ++ tail) = nq V.steps + 1
    simp [nq, List.countP_append, tail]
  · show (List.map _ (V.steps ++ tail)).sum = (List.map _ V.steps).sum
    simp [tail]
  · intro P ψ hψ
    have hF : (star (0 : Reg D W → ℂ) ⬝ᵥ (Acc1 *ᵥ (0 : Reg D W → ℂ))).re = 0 := by simp
    have hacc : ∀ O : Matrix (Fin D) (Fin D) ℂ, AccW V' O P =
        ∑ g ∈ transcripts V.steps [], ∑ a : Fin 2, ∑ y : Fin D × W,
          ‖(Hm *ᵥ (ctrlQuery O *ᵥ (Hm *ᵥ (Kr a *ᵥ
            branch (fun _ => O) P V.steps V.init [] 0 g)))) (1, y)‖ ^ 2 := by
      intro O
      unfold AccW acc
      show ∑ h ∈ transcripts (V.steps ++ tail) [],
          (star (branch (fun _ => O) P (V.steps ++ tail) V.init [] 0 h) ⬝ᵥ
            (Acc1 *ᵥ branch (fun _ => O) P (V.steps ++ tail) V.init [] 0 h)).re = _
      rw [sum_branch_append (fun _ => O) P (fun v => (star v ⬝ᵥ (Acc1 *ᵥ v)).re) hF tail V.steps]
      apply Finset.sum_congr rfl; intro g _
      exact tail_sum O P _ g _
    refine ⟨?_, ?_⟩
    · rw [hacc]; unfold fid
      apply Finset.sum_congr rfl; intro g _
      exact refl_test ψ hψ _
    · rw [hacc]
      apply Finset.sum_eq_zero; intro g _
      exact one_test _

theorem hadamard_test_proof (φ : Fin D × W → ℂ) :
    let H : Matrix (Reg D W) (Reg D W) ℂ :=
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • !![(1 : ℂ), 1; 1, -1]) ⊗ₖ
        (1 : Matrix (Fin D × W) (Fin D × W) ℂ)
    let v₀ : Reg D W → ℂ := fun x => if x.1 = 0 then φ x.2 else 0
    let accProb : Matrix (Fin D) (Fin D) ℂ → ℝ := fun O =>
      ∑ y : Fin D × W, ‖(H *ᵥ (ctrlQuery O *ᵥ (H *ᵥ v₀))) (1, y)‖ ^ 2
    (∀ ψ : EuclideanSpace ℂ (Fin D), ‖ψ‖ = 1 →
      accProb (refl ψ) = ∑ w, ‖∑ i, star (ψ i) * φ (i, w)‖ ^ 2) ∧
    accProb 1 = 0 := by
  intro H v₀ accProb
  have hH : H = Hm := rfl
  have hv : v₀ = Kr 0 *ᵥ (fun x : Reg D W => φ x.2) := by
    funext x; rw [Kr_mulVec]
  refine ⟨fun ψ hψ => ?_, ?_⟩
  · show ∑ y : Fin D × W, ‖(H *ᵥ (ctrlQuery (refl ψ) *ᵥ (H *ᵥ v₀))) (1, y)‖ ^ 2 = _
    rw [hH, hv, refl_test_a ψ hψ]
  · show ∑ y : Fin D × W, ‖(H *ᵥ (ctrlQuery 1 *ᵥ (H *ᵥ v₀))) (1, y)‖ ^ 2 = 0
    rw [hH, hv, one_test_a]

end QStateSearch.QS4

-- ===== from Solutions/QS4_Had_wrap.lean =====
open Matrix QStateSearch QStateSearch.QS4
open scoped Kronecker

theorem solution {D : ℕ} {W : Type} [Fintype W] [DecidableEq W] (φ : Fin D × W → ℂ) :
    let H : Matrix (Reg D W) (Reg D W) ℂ :=
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • !![(1 : ℂ), 1; 1, -1]) ⊗ₖ
        (1 : Matrix (Fin D × W) (Fin D × W) ℂ)
    let v₀ : Reg D W → ℂ := fun x => if x.1 = 0 then φ x.2 else 0
    let accProb : Matrix (Fin D) (Fin D) ℂ → ℝ := fun O =>
      ∑ y : Fin D × W, ‖(H *ᵥ (ctrlQuery O *ᵥ (H *ᵥ v₀))) (1, y)‖ ^ 2
    (∀ ψ : EuclideanSpace ℂ (Fin D), ‖ψ‖ = 1 →
      accProb (refl ψ) = ∑ w, ‖∑ i, star (ψ i) * φ (i, w)‖ ^ 2) ∧
    accProb 1 = 0 :=
  hadamard_test_proof φ
