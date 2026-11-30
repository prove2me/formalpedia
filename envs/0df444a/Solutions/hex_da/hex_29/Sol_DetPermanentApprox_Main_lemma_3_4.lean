-- Prove2me | solution 1 for DetPermanentApprox.Main.lemma_3_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T17:57:47.668364+00:00
-- url     : https://prove2.me/submissions/02186457-2214-430f-b018-186684380eae

import Mathlib
import Definitions.hex_97.hex_e7.Def_DetPermanentApprox_Main_Analysis

open scoped BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace PATHW

open DetPermanentApprox.Main

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {G : DetPermanentApprox.Main.Graph V E} {S : Finset V} {v : V}

abbrev len (p : Path G S v) : ℕ := p.val.1.val


lemma len_pos (p : Path G S v) : 0 < len p := p.2.1.1

lemma path_ext {p q : Path G S v} (h1 : len p = len q)
    (h2 : ∀ (i : Fin p.val.1.val) (j : Fin q.val.1.val), (i : ℕ) = j → p.val.2 i = q.val.2 j) :
    p = q := by
  obtain ⟨⟨⟨l, hl⟩, f⟩, hp⟩ := p
  obtain ⟨⟨⟨l', hl'⟩, g⟩, hq⟩ := q
  simp only [len] at h1
  subst h1
  have : f = g := funext fun i => h2 i i rfl
  subst this
  rfl

def last (p : Path G S v) : V := p.val.2 ⟨len p - 1, by have := len_pos p; unfold len at *; omega⟩

def verts (p : Path G S v) : Finset V := Finset.univ.image p.val.2

lemma card_verts (p : Path G S v) : (verts p).card = len p := by
  unfold verts len
  rw [Finset.card_image_of_injective _ p.2.2.1]
  simp

lemma mem_verts {p : Path G S v} {x : V} : x ∈ verts p ↔ ∃ i, p.val.2 i = x := by
  simp [verts]

lemma verts_subset (p : Path G S v) : verts p ⊆ S := by
  intro x hx
  obtain ⟨i, rfl⟩ := mem_verts.1 hx
  exact p.2.2.2.1 i

lemma len_lt_of_not_mem {p : Path G S v} {x : V} (hx : x ∉ verts p) :
    len p < Fintype.card V := by
  rw [← card_verts]
  apply Finset.card_lt_card
  refine ⟨Finset.subset_univ _, fun h => hx (h (Finset.mem_univ x))⟩

lemma snoc_lt {l : ℕ} (f : Fin l → V) (x : V) (i : Fin (l + 1)) (h : (i : ℕ) < l) :
    (Fin.snoc (α := fun _ => V) f x i) = f ⟨i, h⟩ := by
  simp [Fin.snoc, h, Fin.castLT]

lemma snoc_eq {l : ℕ} (f : Fin l → V) (x : V) (i : Fin (l + 1)) (h : (i : ℕ) = l) :
    (Fin.snoc (α := fun _ => V) f x i) = x := by
  simp [Fin.snoc, h]

/-- Extension of a path by a new vertex `x`. -/
def extend (p : Path G S v) (x : V) (hxS : x ∈ S) (hx : x ∉ verts p)
    (hadj : ∃ e, G.ends e = s(last p, x)) : Path G S v :=
  ⟨⟨⟨len p + 1, by have := len_lt_of_not_mem hx; omega⟩,
    Fin.snoc (α := fun _ => V) p.val.2 x⟩, by
    refine ⟨⟨by simp, ?_⟩, ?_, ?_, ?_⟩ <;> dsimp only
    · obtain ⟨h0, hv0⟩ := p.2.1
      rw [snoc_lt _ _ _ h0]; exact hv0
    · apply Fin.snoc_injective_of_injective p.2.2.1
      rintro ⟨i, hi⟩
      exact hx (mem_verts.2 ⟨i, hi⟩)
    · intro i
      by_cases h : (i : ℕ) < len p
      · rw [snoc_lt _ _ _ h]; exact p.2.2.2.1 _
      · have h2 : (i : ℕ) < len p + 1 := i.2
        have : (i : ℕ) = len p := by omega
        rw [snoc_eq _ _ _ this]; exact hxS
    · intro i j hij
      have hj : (j : ℕ) < len p + 1 := j.2
      by_cases h : (j : ℕ) < len p
      · have hi : (i : ℕ) < len p := by omega
        rw [snoc_lt _ _ _ h, snoc_lt _ _ _ hi]
        exact p.2.2.2.2 _ _ (by simpa using hij)
      · have hj' : (j : ℕ) = len p := by omega
        have hi : (i : ℕ) < len p := by omega
        rw [snoc_lt _ _ _ hi, snoc_eq _ _ _ hj']
        obtain ⟨e, he⟩ := hadj
        refine ⟨e, ?_⟩
        have hl : last p = p.val.2 ⟨i, hi⟩ := by
          unfold last; exact congrArg p.val.2 (Fin.ext (by show len p - 1 = (i : ℕ); omega))
        rw [he, hl]⟩

lemma len_extend (p : Path G S v) (x : V) hxS hx hadj :
    len (extend (G := G) p x hxS hx hadj) = len p + 1 := rfl

lemma last_extend (p : Path G S v) (x : V) hxS hx hadj :
    last (extend (G := G) p x hxS hx hadj) = x := by
  unfold last extend; simp only
  apply snoc_eq; simp [len]

lemma verts_extend (p : Path G S v) (x : V) hxS hx hadj :
    verts (extend (G := G) p x hxS hx hadj) = insert x (verts p) := by
  ext y
  simp only [Finset.mem_insert, mem_verts]
  constructor
  · rintro ⟨i, rfl⟩
    by_cases h : (i : ℕ) < len p
    · right; exact ⟨⟨i, h⟩, (snoc_lt _ _ _ h).symm⟩
    · left
      have h2 : (i : ℕ) < len p + 1 := i.2
      have : (i : ℕ) = len p := by omega
      exact snoc_eq _ _ _ this
  · rintro (rfl | ⟨i, rfl⟩)
    · exact ⟨⟨len p, by show len p < len p + 1; omega⟩, snoc_eq _ _ _ rfl⟩
    · exact ⟨⟨i, by have : (i:ℕ) < len p := i.2; show (i:ℕ) < len p + 1; omega⟩, snoc_lt _ _ _ i.2⟩

lemma last_eq {p : Path G S v} (i : Fin p.val.1.val) (hi : (i : ℕ) + 1 = len p) :
    p.val.2 i = last p := by
  unfold last; exact congrArg p.val.2 (Fin.ext (by show (i : ℕ) = len p - 1; ((try unfold PATHW.len at *) <;> omega)))

lemma ext_ends {p q : Path G S v} {e : E} (h : ExtendsBy G p q e) :
    G.ends e = s(last p, last q) := by
  obtain ⟨-, -, i, j, hi, hj, he⟩ := h
  rw [he, last_eq i hi, last_eq j hj]

lemma ext_len {p q : Path G S v} {e : E} (h : ExtendsBy G p q e) : len q = len p + 1 := h.1

lemma ext_parent_unique {p p' q : Path G S v} {e e' : E} (h : ExtendsBy G p q e)
    (h' : ExtendsBy G p' q e') : p = p' := by
  have hl : len p = len p' := by have := h.1; have := h'.1; ((try unfold PATHW.len at *) <;> omega)
  apply path_ext hl
  intro i j hij
  have hj : (j : ℕ) < len q := by have := j.2; have := h'.1; ((try unfold PATHW.len at *) <;> omega)
  rw [h.2.1 i ⟨j, hj⟩ hij, h'.2.1 j ⟨j, hj⟩ rfl]

lemma ext_child_unique {p q q' : Path G S v} {e : E} (h : ExtendsBy G p q e)
    (h' : ExtendsBy G p q' e) : q = q' := by
  have hl : len q = len q' := by have := h.1; have := h'.1; ((try unfold PATHW.len at *) <;> omega)
  apply path_ext hl
  intro i j hij
  by_cases hi : (i : ℕ) < len p
  · rw [← h.2.1 ⟨i, hi⟩ i rfl, h'.2.1 ⟨i, hi⟩ j hij]
  · have h1 : (i : ℕ) + 1 = len q := by have := i.2; have := h.1; ((try unfold PATHW.len at *) <;> omega)
    have h2 : (j : ℕ) + 1 = len q' := by have := h.1; have := h'.1; ((try unfold PATHW.len at *) <;> omega)
    rw [last_eq i h1, last_eq j h2]
    have := (ext_ends h).symm.trans (ext_ends h')
    exact Sym2.congr_right.1 this

lemma ext_edge_unique (hG : IsSimple G) {p q : Path G S v} {e e' : E} (h : ExtendsBy G p q e)
    (h' : ExtendsBy G p q e') : e = e' :=
  hG ((ext_ends h).trans (ext_ends h').symm)

lemma ext_not_both {p q : Path G S v} {e e' : E} (h : ExtendsBy G p q e) :
    ¬ ExtendsBy G q p e' := by
  intro h'; have := h.1; have := h'.1; ((try unfold PATHW.len at *) <;> omega)

lemma last_mem_verts (p : Path G S v) : last p ∈ verts p := mem_verts.2 ⟨_, rfl⟩

lemma last_mem (p : Path G S v) : last p ∈ S := verts_subset p (last_mem_verts p)

lemma ext_last_not_mem {p q : Path G S v} {e : E} (h : ExtendsBy G p q e) :
    last q ∉ verts p := by
  intro hm
  obtain ⟨i, hi⟩ := mem_verts.1 hm
  have hiq : (i : ℕ) < len q := by have := i.2; have := h.1; ((try unfold PATHW.len at *) <;> omega)
  rw [h.2.1 i ⟨i, hiq⟩ rfl] at hi
  unfold last at hi
  have := q.2.2.1 hi
  have := congrArg Fin.val this
  simp at this
  have := i.2; have := h.1; ((try unfold PATHW.len at *) <;> omega)

lemma extend_ext (p : Path G S v) (x : V) hxS hx hadj (e : E) (he : G.ends e = s(last p, x)) :
    ExtendsBy G p (extend (G := G) p x hxS hx hadj) e := by
  refine ⟨rfl, ?_, ?_⟩
  · intro i j hij
    have hj : (j:ℕ) < len p := by rw [← hij]; exact i.2
    exact (congrArg p.val.2 (Fin.ext hij)).trans
      (snoc_lt (l := len p) p.val.2 x ⟨j, by ((try unfold PATHW.len at *) <;> omega)⟩ hj).symm
  · refine ⟨⟨len p - 1, by have := len_pos p; ((try unfold PATHW.len at *) <;> omega)⟩, ⟨len p, by show len p < len p + 1; ((try unfold PATHW.len at *) <;> omega)⟩,
      by have := len_pos p; show len p - 1 + 1 = len p; ((try unfold PATHW.len at *) <;> omega), rfl, ?_⟩
    rw [he]
    have h2 := snoc_eq (l := len p) p.val.2 x ⟨len p, by ((try unfold PATHW.len at *) <;> omega)⟩ rfl
    exact congrArg₂ (fun a b => s(a, b)) rfl h2.symm

lemma ext_eq_extend {p q : Path G S v} {e : E} (h : ExtendsBy G p q e) :
    ∃ hxS hx hadj, q = extend (G := G) p (last q) hxS hx hadj :=
  ⟨last_mem q, ext_last_not_mem h, ⟨e, ext_ends h⟩,
    ext_child_unique h (extend_ext p _ _ _ _ e (ext_ends h))⟩

/-- truncation of a path with at least two vertices. -/
def trunc (q : Path G S v) (hq : 2 ≤ len q) : Path G S v :=
  ⟨⟨⟨len q - 1, by have := q.val.1.2; ((try unfold PATHW.len at *) <;> omega)⟩, fun i => q.val.2 ⟨i, by have : (i : ℕ) < len q - 1 := i.2; ((try unfold PATHW.len at *) <;> omega)⟩⟩, by
    refine ⟨⟨by show 0 < len q - 1; ((try unfold PATHW.len at *) <;> omega), ?_⟩, ?_, ?_, ?_⟩
    · exact q.2.1.2
    · intro i j hij
      have := q.2.2.1 hij
      exact Fin.ext (by simpa using congrArg Fin.val this)
    · intro i; exact q.2.2.2.1 _
    · intro i j hij; exact q.2.2.2.2 _ _ hij⟩

lemma trunc_ext (q : Path G S v) (hq : 2 ≤ len q) : ∃ e, ExtendsBy G (trunc q hq) q e := by
  obtain ⟨e, he⟩ := q.2.2.2.2 ⟨len q - 2, by ((try unfold PATHW.len at *) <;> omega)⟩ ⟨len q - 1, by ((try unfold PATHW.len at *) <;> omega)⟩ (by simp; ((try unfold PATHW.len at *) <;> omega))
  refine ⟨e, ?_, ?_, ?_⟩
  · show len q = len q - 1 + 1; ((try unfold PATHW.len at *) <;> omega)
  · intro i j hij; exact congrArg q.val.2 (Fin.ext hij)
  · refine ⟨⟨len q - 2, by show len q - 2 < len q - 1; ((try unfold PATHW.len at *) <;> omega)⟩, ⟨len q - 1, by ((try unfold PATHW.len at *) <;> omega)⟩,
      by show len q - 2 + 1 = len q - 1; ((try unfold PATHW.len at *) <;> omega), by show len q - 1 + 1 = len q; ((try unfold PATHW.len at *) <;> omega), he⟩

lemma len_eq_one {p : Path G S v} (h : len p = 1) (hv : v ∈ S) : p = rootPath G S v hv := by
  apply path_ext (by simp [rootPath, h])
  intro i j _
  have hi : (i : ℕ) = 0 := by have := i.2; simp [h] at this; ((try unfold PATHW.len at *) <;> omega)
  obtain ⟨h0, hv0⟩ := p.2.1
  show p.val.2 i = v
  exact (congrArg p.val.2 (Fin.ext hi)).trans hv0

lemma len_root (hv : v ∈ S) : len (rootPath G S v hv) = 1 := rfl

lemma not_ext_root (hv : v ∈ S) (q : Path G S v) (e : E) :
    ¬ ExtendsBy G q (rootPath G S v hv) e := by
  intro h; have := h.1; have := len_pos q; simp [rootPath] at *; ((try unfold PATHW.len at *) <;> omega)

/-! ## Partition function recurrence -/

open EdmondsMatching65.Polyhedron in
def Within (G : DetPermanentApprox.Main.Graph V E) (M : Finset E) (T : Finset V) : Prop :=
  ∀ e ∈ M, ∀ y ∈ G.ends e, y ∈ T

def PM (G : DetPermanentApprox.Main.Graph V E) (T : Finset V) (M : Finset E) : Prop :=
  EdmondsMatching65.Polyhedron.IsMatching G M ∧ Within G M T

def Cov (G : DetPermanentApprox.Main.Graph V E) (u : V) (M : Finset E) : Prop := ∃ e ∈ M, u ∈ G.ends e

open Classical in
noncomputable def Zf (G : DetPermanentApprox.Main.Graph V E) (T : Finset V) (w : E → ℂ) : ℂ :=
  ∑ M ∈ Finset.univ.filter (PM G T), ∏ e ∈ M, w e

lemma complexZ_eq_Zf (T : Finset V) (w : E → ℂ) : complexZ G T w = Zf G T w := by
  classical
  have h := Finset.sum_subtype (s := Finset.univ.filter (EdmondsMatching65.Polyhedron.IsMatching G))
    (p := EdmondsMatching65.Polyhedron.IsMatching G) (F := DetPermanentApprox.Main.matchingFinite G) (by simp)
    (fun M => if Within G M T then ∏ e ∈ M, w e else 0)
  unfold complexZ Zf
  refine (Eq.trans ?_ h.symm).trans ?_
  · apply Finset.sum_congr rfl; intro M _; unfold Within; congr 1
  · rw [Finset.sum_filter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro M _
    by_cases h1 : EdmondsMatching65.Polyhedron.IsMatching G M <;> by_cases h2 : Within G M T <;>
      simp [h1, h2, PM]

lemma other_ne (e : E) {u : V} (h : u ∈ G.ends e) : Sym2.Mem.other h ≠ u := by
  intro hc
  apply G.loopless e
  rw [← Sym2.other_spec h, hc, Sym2.mk_isDiag_iff]

lemma Zf_insert (u : V) (T : Finset V) (hu : u ∉ T) (w : E → ℂ) :
    Zf G (insert u T) w = Zf G T w +
      ∑ e, ∑ x ∈ T, (if G.ends e = s(u, x) then w e * Zf G (T.erase x) w else 0) := by
  classical
  have hZ : ∀ S, Zf G S w = ∑ M ∈ Finset.univ.filter (PM G S), ∏ e ∈ M, w e := fun S => by
    unfold Zf; rfl
  rw [hZ, hZ, ← Finset.sum_filter_add_sum_filter_not _ (Cov G u), add_comm]
  congr 1
  · -- uncovered part
    apply Finset.sum_congr _ (fun _ _ => rfl)
    rw [Finset.filter_filter]
    apply Finset.filter_congr
    intro M _
    simp only [PM, Cov, Within]
    constructor
    · rintro ⟨⟨hM, hW⟩, hc⟩
      refine ⟨hM, fun e he y hy => ?_⟩
      have := hW e he y hy
      rcases Finset.mem_insert.1 this with h | h
      · subst h; exact absurd ⟨e, he, hy⟩ hc
      · exact h
    · rintro ⟨hM, hW⟩
      refine ⟨⟨hM, fun e he y hy => Finset.mem_insert_of_mem (hW e he y hy)⟩, ?_⟩
      rintro ⟨e, he, hue⟩
      exact hu (hW e he u hue)
  · -- covered part
    have h1 : ∀ M ∈ (Finset.univ.filter (PM G (insert u T))).filter (Cov G u),
        ∏ e ∈ M, w e = ∑ e, if e ∈ M ∧ u ∈ G.ends e then ∏ f ∈ M, w f else 0 := by
      intro M hM
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, PM, Cov] at hM
      obtain ⟨⟨hMm, -⟩, e0, he0, hu0⟩ := hM
      rw [Finset.sum_eq_single e0]
      · simp [he0, hu0]
      · intro e _ hne
        rw [if_neg]
        rintro ⟨he, hue⟩
        exact hMm e he e0 he0 hne u hue hu0
      · simp
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    by_cases hx : ∃ x ∈ T, G.ends e = s(u, x)
    · obtain ⟨x, hxT, hex⟩ := hx
      rw [Finset.sum_eq_single x]
      · rw [if_pos hex, ← Finset.sum_filter, hZ, Finset.mul_sum]
        apply Finset.sum_nbij' (fun M => M.erase e) (fun M => insert e M)
        · intro M hM
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, PM, Cov, Within] at hM ⊢
          obtain ⟨⟨⟨hMm, hW⟩, -⟩, heM, -⟩ := hM
          refine ⟨fun a ha b hb hab y hya hyb => hMm a (Finset.mem_of_mem_erase ha) b
            (Finset.mem_of_mem_erase hb) hab y hya hyb, fun f hf y hy => ?_⟩
          have hfe := Finset.ne_of_mem_erase hf
          have hf' := Finset.mem_of_mem_erase hf
          have hyiu := hW f hf' y hy
          have hyu : y ≠ u := fun h => hMm f hf' e heM hfe y hy (by rw [hex, h]; exact Sym2.mem_mk_left _ _)
          have hyx : y ≠ x := fun h => hMm f hf' e heM hfe y hy (by rw [hex, h]; exact Sym2.mem_mk_right _ _)
          rcases Finset.mem_insert.1 hyiu with h | h
          · exact absurd h hyu
          · exact Finset.mem_erase.2 ⟨hyx, h⟩
        · intro M hM
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, PM, Cov, Within] at hM ⊢
          obtain ⟨hMm, hW⟩ := hM
          have heM : e ∉ M := by
            intro he
            have := hW e he u (by rw [hex]; exact Sym2.mem_mk_left _ _)
            exact hu (Finset.mem_of_mem_erase this)
          have hWi : ∀ f ∈ insert e M, ∀ y ∈ G.ends f, y ∈ insert u T := by
            intro f hf y hy
            rcases Finset.mem_insert.1 hf with rfl | hf
            · rw [hex, Sym2.mem_iff] at hy
              rcases hy with rfl | rfl
              · exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem hxT
            · exact Finset.mem_insert_of_mem (Finset.mem_of_mem_erase (hW f hf y hy))
          refine ⟨⟨⟨?_, hWi⟩, e, Finset.mem_insert_self _ _, by rw [hex]; exact Sym2.mem_mk_left _ _⟩,
            Finset.mem_insert_self _ _, by rw [hex]; exact Sym2.mem_mk_left _ _⟩
          have key : ∀ b ∈ M, ∀ y, y ∈ G.ends e → y ∉ G.ends b := by
            intro b hb y hye hyb
            have := hW b hb y hyb
            rw [hex, Sym2.mem_iff] at hye
            rcases hye with rfl | rfl
            · exact hu (Finset.mem_of_mem_erase this)
            · exact (Finset.ne_of_mem_erase this) rfl
          intro a ha b hb hab y hya hyb
          rcases Finset.mem_insert.1 ha with hae | ha <;> rcases Finset.mem_insert.1 hb with hbe | hb
          · exact hab (hae.trans hbe.symm)
          · rw [hae] at hya; exact key b hb y hya hyb
          · rw [hbe] at hyb; exact key a ha y hyb hya
          · exact hMm a ha b hb hab y hya hyb
        · intro M hM
          simp only [Finset.mem_filter] at hM
          exact Finset.insert_erase hM.2.1
        · intro M hM
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, PM, Within] at hM
          apply Finset.erase_insert
          intro he
          have := hM.2 e he u (by rw [hex]; exact Sym2.mem_mk_left _ _)
          exact hu (Finset.mem_of_mem_erase this)
        · intro M hM
          simp only [Finset.mem_filter] at hM
          rw [Finset.mul_prod_erase _ _ hM.2.1]
      · intro x' _ hne
        rw [if_neg]
        intro h'
        exact hne (Sym2.congr_right.1 (h'.symm.trans hex))
      · intro h; exact absurd hxT h
    · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
      · intro x hxT; rw [if_neg]; exact fun h => hx ⟨x, hxT, h⟩
      · intro M hM
        rw [if_neg]
        rintro ⟨heM, hue⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, PM, Within] at hM
        have hy := hM.1.2 e heM (Sym2.Mem.other hue) (Sym2.other_mem hue)
        rcases Finset.mem_insert.1 hy with h | h
        · exact other_ne e hue h
        · exact hx ⟨_, h, (Sym2.other_spec hue).symm⟩

/-! ## Path weights -/

open Classical in
noncomputable def pathEdges (p : Path G S v) : Finset E :=
  Finset.univ.filter (fun e => ∃ i j : Fin (len p), (j : ℕ) = i + 1 ∧ G.ends e = s(p.val.2 i, p.val.2 j))

noncomputable def cw (w : E → ℝ) (p : Path G S v) : ℝ := ∏ e ∈ pathEdges p, Real.sqrt (w e)

lemma pathEdges_extend (hG : IsSimple G) (p : Path G S v) (x : V) hxS hx hadj (e : E)
    (he : G.ends e = s(last p, x)) :
    pathEdges (extend (G := G) p x hxS hx hadj) = insert e (pathEdges p) ∧ e ∉ pathEdges p := by
  classical
  constructor
  · ext f
    simp only [pathEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨i, j, hij, hf⟩
      have hj : (j : ℕ) < len p + 1 := j.2
      have hi : (i : ℕ) < len p := by ((try unfold PATHW.len at *) <;> omega)
      by_cases hjl : (j : ℕ) < len p
      · right
        refine ⟨⟨i, hi⟩, ⟨j, hjl⟩, hij, ?_⟩
        rw [hf]
        exact congrArg₂ (fun a b => s(a, b)) (snoc_lt (l := len p) p.val.2 x i hi)
          (snoc_lt (l := len p) p.val.2 x j hjl)
      · left
        apply hG
        rw [hf, he]
        have h1 := snoc_lt (l := len p) p.val.2 x i hi
        have h2 := snoc_eq (l := len p) p.val.2 x j (by ((try unfold PATHW.len at *) <;> omega))
        have h3 : p.val.2 ⟨i, hi⟩ = last p := last_eq _ (by show (i:ℕ) + 1 = len p; ((try unfold PATHW.len at *) <;> omega))
        exact congrArg₂ (fun a b => s(a, b)) (h1.trans h3) h2
    · rintro (rfl | ⟨i, j, hij, hf⟩)
      · refine ⟨⟨len p - 1, by have := len_pos p; show len p - 1 < len p + 1; ((try unfold PATHW.len at *) <;> omega)⟩,
          ⟨len p, by show len p < len p + 1; ((try unfold PATHW.len at *) <;> omega)⟩, by have := len_pos p; show len p = len p - 1 + 1; ((try unfold PATHW.len at *) <;> omega), ?_⟩
        rw [he]
        have hl := len_pos p
        have h1 := snoc_lt (l := len p) p.val.2 x ⟨len p - 1, by ((try unfold PATHW.len at *) <;> omega)⟩ (by show len p - 1 < len p; ((try unfold PATHW.len at *) <;> omega))
        have h2 := snoc_eq (l := len p) p.val.2 x ⟨len p, by ((try unfold PATHW.len at *) <;> omega)⟩ rfl
        exact congrArg₂ (fun a b => s(a, b)) h1.symm h2.symm
      · refine ⟨⟨i, by have := i.2; show (i:ℕ) < len p + 1; ((try unfold PATHW.len at *) <;> omega)⟩, ⟨j, by have := j.2; show (j:ℕ) < len p + 1; ((try unfold PATHW.len at *) <;> omega)⟩, hij, ?_⟩
        rw [hf]
        exact congrArg₂ (fun a b => s(a, b))
          (snoc_lt (l := len p) p.val.2 x ⟨i, by have := i.2; ((try unfold PATHW.len at *) <;> omega)⟩ i.2).symm
          (snoc_lt (l := len p) p.val.2 x ⟨j, by have := j.2; ((try unfold PATHW.len at *) <;> omega)⟩ j.2).symm
  · intro hm
    simp only [pathEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    obtain ⟨i, j, -, hf⟩ := hm
    have : x ∈ G.ends e := by rw [he]; exact Sym2.mem_mk_right _ _
    rw [hf, Sym2.mem_iff] at this
    rcases this with h | h
    · exact hx (mem_verts.2 ⟨i, h.symm⟩)
    · exact hx (mem_verts.2 ⟨j, h.symm⟩)

lemma cw_extend (hG : IsSimple G) (w : E → ℝ) (p : Path G S v) (x : V) hxS hx hadj (e : E)
    (he : G.ends e = s(last p, x)) :
    cw w (extend (G := G) p x hxS hx hadj) = cw w p * Real.sqrt (w e) := by
  obtain ⟨h1, h2⟩ := pathEdges_extend hG p x hxS hx hadj e he
  unfold cw; rw [h1, Finset.prod_insert h2, mul_comm]

lemma pathEdges_root (hv : v ∈ S) : pathEdges (rootPath G S v hv) = ∅ := by
  classical
  ext f
  simp only [pathEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  rintro ⟨i, j, hij, -⟩
  have := j.2
  have : (j:ℕ) < 1 := j.2
  omega

lemma cw_root (w : E → ℝ) (hv : v ∈ S) : cw w (rootPath G S v hv) = 1 := by
  unfold cw; rw [pathEdges_root]; simp

lemma verts_root (hv : v ∈ S) : verts (rootPath G S v hv) = {v} := by
  ext y
  simp only [verts, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨_, rfl⟩; rfl
  · rintro rfl; exact ⟨⟨0, by show 0 < 1; omega⟩, rfl⟩

/-! ## The solution vector -/

noncomputable def ws (w : E → ℝ) (s : ℂ) : E → ℂ := fun e => s * (w e : ℂ)

noncomputable def Yv (w : E → ℝ) (s ζ : ℂ) (p : Path G S v) : ℂ :=
  ζ ^ (len p - 1) * (cw w p : ℂ) * Zf G (S \ verts p) (ws w s)

lemma sqrt_mul_sqrt_c (w : E → ℝ) (hw : ∀ e, 0 < w e) (e : E) :
    (Real.sqrt (w e) : ℂ) * (Real.sqrt (w e) : ℂ) = (w e : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hw e).le]

lemma sdiff_insert_erase (T U : Finset V) (x : V) : T \ insert x U = (T \ U).erase x := by
  ext y; simp [Finset.mem_sdiff, Finset.mem_erase]; tauto

open Classical in
lemma child_sum (hG : IsSimple G) (w : E → ℝ) (hw : ∀ e, 0 < w e) (s ζ : ℂ) (p : Path G S v) (e : E) :
    (∑ q, if ExtendsBy G p q e then (Real.sqrt (w e) : ℂ) * Yv w s ζ q else 0) =
    ∑ x ∈ S \ verts p, if G.ends e = s(last p, x) then
      ζ ^ (len p) * (cw w p : ℂ) * (w e : ℂ) * Zf G ((S \ verts p).erase x) (ws w s) else 0 := by
  by_cases hx : ∃ x ∈ S \ verts p, G.ends e = s(last p, x)
  · obtain ⟨x, hxT, hex⟩ := hx
    have hxS : x ∈ S := (Finset.mem_sdiff.1 hxT).1
    have hxv : x ∉ verts p := (Finset.mem_sdiff.1 hxT).2
    set q0 := extend (G := G) p x hxS hxv ⟨e, hex⟩ with hq0
    have hext : ExtendsBy G p q0 e := extend_ext p x hxS hxv _ e hex
    rw [Finset.sum_eq_single q0, Finset.sum_eq_single x, if_pos hext, if_pos hex]
    · unfold Yv
      rw [cw_extend hG w p x hxS hxv _ e hex, verts_extend, sdiff_insert_erase, len_extend]
      push_cast
      have := sqrt_mul_sqrt_c w hw e
      linear_combination (ζ ^ len p * ↑(cw w p) * Zf G ((S \ verts p).erase x) (ws w s)) * this
    · intro x' _ hne
      rw [if_neg]
      intro h'
      exact hne (Sym2.congr_right.1 (h'.symm.trans hex))
    · intro h; exact absurd hxT h
    · intro q _ hne
      rw [if_neg]
      intro h
      exact hne (ext_child_unique h hext)
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
    · intro x hxT; rw [if_neg]; exact fun h => hx ⟨x, hxT, h⟩
    · intro q _
      rw [if_neg]
      intro h
      exact hx ⟨last q, Finset.mem_sdiff.2 ⟨last_mem q, ext_last_not_mem h⟩, ext_ends h⟩

open Classical in
lemma parent_sum (hG : IsSimple G) (w : E → ℝ) (s ζ : ℂ) (p : Path G S v) (hp : 2 ≤ len p) :
    (∑ q, ∑ e, if ExtendsBy G q p e then (Real.sqrt (w e) : ℂ) * Yv w s ζ q else 0) =
    ζ ^ (len p - 2) * (cw w p : ℂ) * Zf G (insert (last p) (S \ verts p)) (ws w s) := by
  set q0 := trunc p hp
  obtain ⟨e0, h0⟩ := trunc_ext p hp
  rw [Finset.sum_eq_single q0, Finset.sum_eq_single e0, if_pos h0]
  · have hcw : cw w p = cw w q0 * Real.sqrt (w e0) := by
      obtain ⟨a, b, c, hpe⟩ := ext_eq_extend h0
      have he := ext_ends h0
      rw [hpe]; exact cw_extend hG w q0 _ a b c e0 he
    have hverts : verts p = insert (last p) (verts q0) := by
      obtain ⟨a, b, c, hpe⟩ := ext_eq_extend h0
      conv_lhs => rw [hpe]
      exact verts_extend _ _ _ _ _
    have hS : S \ verts q0 = insert (last p) (S \ verts p) := by
      rw [hverts]
      ext y
      simp only [Finset.mem_sdiff, Finset.mem_insert]
      have h1 := last_mem p
      have h2 := ext_last_not_mem h0
      constructor
      · rintro ⟨hy, hyq⟩; by_cases hyl : y = last p
        · left; exact hyl
        · right; exact ⟨hy, fun h => h.elim hyl hyq⟩
      · rintro (rfl | ⟨hy, hyn⟩)
        · exact ⟨h1, h2⟩
        · exact ⟨hy, fun h => hyn (Or.inr h)⟩
    have hl : len q0 = len p - 1 := rfl
    unfold Yv
    rw [hcw, hS, hl, show len p - 1 - 1 = len p - 2 by ((try unfold PATHW.len at *) <;> omega)]
    push_cast; ring
  · intro e _ hne; rw [if_neg]; intro h; exact hne (ext_edge_unique hG h h0)
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro q _ hne
    apply Finset.sum_eq_zero
    intro e _
    rw [if_neg]; intro h; exact hne (ext_parent_unique h h0)
  · intro h; exact absurd (Finset.mem_univ _) h

open Classical in
lemma row_identity (hG : IsSimple G) (w : E → ℝ) (hw : ∀ e, 0 < w e) (s ζ : ℂ) (hζ : ζ ^ 2 = -s)
    (hv : v ∈ S) (p : Path G S v) :
    Yv w s ζ p - ζ * ∑ q, ((pathMatrix G S v w p q : ℝ) : ℂ) * Yv w s ζ q =
      if p = rootPath G S v hv then Zf G S (ws w s) else 0 := by
  have hsplit : ∀ q, ((pathMatrix G S v w p q : ℝ) : ℂ) * Yv w s ζ q =
      (∑ e, if ExtendsBy G p q e then (Real.sqrt (w e) : ℂ) * Yv w s ζ q else 0) +
      (∑ e, if ExtendsBy G q p e then (Real.sqrt (w e) : ℂ) * Yv w s ζ q else 0) := by
    intro q
    unfold pathMatrix
    push_cast
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    by_cases h1 : ExtendsBy G p q e
    · have h2 : ¬ ExtendsBy G q p e := ext_not_both h1
      simp [h1, h2]
    · by_cases h2 : ExtendsBy G q p e <;> simp [h1, h2]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_comm (f := fun q e => if ExtendsBy G p q e then _ else _)]
  simp_rw [child_sum hG w hw s ζ p]
  set T := S \ verts p with hT
  set u := last p with hu
  have huT : u ∉ T := by rw [hT]; intro h; exact (Finset.mem_sdiff.1 h).2 (last_mem_verts p)
  set A : ℂ := ∑ e, ∑ x ∈ T, if G.ends e = s(u, x) then (w e : ℂ) * Zf G (T.erase x) (ws w s) else 0
    with hA
  have hrec : Zf G (insert u T) (ws w s) = Zf G T (ws w s) + s * A := by
    rw [Zf_insert u T huT, hA, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl; intro e _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x _
    split_ifs <;> simp [ws]; ring
  have hchild : (∑ e, ∑ x ∈ T, if G.ends e = s(u, x) then
      ζ ^ (len p) * (cw w p : ℂ) * (w e : ℂ) * Zf G (T.erase x) (ws w s) else 0) =
      ζ ^ (len p) * (cw w p : ℂ) * A := by
    rw [hA, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro e _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x _
    split_ifs <;> ring
  rw [hchild]
  by_cases hpr : p = rootPath G S v hv
  · rw [if_pos hpr]
    have hpar : (∑ q, ∑ e, if ExtendsBy G q p e then (Real.sqrt (w e) : ℂ) * Yv w s ζ q else 0) = 0 := by
      apply Finset.sum_eq_zero; intro q _; apply Finset.sum_eq_zero; intro e _
      rw [if_neg]; rw [hpr]; exact not_ext_root hv q e
    rw [hpar]
    have hl : len p = 1 := by rw [hpr]; rfl
    have hcw : cw w p = 1 := by rw [hpr]; exact cw_root w hv
    have hvp : verts p = {v} := by rw [hpr]; exact verts_root hv
    have hup : u = v := by
      rw [hu]; have := last_mem_verts p; rw [hvp] at this; exact Finset.mem_singleton.1 this
    have hS : insert u T = S := by
      rw [hT, hvp, hup]; ext y; by_cases hy : y = v <;> simp [hy, hv]
    unfold Yv
    rw [← hT, hl, hcw, ← hS, hrec]
    push_cast
    linear_combination (-A) * hζ
  · rw [if_neg hpr]
    have hl2 : 2 ≤ len p := by
      by_contra hc
      have : len p = 1 := by have := len_pos p; ((try unfold PATHW.len at *) <;> omega)
      exact hpr (len_eq_one this hv)
    rw [parent_sum hG w s ζ p hl2, hrec]
    unfold Yv
    rw [← hT]
    obtain ⟨k, hk⟩ : ∃ k, len p = k + 2 := ⟨len p - 2, by ((try unfold PATHW.len at *) <;> omega)⟩
    rw [hk, show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega]
    linear_combination (-(ζ ^ k * ζ * (cw w p : ℂ) * A)) * hζ

/-! ## Matrix assembly -/
open Matrix

lemma mulVec_identity (hG : IsSimple G) (w : E → ℝ) (hw : ∀ e, 0 < w e) (s ζ : ℂ)
    (hζ : ζ ^ 2 = -s) (hv : v ∈ S) :
    ((1 : Matrix (Path G S v) (Path G S v) ℂ) - ζ • (pathMatrix G S v w).map (fun x => (x : ℂ))) *ᵥ
      Yv w s ζ = Zf G S (ws w s) • Pi.single (rootPath G S v hv) 1 := by
  classical
  funext p
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply,
    Pi.smul_apply]
  have := row_identity hG w hw s ζ hζ hv p
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, smul_eq_mul]
  rw [this]
  by_cases h : p = rootPath G S v hv
  · subst h; simp
  · simp [h]

theorem part1 (hG : IsSimple G) (w : E → ℝ) (hw : ∀ e, 0 < w e) (hv : v ∈ S) (s : ℂ)
    (hZ : complexZ G S (fun e => s * (w e : ℂ)) ≠ 0)
    (hdet : IsUnit (Matrix.det (1 + s • (((pathMatrix G S v w).map (fun x => (x : ℂ))) *
      ((pathMatrix G S v w).map (fun x => (x : ℂ))))))) :
    complexZ G (S.erase v) (fun e => s * (w e : ℂ)) / complexZ G S (fun e => s * (w e : ℂ)) =
      ((1 + s • (((pathMatrix G S v w).map (fun x => (x : ℂ))) *
        ((pathMatrix G S v w).map (fun x => (x : ℂ)))))⁻¹)
        (rootPath G S v hv) (rootPath G S v hv) := by
  classical
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_pow_nat_eq (-s) (by norm_num : 0 < 2)
  set B := (pathMatrix G S v w).map (fun x => (x : ℂ)) with hB
  set r := rootPath G S v hv
  set M := (1 : Matrix (Path G S v) (Path G S v) ℂ) + s • (B * B) with hM
  have hp := mulVec_identity hG w hw s ζ hζ hv
  have hm := mulVec_identity hG w hw s (-ζ) (by rw [neg_sq]; exact hζ) hv
  rw [← hB] at hp hm
  have hs : s = -(ζ * ζ) := by rw [← pow_two, hζ, neg_neg]
  have hM1 : M = (1 + ζ • B) * (1 - ζ • B) := by
    rw [hM, add_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, smul_mul_smul_comm, hs, neg_smul]
    abel
  have hM2 : M = (1 - ζ • B) * (1 + ζ • B) := by
    rw [hM, sub_mul, mul_add, mul_add, one_mul, one_mul, mul_one, smul_mul_smul_comm, hs, neg_smul]
    abel
  have hsum : M *ᵥ (Yv w s ζ + Yv w s (-ζ)) =
      (2 * Zf G S (ws w s)) • Pi.single r 1 := by
    rw [Matrix.mulVec_add]
    conv_lhs => arg 1; rw [hM1]
    conv_lhs => arg 2; rw [hM2]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hp]
    rw [show (1 : Matrix (Path G S v) (Path G S v) ℂ) - -ζ • B = 1 + ζ • B by rw [neg_smul, sub_neg_eq_add]] at hm
    rw [hm, Matrix.mulVec_smul, Matrix.mulVec_smul, ← smul_add, Matrix.add_mulVec, Matrix.sub_mulVec]
    rw [Matrix.one_mulVec]
    funext p
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    ring
  have hinv : Yv w s ζ + Yv w s (-ζ) = M⁻¹ *ᵥ ((2 * Zf G S (ws w s)) • Pi.single r 1) := by
    rw [← hsum, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  have hr := congrFun hinv r
  have hYr : ∀ ξ : ℂ, Yv w s ξ r = Zf G (S.erase v) (ws w s) := by
    intro ξ
    unfold Yv
    rw [verts_root hv, cw_root w hv, len_root hv, Finset.sdiff_singleton_eq_erase]
    simp
  rw [Pi.add_apply, hYr, hYr, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] at hr
  have hcol : (M⁻¹ *ᵥ Pi.single r 1) r = M⁻¹ r r := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hcol] at hr
  rw [complexZ_eq_Zf, complexZ_eq_Zf] at *
  have hZ' : Zf G S (ws w s) ≠ 0 := hZ
  change Zf G (S.erase v) (ws w s) / Zf G S (ws w s) = M⁻¹ r r
  rw [div_eq_iff hZ']
  linear_combination hr / 2


/-! ## Part 2: the norm bound -/
section Part2
open Classical

lemma sq_sum_single {ι : Type} [Fintype ι] (a : ι → ℝ)
    (h : ∀ i j, a i ≠ 0 → a j ≠ 0 → i = j) : (∑ i, a i) ^ 2 = ∑ i, a i ^ 2 := by
  by_cases hex : ∃ i, a i ≠ 0
  · obtain ⟨i, hi⟩ := hex
    rw [Finset.sum_eq_single i, Finset.sum_eq_single i]
    · intro j _ hj; by_contra hc
      exact hj (h j i (fun h0 => hc (by rw [h0]; ring)) hi)
    · simp
    · intro j _ hj; by_contra hc; exact hj (h j i hc hi)
    · simp
  · push Not at hex
    simp [hex]

/-- The "downward" half of the path-tree matrix. -/
noncomputable def Pm (w : E → ℝ) : Matrix (Path G S v) (Path G S v) ℝ :=
  fun p q => ∑ e, if ExtendsBy G p q e then Real.sqrt (w e) else 0

lemma pathMatrix_eq (w : E → ℝ) :
    pathMatrix G S v w = Pm w + (Pm w).transpose := by
  funext p q
  simp only [pathMatrix, Pm, Matrix.add_apply, Matrix.transpose_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h1 : ExtendsBy G p q e
  · have h2 : ¬ ExtendsBy G q p e := ext_not_both h1
    simp [h1, h2]
  · by_cases h2 : ExtendsBy G q p e <;> simp [h1, h2]

lemma Pm_ne_zero {w : E → ℝ} {p q : Path G S v} (h : Pm w p q ≠ 0) : ∃ e, ExtendsBy G p q e := by
  by_contra hc
  push Not at hc
  apply h
  unfold Pm
  exact Finset.sum_eq_zero (fun e _ => by rw [if_neg (hc e)])

lemma Pm_sq (hG : IsSimple G) (w : E → ℝ) (hw : ∀ e, 0 < w e) (p q : Path G S v) :
    Pm w p q ^ 2 = ∑ e, if ExtendsBy G p q e then w e else 0 := by
  by_cases hex : ∃ e, ExtendsBy G p q e
  · obtain ⟨e, he⟩ := hex
    have hsum : ∀ f : E → ℝ, (∑ e', if ExtendsBy G p q e' then f e' else 0) = f e := by
      intro f
      rw [Finset.sum_eq_single e]
      · rw [if_pos he]
      · intro e' _ hne; rw [if_neg]; intro h'; exact hne (ext_edge_unique hG h' he)
      · simp
    unfold Pm
    rw [hsum, hsum, Real.sq_sqrt (hw e).le]
  · push Not at hex
    unfold Pm
    simp [hex]

lemma Pm_row (hG : IsSimple G) (w : E → ℝ) (hw : ∀ e, 0 < w e) (p : Path G S v) :
    (∑ q, Pm w p q ^ 2) ≤ ∑ e, if last p ∈ G.ends e then w e else 0 := by
  simp_rw [Pm_sq hG w hw p]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro e _
  by_cases hex : ∃ q, ExtendsBy G p q e
  · obtain ⟨q, hq⟩ := hex
    rw [Finset.sum_eq_single q]
    · rw [if_pos hq, if_pos]
      rw [ext_ends hq]; exact Sym2.mem_mk_left _ _
    · intro q' _ hne; rw [if_neg]; intro h'; exact hne (ext_child_unique hq h').symm
    · simp
  · push Not at hex
    simp only [hex, if_false, Finset.sum_const_zero]
    split_ifs
    · exact (hw e).le
    · exact le_refl _

lemma squaredNorm_nonneg {I : Type} [Fintype I] (x : I → ℝ) : 0 ≤ squaredNorm x :=
  Finset.sum_nonneg (fun i _ => sq_nonneg _)

lemma transpose_bound (hG : IsSimple G) (w : E → ℝ) (hw : ∀ e, 0 < w e) (K : ℝ)
    (hK : ∀ u, (∑ e, if u ∈ G.ends e then w e else 0) ≤ K) (x : Path G S v → ℝ) :
    squaredNorm ((Pm w).transpose *ᵥ x) ≤ K * squaredNorm x := by
  unfold squaredNorm
  have h1 : ∀ q, ((Pm w).transpose *ᵥ x) q ^ 2 = ∑ p, Pm w p q ^ 2 * x p ^ 2 := by
    intro q
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    rw [sq_sum_single]
    · simp_rw [mul_pow]
    · intro p p' hp hp'
      obtain ⟨e, he⟩ := Pm_ne_zero (left_ne_zero_of_mul hp)
      obtain ⟨e', he'⟩ := Pm_ne_zero (left_ne_zero_of_mul hp')
      exact ext_parent_unique he he'
  simp_rw [h1]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p _
  rw [← Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact (Pm_row hG w hw p).trans (hK _)

lemma down_bound (hG : IsSimple G) (w : E → ℝ) (hw : ∀ e, 0 < w e) (K : ℝ) (hK0 : 0 ≤ K)
    (hK : ∀ u, (∑ e, if u ∈ G.ends e then w e else 0) ≤ K) (x : Path G S v → ℝ) :
    squaredNorm (Pm w *ᵥ x) ≤ K * squaredNorm x := by
  set y := Pm w *ᵥ x
  have hdot : squaredNorm y = ∑ q, x q * ((Pm w).transpose *ᵥ y) q := by
    have : squaredNorm y = y ⬝ᵥ (Pm w *ᵥ x) := by
      unfold squaredNorm dotProduct; simp_rw [sq]; rfl
    rw [this, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
    rfl
  have hcs : squaredNorm y ^ 2 ≤ squaredNorm x * squaredNorm ((Pm w).transpose *ᵥ y) := by
    rw [hdot]; unfold squaredNorm
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have ht := transpose_bound hG w hw K hK y
  have hx := squaredNorm_nonneg x
  have hy := squaredNorm_nonneg y
  have h2 : squaredNorm y * squaredNorm y ≤ squaredNorm y * (K * squaredNorm x) := by
    calc squaredNorm y * squaredNorm y = squaredNorm y ^ 2 := by ring
      _ ≤ squaredNorm x * squaredNorm ((Pm w).transpose *ᵥ y) := hcs
      _ ≤ squaredNorm x * (K * squaredNorm y) := mul_le_mul_of_nonneg_left ht hx
      _ = squaredNorm y * (K * squaredNorm x) := by ring
  rcases hy.lt_or_eq with hpos | hzero
  · exact le_of_mul_le_mul_left h2 hpos
  · rw [← hzero]; exact mul_nonneg hK0 hx

/-- The quadratic-form bound $\|Bx\|^2 \le 4K\|x\|^2$. -/
theorem pathMatrix_sq_bound (hG : IsSimple G) (w : E → ℝ) (hw : ∀ e, 0 < w e) (K : ℝ) (hK0 : 0 ≤ K)
    (hK : ∀ u, (∑ e, if u ∈ G.ends e then w e else 0) ≤ K) (x : Path G S v → ℝ) :
    squaredNorm (pathMatrix G S v w *ᵥ x) ≤ 4 * K * squaredNorm x := by
  rw [pathMatrix_eq, Matrix.add_mulVec]
  have ha := down_bound hG w hw K hK0 hK x
  have hb := transpose_bound hG w hw K hK x
  have htri : squaredNorm (Pm w *ᵥ x + (Pm w).transpose *ᵥ x) ≤
      2 * squaredNorm (Pm w *ᵥ x) + 2 * squaredNorm ((Pm w).transpose *ᵥ x) := by
    unfold squaredNorm
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro i _
    have key : ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := fun a b => by
      nlinarith [sq_nonneg (a - b)]
    exact key _ _
  linarith

theorem part2 (hG : IsSimple G) (w : E → ℝ) (hw : ∀ e, 0 < w e) (K : ℝ) (hK0 : 0 ≤ K)
    (hK : ∀ u, (∑ e, if u ∈ G.ends e then w e else 0) ≤ K) :
    EuclideanBound (pathMatrix G S v w) (2 * Real.sqrt K) := by
  intro x
  have h := pathMatrix_sq_bound hG w hw K hK0 hK x
  calc Real.sqrt (squaredNorm (pathMatrix G S v w *ᵥ x))
      ≤ Real.sqrt (4 * K * squaredNorm x) := Real.sqrt_le_sqrt h
    _ = 2 * Real.sqrt K * Real.sqrt (squaredNorm x) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

end Part2

end PATHW

open DetPermanentApprox.Main

theorem solution {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DetPermanentApprox.Main.Graph V E) (hG : IsSimple G) (hN : 2 ≤ Fintype.card V)
    (w : E → ℝ) (hw : ∀ e, 0 < w e) (S : Finset V) (v : V) (hv : v ∈ S) :
    let B := pathMatrix G S v w
    let Bc : Matrix (Path G S v) (Path G S v) ℂ := B.map (fun x => (x : ℂ))
    let r := rootPath G S v hv
    (∀ s : ℂ, complexZ G S (fun e => s * (w e : ℂ)) ≠ 0 →
      IsUnit (Matrix.det (1 + s • (Bc * Bc))) →
      complexZ G (S.erase v) (fun e => s * (w e : ℂ)) /
        complexZ G S (fun e => s * (w e : ℂ)) = ((1 + s • (Bc * Bc))⁻¹) r r) ∧
    (∀ (K : ℚ) (y : E → ℝ), 1 ≤ K → y ∈ degreeRegion G (K : ℝ) →
      w = expWeights y → EuclideanBound B (2 * Real.sqrt (K : ℝ))) := by
  intro B Bc r
  refine ⟨fun s hZ hdet => PATHW.part1 hG w hw hv s hZ hdet, ?_⟩
  intro K y hK1 hy hwy
  have hK0 : (0 : ℝ) ≤ (K : ℝ) := by
    have : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
    linarith
  apply PATHW.part2 hG w hw (K : ℝ) hK0
  intro u
  have h := hy u
  subst hwy
  refine le_trans (le_of_eq ?_) h
  apply Finset.sum_congr rfl
  intro e _
  simp only [Incident, expWeights]
  by_cases hu : u ∈ G.ends e <;> simp [hu]
