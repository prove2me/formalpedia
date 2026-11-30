-- Prove2me | solution 1 for InflMaxAdapt.arcDP_eq_edgeDP
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:12:55.411136+00:00
-- url     : https://prove2.me/submissions/2d59482b-f056-4c86-90ed-4f86a6451cfb

import Mathlib
import Definitions.hex_35.hex_24.Def_InflMaxAdapt_arcWeight
import Definitions.hex_d0.hex_4c.Def_InflMaxAdapt_arcCascade
import Definitions.hex_93.hex_3a.Def_InflMaxAdapt_edgeWeight
import Definitions.hex_b8.hex_a9.Def_InflMaxAdapt_edgeCascade
import Definitions.hex_a4.hex_b5.Def_InflMaxAdapt_symmToEdge
import Definitions.hex_87.hex_83.Def_InflMaxAdapt_ConnSet
import Definitions.hex_da.hex_1b.Def_InflMaxAdapt_FinBern
import Definitions.hex_5a.hex_b2.Def_InflMaxAdapt_DP

namespace InflMaxAdapt
namespace CLE
open FinBern Finset

set_option linter.unusedSectionVars false

variable {V : Type} [Fintype V] [DecidableEq V]

/-- vertices reachable from `F` along `T`-steps avoiding `D` -/
noncomputable def reach (T : V → V → Prop) (D F : Finset V) : Finset V := by
  classical
  exact univ.filter fun w => ∃ f ∈ F, Relation.ReflTransGen (fun a b => T a b ∧ a ∉ D ∧ b ∉ D) f w

theorem mem_reach {T : V → V → Prop} {D F : Finset V} {w : V} :
    w ∈ reach T D F ↔ ∃ f ∈ F, Relation.ReflTransGen (fun a b => T a b ∧ a ∉ D ∧ b ∉ D) f w := by
  unfold reach; simp

noncomputable def outS (T : V → V → Prop) (D : Finset V) (x : V) : Finset V := by
  classical
  exact univ.filter fun y => y ∉ D ∧ T x y

theorem mem_outS {T : V → V → Prop} {D : Finset V} {x y : V} :
    y ∈ outS T D x ↔ y ∉ D ∧ T x y := by
  unfold outS; simp

theorem reach_empty (T : V → V → Prop) (D : Finset V) : reach T D ∅ = ∅ := by
  ext w; simp [mem_reach]

theorem reach_step (T : V → V → Prop) (D F : Finset V) (x : V) (hx : x ∈ F)
    (hFD : ∀ f ∈ F, f ∉ D) :
    reach T D F = insert x (reach T (insert x D) (F.erase x ∪ outS T (insert x D) x)) := by
  ext w
  rw [mem_insert, mem_reach, mem_reach]
  constructor
  · rintro ⟨f, hf, hfw⟩
    induction hfw with
    | refl =>
      by_cases hfx : f = x
      · left; exact hfx
      · right; exact ⟨f, mem_union_left _ (mem_erase.2 ⟨hfx, hf⟩), Relation.ReflTransGen.refl⟩
    | @tail b c _ hbc ih =>
      by_cases hc : c = x
      · left; exact hc
      right
      have hcD : c ∉ insert x D := by
        rw [mem_insert]; push Not; exact ⟨hc, hbc.2.2⟩
      by_cases hb : b = x
      · subst hb
        exact ⟨c, mem_union_right _ (mem_outS.2 ⟨hcD, hbc.1⟩), Relation.ReflTransGen.refl⟩
      · have hbD : b ∉ insert x D := by
          rw [mem_insert]; push Not; exact ⟨hb, hbc.2.1⟩
        rcases ih with hbx | ⟨f', hf', hf'b⟩
        · exact absurd hbx hb
        · exact ⟨f', hf', hf'b.tail ⟨hbc.1, hbD, hcD⟩⟩
  · have hmono : ∀ a b, (T a b ∧ a ∉ insert x D ∧ b ∉ insert x D) → (T a b ∧ a ∉ D ∧ b ∉ D) :=
      fun a b ⟨h1, h2, h3⟩ =>
        ⟨h1, fun h => h2 (mem_insert_of_mem h), fun h => h3 (mem_insert_of_mem h)⟩
    rintro (rfl | ⟨f, hf, hfw⟩)
    · exact ⟨w, hx, Relation.ReflTransGen.refl⟩
    · rcases mem_union.1 hf with hf | hf
      · exact ⟨f, (mem_erase.1 hf).2, Relation.ReflTransGen.mono hmono _ _ hfw⟩
      · obtain ⟨hfD, hxf⟩ := mem_outS.1 hf
        refine ⟨x, hx, Relation.ReflTransGen.head ⟨hxf, hFD x hx, fun h => hfD (mem_insert_of_mem h)⟩
          (Relation.ReflTransGen.mono hmono _ _ hfw)⟩

theorem reach_congr {T T' : V → V → Prop} {D : Finset V} (F : Finset V)
    (H : ∀ a b, a ∉ D → b ∉ D → (T a b ↔ T' a b)) : reach T D F = reach T' D F := by
  have : (fun a b => T a b ∧ a ∉ D ∧ b ∉ D) = (fun a b => T' a b ∧ a ∉ D ∧ b ∉ D) := by
    funext a b
    apply propext
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨(H a b h2 h3).1 h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨(H a b h2 h3).2 h1, h2, h3⟩
  ext w; rw [mem_reach, mem_reach, this]

theorem outS_congr {T T' : V → V → Prop} {D : Finset V} {x : V}
    (H : ∀ y, y ∉ D → (T x y ↔ T' x y)) : outS T D x = outS T' D x := by
  ext y; rw [mem_outS, mem_outS]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, (H y h1).1 h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, (H y h1).2 h2⟩

/-- resampling the part of the configuration on a fixed set `P2` disjoint from a fixed set `P1`. -/
theorem resample_const {ι : Type} [Fintype ι] [DecidableEq ι] (r : ι → ℝ) (P1 P2 : Finset ι)
    (hd : Disjoint P1 P2) (O : Finset ι → Finset V) (hO : ∀ B, O B = O (B ∩ P1))
    (Rf : Finset V → Finset ι → Finset V) (hR : ∀ M C, Rf M C = Rf M (C ∩ P2))
    (g : Finset V → ℝ) :
    ∑ A, pw r A * g (Rf (O A) A) = ∑ A, pw r A * ∑ B, pw r B * g (Rf (O A) B) := by
  refine resample (S := fun _ => P1) (fun _ _ _ => rfl) (fun A X => g (Rf (O A) X)) ?_ ?_
  · intro A A' X h
    show g (Rf (O A') X) = g (Rf (O A) X)
    rw [hO A', ← h, ← hO A]
  · intro A X X' h
    show g (Rf (O A) X) = g (Rf (O A) X')
    have key : ∀ Y : Finset ι, Y ∩ P2 = (Y \ P1) ∩ P2 := by
      intro Y; ext i
      simp only [mem_inter, mem_sdiff]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, fun h3 => Finset.disjoint_left.1 hd h3 h2⟩, h2⟩
      · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
    have hX : X ∩ P2 = X' ∩ P2 := by rw [key X, key X', h]
    rw [hR _ X, hR _ X', hX]

/-- Law of the preimage of a Bernoulli set under an injection. -/
theorem sum_pw_preimage {ι : Type} [Fintype ι] [DecidableEq ι] (r : ι → ℝ) (f : V → ι)
    (hf : Function.Injective f) (Φ : Finset V → ℝ) :
    ∑ A : Finset ι, pw r A * Φ (univ.filter fun y => f y ∈ A) =
      ∑ M : Finset V, pw (fun y => r (f y)) M * Φ M := by
  classical
  let ψ : Finset V → ι → Bool → ℝ := fun M i b =>
    if (∀ y, f y = i → b = decide (y ∈ M)) then 1 else 0
  have hψ : ∀ M y₀ b, ψ M (f y₀) b = if b = decide (y₀ ∈ M) then 1 else 0 := by
    intro M y₀ b
    simp only [ψ]
    by_cases h1 : b = decide (y₀ ∈ M)
    · rw [if_pos h1, if_pos]; intro y hy; rw [hf hy]; exact h1
    · rw [if_neg h1, if_neg]; intro h; exact h1 (h y₀ rfl)
  have hψ' : ∀ M i b, (∀ y, f y ≠ i) → ψ M i b = 1 := by
    intro M i b hi
    simp only [ψ]; rw [if_pos]; intro y hy; exact absurd hy (hi y)
  have key : ∀ M : Finset V, ∑ A : Finset ι,
      pw r A * (if (univ.filter fun y => f y ∈ A) = M then (1 : ℝ) else 0) =
      pw (fun y => r (f y)) M := by
    intro M
    have h1 : ∀ A : Finset ι, pw r A * (if (univ.filter fun y => f y ∈ A) = M then (1 : ℝ) else 0)
        = ∏ i, (fun i b => fac r i b * ψ M i b) i (decide (i ∈ A)) := by
      intro A
      simp only
      rw [Finset.prod_mul_distrib, ← pw_eq_prod_fac]
      congr 1
      simp only [ψ]
      rw [Finset.prod_boole]
      have : (univ.filter fun y => f y ∈ A) = M ↔
          ∀ i ∈ (univ : Finset ι), ∀ y, f y = i → decide (i ∈ A) = decide (y ∈ M) := by
        constructor
        · rintro rfl i _ y rfl; simp
        · intro h; ext y
          have := h (f y) (mem_univ _) y rfl
          simp only [mem_filter, mem_univ, true_and]
          simpa using this
      by_cases hc : (univ.filter fun y => f y ∈ A) = M
      · rw [if_pos hc, if_pos (this.1 hc)]
      · rw [if_neg hc, if_neg (fun h => hc (this.2 h))]
    rw [Finset.sum_congr rfl fun A _ => h1 A]
    refine (sum_prod_mem (fun i b => fac r i b * ψ M i b)).trans ?_
    rw [pw_eq_prod_fac]
    have h2 : ∀ i, i ∉ univ.image f → (fac r i true * ψ M i true + fac r i false * ψ M i false) = 1 := by
      intro i hi
      have hi' : ∀ y, f y ≠ i := fun y hy => hi (mem_image.2 ⟨y, mem_univ _, hy⟩)
      rw [hψ' M i true hi', hψ' M i false hi']; simp [fac]
    rw [← Finset.prod_subset (subset_univ (univ.image f)) (fun i _ hi => h2 i hi),
      Finset.prod_image (fun a _ b _ h => hf h)]
    refine Finset.prod_congr rfl fun y _ => ?_
    rw [hψ, hψ]
    by_cases hy : y ∈ M <;> simp [fac, hy]
  calc ∑ A : Finset ι, pw r A * Φ (univ.filter fun y => f y ∈ A)
      = ∑ A : Finset ι, ∑ M : Finset V,
          pw r A * (if (univ.filter fun y => f y ∈ A) = M then (1 : ℝ) else 0) * Φ M := by
        refine Finset.sum_congr rfl fun A _ => ?_
        rw [Finset.sum_eq_single (univ.filter fun y => f y ∈ A)]
        · simp
        · intro M _ hM; rw [if_neg (Ne.symm hM)]; simp
        · simp
    _ = ∑ M : Finset V, pw (fun y => r (f y)) M * Φ M := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun M _ => ?_
        rw [← key M, Finset.sum_mul]

/-- one-step transmission relations -/
def arcT (A : Finset (V × V)) (a b : V) : Prop := (a, b) ∈ A
def edgeT (E : Finset (Sym2 V)) (a b : V) : Prop := s(a, b) ∈ E ∧ a ≠ b

theorem outS_arc (A : Finset (V × V)) (D : Finset V) (x : V) :
    outS (arcT A) D x = (univ.filter fun y => (x, y) ∈ A).filter (fun y => y ∉ D) := by
  ext y; simp [mem_outS, arcT, and_comm]

theorem outS_edge (E : Finset (Sym2 V)) (D : Finset V) (x : V) (hx : x ∈ D) :
    outS (edgeT E) D x = (univ.filter fun y => s(x, y) ∈ E).filter (fun y => y ∉ D) := by
  ext y
  simp only [mem_outS, edgeT, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
  · rintro ⟨h2, h1⟩; exact ⟨h1, h2, fun h => h1 (h ▸ hx)⟩

/-- The generalized cascade law: exploring from `F` while avoiding `D`. -/
theorem law (p : V → V → ℝ) (h : IsUndirected p) (n : ℕ) :
    ∀ (D F : Finset V), (univ \ D).card ≤ n → (∀ f ∈ F, f ∉ D) → ∀ g : Finset V → ℝ,
      ∑ A : Finset (V × V), pw (fun a => p a.1 a.2) A * g (reach (arcT A) D F) =
        ∑ E : Finset (Sym2 V), pw (symmToEdge p h) E * g (reach (edgeT E) D F) := by
  classical
  induction n with
  | zero =>
    intro D F hc hF g
    have hF0 : F = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro f hf
      have : f ∈ univ \ D := mem_sdiff.2 ⟨mem_univ _, hF f hf⟩
      rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hc)] at this
      simp at this
    subst hF0
    simp only [reach_empty]
    rw [← Finset.sum_mul, ← Finset.sum_mul, sum_pw, sum_pw]
  | succ n ih =>
    intro D F hc hF g
    rcases F.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp only [reach_empty]
      rw [← Finset.sum_mul, ← Finset.sum_mul, sum_pw, sum_pw]
    have hxD : x ∉ D := hF x hx
    set D' := insert x D with hD'
    have hxD' : x ∈ D' := mem_insert_self x D
    have hc' : (univ \ D').card ≤ n := by
      have hss : univ \ D' ⊂ univ \ D := by
        refine ⟨sdiff_subset_sdiff (subset_refl _) (subset_insert _ _), ?_⟩
        intro hsub
        have : x ∈ univ \ D := mem_sdiff.2 ⟨mem_univ _, hxD⟩
        exact (mem_sdiff.1 (hsub this)).2 hxD'
      have := Finset.card_lt_card hss
      omega
    have hF0 : ∀ M : Finset V, ∀ f ∈ F.erase x ∪ M.filter (fun y => y ∉ D'), f ∉ D' := by
      intro M f hf
      rcases mem_union.1 hf with hf | hf
      · rw [hD', mem_insert]; push Not
        exact ⟨(mem_erase.1 hf).1, hF f (mem_erase.1 hf).2⟩
      · exact (mem_filter.1 hf).2
    let K : Finset V → ℝ := fun M => ∑ E : Finset (Sym2 V), pw (symmToEdge p h) E *
      g (insert x (reach (edgeT E) D' (F.erase x ∪ M.filter (fun y => y ∉ D'))))
    -- arc side
    have harc : ∑ A : Finset (V × V), pw (fun a => p a.1 a.2) A * g (reach (arcT A) D F) =
        ∑ A : Finset (V × V), pw (fun a => p a.1 a.2) A *
          K (univ.filter fun y => (x, y) ∈ A) := by
      simp only [reach_step _ D F x hx hF]
      rw [resample_const (fun a : V × V => p a.1 a.2)
        (univ.filter fun a : V × V => a.1 = x ∧ a.2 ∉ D')
        (univ.filter fun a : V × V => a.1 ∉ D' ∧ a.2 ∉ D') ?_
        (fun A => outS (arcT A) D' x) ?_
        (fun M C => reach (arcT C) D' (F.erase x ∪ M)) ?_ (fun W => g (insert x W))]
      · refine Finset.sum_congr rfl fun A _ => ?_
        congr 1
        rw [outS_arc]
        exact ih D' _ hc' (hF0 _) (fun W => g (insert x W))
      · rw [Finset.disjoint_left]
        intro a ha1 ha2
        simp only [mem_filter, mem_univ, true_and] at ha1 ha2
        exact ha2.1 (ha1.1 ▸ hxD')
      · intro B
        apply outS_congr
        intro y hy
        simp [arcT, hy]
      · intro M C
        apply reach_congr
        intro a b ha hb
        simp [arcT, ha, hb]
    -- edge side
    have hedge : ∑ E : Finset (Sym2 V), pw (symmToEdge p h) E * g (reach (edgeT E) D F) =
        ∑ E : Finset (Sym2 V), pw (symmToEdge p h) E *
          K (univ.filter fun y => s(x, y) ∈ E) := by
      simp only [reach_step _ D F x hx hF]
      rw [resample_const (symmToEdge p h)
        (univ.filter fun e : Sym2 V => ∃ y, y ∉ D' ∧ e = s(x, y))
        (univ.filter fun e : Sym2 V => ∀ a ∈ e, a ∉ D') ?_
        (fun E => outS (edgeT E) D' x) ?_
        (fun M C => reach (edgeT C) D' (F.erase x ∪ M)) ?_ (fun W => g (insert x W))]
      · refine Finset.sum_congr rfl fun E _ => ?_
        congr 1
        rw [outS_edge _ _ _ hxD']
      · rw [Finset.disjoint_left]
        intro e he1 he2
        simp only [mem_filter, mem_univ, true_and] at he1 he2
        obtain ⟨y, _, rfl⟩ := he1
        exact he2 x (Sym2.mem_mk_left x y) hxD'
      · intro B
        apply outS_congr
        intro y hy
        simp only [edgeT, mem_inter, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨⟨h1, y, hy, rfl⟩, h2⟩
        · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
      · intro M C
        apply reach_congr
        intro a b ha hb
        simp only [edgeT, mem_inter, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨⟨h1, ?_⟩, h2⟩
          intro z hz
          rcases Sym2.mem_iff.1 hz with rfl | rfl
          · exact ha
          · exact hb
        · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
    rw [harc, hedge, sum_pw_preimage _ (fun y => (x, y)) (fun a b hab => (Prod.mk.inj hab).2),
      sum_pw_preimage _ (fun y => s(x, y)) (fun a b hab => Sym2.congr_right.1 hab)]
    rfl

theorem arcCascade_eq (A : Finset (V × V)) (S : Finset V) :
    arcCascade A S = reach (arcT A) ∅ S := by
  ext w; simp [arcCascade, mem_reach, arcT]

theorem edgeCascade_eq (E : Finset (Sym2 V)) (S : Finset V) :
    edgeCascade E S = reach (edgeT E) ∅ S := by
  ext w
  have hm : w ∈ edgeCascade E S ↔ ConnSet E w S := by unfold edgeCascade; simp
  rw [hm, mem_reach]
  unfold ConnSet Conn
  simp only [Finset.notMem_empty, not_false_eq_true, and_true]
  refine exists_congr fun s => and_congr_right fun _ => ?_
  rw [SimpleGraph.reachable_comm, SimpleGraph.reachable_iff_reflTransGen]
  have : (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).Adj = edgeT E := by
    funext a b; simp [edgeT]
  rw [this]

end CLE
end InflMaxAdapt

namespace InflMaxAdapt
namespace CLE
open Finset

theorem arcNew_eq {V : Type} [Fintype V] [DecidableEq V] (A : Finset (V × V)) (W : Finset V)
    (v : V) (hv : v ∉ W) : arcNew A W v = reach (arcT A) W {v} := by
  unfold arcNew
  rw [if_neg hv]
  ext w; simp [arcCascade, mem_reach, arcT]

theorem edgeNew_eq {V : Type} [Fintype V] [DecidableEq V] (E : Finset (Sym2 V)) (W : Finset V)
    (v : V) (hv : v ∉ W) : edgeNew E W v = reach (edgeT E) W {v} := by
  unfold edgeNew
  rw [if_neg hv]
  ext w
  have hm : ∀ E' : Finset (Sym2 V), w ∈ edgeCascade E' {v} ↔ ConnSet E' w {v} := by
    intro E'; unfold edgeCascade; simp
  rw [hm, mem_reach]
  unfold ConnSet Conn
  refine exists_congr fun s => and_congr_right fun _ => ?_
  rw [SimpleGraph.reachable_comm, SimpleGraph.reachable_iff_reflTransGen]
  have : (SimpleGraph.fromEdgeSet ((E.filter fun e => ∀ x ∈ e, x ∉ W : Finset (Sym2 V)) :
      Set (Sym2 V))).Adj = fun a b => edgeT E a b ∧ a ∉ W ∧ b ∉ W := by
    funext a b
    simp only [SimpleGraph.fromEdgeSet_adj, Finset.coe_filter, Set.mem_setOf_eq, edgeT,
      Sym2.mem_iff, forall_eq_or_imp, forall_eq]
    apply propext
    tauto
  rw [this]

end CLE
end InflMaxAdapt

open InflMaxAdapt InflMaxAdapt.CLE in
theorem solution {V : Type} [Fintype V] [DecidableEq V] (p : V → V → ℝ)
    (hp : ∀ u v, 0 ≤ p u v ∧ p u v ≤ 1) (h : IsUndirected p) (m : ℕ) (W : Finset V) :
    arcDP p m W = edgeDP (symmToEdge p h) m W := by
  induction m generalizing W with
  | zero => simp [arcDP, edgeDP]
  | succ m ih =>
    simp only [arcDP, edgeDP]
    split_ifs with hne
    · refine Finset.sup'_congr hne rfl fun v _ => ?_
      simp only [ih]
      have e1 : ∀ A, arcWeight p A = FinBern.pw (fun a => p a.1 a.2) A := fun A => rfl
      have e2 : ∀ E, edgeWeight (symmToEdge p h) E = FinBern.pw (symmToEdge p h) E := fun E => rfl
      simp only [e1, e2]
      by_cases hv : v ∈ W
      · simp only [arcNew, edgeNew, if_pos hv]
        rw [← Finset.sum_mul, ← Finset.sum_mul, FinBern.sum_pw, FinBern.sum_pw]
      · simp only [arcNew_eq _ W v hv, edgeNew_eq _ W v hv]
        exact law p h _ W {v} le_rfl (fun f hf => by rw [Finset.mem_singleton.1 hf]; exact hv)
          (fun X => edgeDP (symmToEdge p h) m (W ∪ X))
    · rfl
