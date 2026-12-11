-- Prove2me | solution 1 for MindUploadOpen.AlexanderUnion.collapse_duality
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-11T22:07:36.398055+00:00
-- url     : https://prove2.me/submissions/59417fb7-d39b-4637-8584-79b0f28845dc

import Definitions.hex_b9.hex_4e.Def_MOP_AlexanderUnion
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset

open MindUploadOpen.ConvexCodes MindUploadOpen.SimplicialLift MindUploadOpen.AlexanderUnion

private abbrev P2mFace (n : ℕ) := Finset (Fin n)
private abbrev p2mCompl {n : ℕ} (s : P2mFace n) : P2mFace n := Finset.univ \ s

private theorem p2mCompl_inv {n : ℕ} (s : P2mFace n) : p2mCompl (p2mCompl s) = s := by
  classical
  ext i
  simp [p2mCompl]

private theorem p2mCompl_rev {n : ℕ} {s t : P2mFace n} :
    p2mCompl s ⊆ p2mCompl t ↔ t ⊆ s := by
  classical
  constructor
  · intro h i hi
    by_contra hn
    exact (Finset.mem_sdiff.mp (h (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hn⟩))).2 hi
  · intro h i hi
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun ht => (Finset.mem_sdiff.mp hi).2 (h ht)⟩

private theorem p2mCompl_left {n : ℕ} {s t : P2mFace n} :
    p2mCompl s ⊆ t ↔ p2mCompl t ⊆ s := by
  simpa only [p2mCompl_inv] using (p2mCompl_rev (s := s) (t := p2mCompl t))

private theorem p2mCompl_right {n : ℕ} {s t : P2mFace n} :
    s ⊆ p2mCompl t ↔ t ⊆ p2mCompl s := by
  simpa only [p2mCompl_inv] using (p2mCompl_rev (s := p2mCompl s) (t := t))

private theorem p2mDown {n : ℕ} {K : Code n} (hK : IsSimplicial K)
    {a b : P2mFace n} (ha : a ∈ K) (hb : b ⊆ a) : b ∈ K := by
  exact hK a ha b hb

private theorem p2mDual_inv {n : ℕ} (K : Code n) : alexanderDual (alexanderDual K) = K := by
  classical
  ext a
  change (¬ (¬ p2mCompl (p2mCompl a) ∈ K)) ↔ a ∈ K
  simp

private theorem p2mDual_simp {n : ℕ} {K : Code n} (hK : IsSimplicial K) :
    IsSimplicial (alexanderDual K) := by
  intro a ha b hb
  change p2mCompl a ∉ K at ha
  change p2mCompl b ∉ K
  intro h
  exact ha (p2mDown hK h (p2mCompl_rev.mpr hb))

private theorem p2mFacetAbove {n : ℕ} {K : Code n} {a : P2mFace n} (ha : a ∈ K) :
    ∃ b : P2mFace n, Facet K b ∧ a ⊆ b := by
  classical
  let faces := Finset.univ.filter (fun b : P2mFace n => b ∈ K ∧ a ⊆ b)
  have hne : faces.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, Finset.Subset.rfl⟩⟩
  obtain ⟨b, hb, hmax⟩ := Finset.exists_max_image faces Finset.card hne
  have hbp : b ∈ K ∧ a ⊆ b := (Finset.mem_filter.mp hb).2
  refine ⟨b, ⟨hbp.1, ?_⟩, hbp.2⟩
  intro c hc hbc
  have hcf : c ∈ faces := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc, hbp.2.trans hbc⟩
  exact (Finset.eq_of_subset_of_card_le hbc (hmax c hcf)).symm

private theorem p2mCollapse_closed {n : ℕ} {K L : Code n} (h : ElementaryCollapse K L) :
    IsSimplicial L := by
  rcases h with ⟨hK, s, _, rfl⟩
  intro a ha b hb
  exact ⟨p2mDown hK ha.1 hb, fun hsa => ha.2 (hsa.trans hb)⟩

private theorem p2mCollapse_dual_step {n : ℕ} {K L : Code n} (h : ElementaryCollapse K L) :
    ElementaryCollapse (alexanderDual L) (alexanderDual K) := by
  classical
  have hL := p2mCollapse_closed h
  rcases h with ⟨hK, s, hs, rfl⟩
  let L : Code n := {a | a ∈ K ∧ ¬ s ⊆ a}
  change ElementaryCollapse (alexanderDual L) (alexanderDual K)
  obtain ⟨t, ⟨ht, hst⟩, huniq⟩ := hs.2.2
  have hstne : s ≠ t := by
    intro he
    subst t
    exact hs.2.1 ht
  have hbounded {a : P2mFace n} (ha : a ∈ K) (hsa : s ⊆ a) : a ⊆ t := by
    obtain ⟨b, hbf, hab⟩ := p2mFacetAbove ha
    have hb : b = t := huniq b ⟨hbf, hsa.trans hab⟩
    rwa [← hb]
  have htop (u : P2mFace n) (hu : u ∈ alexanderDual L) (hcu : p2mCompl t ⊆ u) :
      u ⊆ p2mCompl s := by
    have ha : p2mCompl u ∈ K := p2mDown hK ht.1 (p2mCompl_left.mp hcu)
    have hsa : s ⊆ p2mCompl u := by
      by_contra hn
      exact hu ⟨ha, hn⟩
    exact p2mCompl_right.mpr hsa
  have hct : p2mCompl t ∈ alexanderDual L := by
    change p2mCompl (p2mCompl t) ∉ L
    rw [p2mCompl_inv]
    exact fun hx => hx.2 hst
  have hcs : p2mCompl s ∈ alexanderDual L := by
    change p2mCompl (p2mCompl s) ∉ L
    rw [p2mCompl_inv]
    exact fun hx => hx.2 Finset.Subset.rfl
  have hflip : p2mCompl t ⊆ p2mCompl s := p2mCompl_rev.mpr hst
  have hneq : p2mCompl s ≠ p2mCompl t := by
    intro he
    exact hstne (by simpa only [p2mCompl_inv] using congrArg p2mCompl he)
  have hfacet : Facet (alexanderDual L) (p2mCompl s) := by
    refine ⟨hcs, ?_⟩
    intro u hu hsu
    exact Finset.Subset.antisymm (htop u hu (hflip.trans hsu)) hsu
  have hfree : FreeFace (alexanderDual L) (p2mCompl t) := by
    refine ⟨hct, (fun h => hneq (h.2 _ hcs hflip)), ?_⟩
    refine ⟨p2mCompl s, ⟨hfacet, hflip⟩, ?_⟩
    intro u hu
    exact (hu.1.2 _ hcs (htop u hu.1.1 hu.2)).symm
  refine ⟨p2mDual_simp hL, p2mCompl t, hfree, ?_⟩
  ext u
  change p2mCompl u ∉ K ↔ (p2mCompl u ∉ L ∧ ¬ p2mCompl t ⊆ u)
  constructor
  · intro hu
    exact ⟨fun huL => hu huL.1, fun htu => hu (p2mDown hK ht.1 (p2mCompl_left.mp htu))⟩
  · rintro ⟨hu, htu⟩ huK
    have hsu : s ⊆ p2mCompl u := by
      by_contra hn
      exact hu ⟨huK, hn⟩
    exact htu (p2mCompl_left.mpr (hbounded huK hsu))

private theorem p2mCollapse_dual {n : ℕ} {K L : Code n} (h : Collapses K L) :
    Collapses (alexanderDual L) (alexanderDual K) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    exact (Relation.ReflTransGen.single (p2mCollapse_dual_step hstep)).trans ih

set_option linter.unusedVariables false in
theorem solution (n : ℕ) (K L : Code n) (hK : IsSimplicial K) (hL : IsSimplicial L)
    (hKL : K ⊆ L) : Collapses L K ↔ Collapses (alexanderDual K) (alexanderDual L) := by
  refine ⟨p2mCollapse_dual, ?_⟩
  intro h
  simpa only [p2mDual_inv] using p2mCollapse_dual h
