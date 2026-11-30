-- Prove2me | solution 1 for OAI.Saxl.signEquiv_rowAverage
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-19T02:09:45.500748+00:00
-- url     : https://prove2.me/submissions/b691f131-bd39-4615-a6ac-9c98c840c539

import Mathlib
import Definitions.hex_01.hex_35.Def_Saxl
import Definitions.hex_f6.hex_4b.Def_OAI_RepresentationTheory_Saxl_Basic
import Definitions.hex_7f.hex_00.Def_OAI_RepresentationTheory_Saxl_Polytabloid
import Definitions.hex_36.hex_a8.Def_OAI_RepresentationTheory_Saxl_SpechtSubmodule
import Definitions.hex_c5.hex_14.Def_OAI_RepresentationTheory_Saxl_SpechtDuality
import Definitions.hex_c4.hex_e4.Def_OAI_RepresentationTheory_Saxl_TableauTransport
import Definitions.hex_57.hex_4b.Def_OAI_RepresentationTheory_Saxl_StaircaseTensor
import Definitions.hex_df.hex_1f.Def_OAI_RepresentationTheory_Saxl_HighProjection
import Definitions.hex_b5.hex_6d.Def_OAI_RepresentationTheory_Saxl_CoordinateSector
import Definitions.hex_e6.hex_04.Def_OAI_RepresentationTheory_Saxl_PositionSplit
import Definitions.hex_1c.hex_54.Def_OAI_RepresentationTheory_Saxl_BandFactorization
import Definitions.hex_93.hex_df.Def_OAI_RepresentationTheory_Saxl_PathAlternation
import Definitions.hex_76.hex_82.Def_OAI_RepresentationTheory_Saxl_BandMatrices
import Definitions.hex_b2.hex_c7.Def_OAI_RepresentationTheory_Saxl_PathContraction
import Definitions.hex_e5.hex_7b.Def_OAI_RepresentationTheory_Saxl_ColumnContraction
import Definitions.hex_c6.hex_51.Def_OAI_RepresentationTheory_Saxl_BandPairing
import Definitions.hex_05.hex_56.Def_OAI_RepresentationTheory_Saxl_CyclicSector
import Definitions.hex_7f.hex_c3.Def_OAI_RepresentationTheory_Saxl_BandSupport
import Definitions.hex_8b.hex_45.Def_OAI_RepresentationTheory_Saxl_ShapeRigidity
import Definitions.hex_3d.hex_b6.Def_OAI_RepresentationTheory_Saxl_SpechtClassification
import Definitions.hex_98.hex_fb.Def_OAI_RepresentationTheory_Saxl_SupportSeparation
import Definitions.hex_41.hex_03.Def_OAI_RepresentationTheory_Saxl_PositionTensor
import Definitions.hex_5b.hex_17.Def_OAI_RepresentationTheory_Saxl_BandOrbit
import Definitions.hex_29.hex_e6.Def_OAI_RepresentationTheory_Saxl_BandGlue
import Definitions.hex_ac.hex_11.Def_OAI_RepresentationTheory_Saxl_SignEquivalence
import Definitions.hex_c0.hex_d2.Def_OAI_RepresentationTheory_Saxl_PieriRestriction
import Definitions.hex_f7.hex_61.Def_OAI_RepresentationTheory_Saxl_StripExtension
import Definitions.hex_4d.hex_95.Def_OAI_RepresentationTheory_Saxl_SizedStrips
import Definitions.hex_b2.hex_f0.Def_OAI_RepresentationTheory_Saxl_HorizontalRemoval
import Definitions.hex_46.hex_b3.Def_OAI_RepresentationTheory_Saxl_YoungRule
import Definitions.hex_7f.hex_2e.Def_OAI_RepresentationTheory_Saxl_CyclicTensor
import Definitions.hex_9a.hex_fe.Def_OAI_RepresentationTheory_Saxl_RepeatedProjection
import Definitions.hex_9f.hex_05.Def_OAI_RepresentationTheory_Saxl_StaircaseSign

open OAI OAI.Saxl
open scoped TensorProduct
universe uX uY uZ
theorem h42_finset_eq {X : Type*} [DecidableEq X]
    (A B : Finset X) (w : X → ℤ)
    (hp : ∀ x ∈ B, 0 < w x) (hn : ∀ x ∉ B, w x < 0)
    (he : ∑ x ∈ A, w x = ∑ x ∈ B, w x) : A = B := by
  have h1 := Finset.sum_sdiff (s₁ := A ∩ B) (s₂ := A) (f := w) Finset.inter_subset_left
  have h2 := Finset.sum_sdiff (s₁ := A ∩ B) (s₂ := B) (f := w) Finset.inter_subset_right
  have e1 : A \ (A ∩ B) = A \ B := by ext x; simp
  have e2 : B \ (A ∩ B) = B \ A := by ext x; simp [and_comm]
  rw [e1] at h1; rw [e2] at h2
  have hAB : ∑ x ∈ A \ B, w x = ∑ x ∈ B \ A, w x := by omega
  have hle : ∑ x ∈ A \ B, w x ≤ 0 := Finset.sum_nonpos (fun x hx => by
    have := hn x (Finset.mem_sdiff.1 hx).2; omega)
  have hge : 0 ≤ ∑ x ∈ B \ A, w x := Finset.sum_nonneg (fun x hx => by
    have := hp x (Finset.mem_sdiff.1 hx).1; omega)
  have d1 : A \ B = ∅ := by
    by_contra hne
    obtain ⟨y, hy⟩ := Finset.nonempty_iff_ne_empty.2 hne
    have : ∑ x ∈ A \ B, w x < 0 := Finset.sum_neg (fun x hx => hn x (Finset.mem_sdiff.1 hx).2) ⟨y, hy⟩
    omega
  have d2 : B \ A = ∅ := by
    by_contra hne
    obtain ⟨y, hy⟩ := Finset.nonempty_iff_ne_empty.2 hne
    have : 0 < ∑ x ∈ B \ A, w x := Finset.sum_pos (fun x hx => hp x (Finset.mem_sdiff.1 hx).1) ⟨y, hy⟩
    omega
  rw [Finset.sdiff_eq_empty_iff_subset] at d1 d2
  exact Finset.Subset.antisymm d1 d2

theorem h42_columnAlt_mul {n d : ℕ} {μ : YoungDiagram} (t : Tableau n μ)
    (h : columnGroup t) :
    columnAlt (d := d) t * wordRep n d (h : Equiv.Perm (Fin n)) =
      signC (h : Equiv.Perm (Fin n)) • columnAlt t := by
  classical
  let _ := Fintype.ofFinite (columnGroup t)
  unfold columnAlt
  rw [Finset.sum_mul, Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight h) _ _ (fun g => ?_)
  simp only [Equiv.coe_mulRight, Subgroup.coe_mul, map_mul, smul_smul, smul_mul_assoc]
  congr 1
  rw [mul_comm (signC (g : Equiv.Perm (Fin n))), ← mul_assoc, signC_mul_self, one_mul]

theorem h42_collision {n d : ℕ} {μ : YoungDiagram} (t : Tableau n μ)
    (a : Fin n → Fin d) (i j : Fin n) (hij : i ≠ j)
    (hc : (t i).val.2 = (t j).val.2) (ha : a i = a j) :
    columnAlt t (Pi.single a (1 : ℂ)) = 0 := by
  classical
  have hτ : Equiv.swap i j ∈ columnGroup t := by
    intro k
    rcases eq_or_ne k i with rfl | hki
    · simp [hc]
    rcases eq_or_ne k j with rfl | hkj
    · simp [hc]
    rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
  have hfix : wordRep n d (Equiv.swap i j) (Pi.single a (1 : ℂ)) = Pi.single a 1 := by
    rw [wordRep_single]
    congr 1
    funext k
    simp only [Function.comp_apply, Equiv.swap_inv]
    rcases eq_or_ne k i with rfl | hki
    · simp [ha]
    rcases eq_or_ne k j with rfl | hkj
    · simp [ha]
    rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
  have hm := congrArg (fun f => f (Pi.single a (1 : ℂ))) (h42_columnAlt_mul (d := d) t ⟨_, hτ⟩)
  simp only [Module.End.mul_apply, LinearMap.smul_apply, hfix, signC_def,
    Equiv.Perm.sign_swap hij] at hm
  have : (2 : ℂ) • columnAlt t (Pi.single a (1 : ℂ)) = 0 := by
    rw [two_smul]; nth_rewrite 1 [hm]; simp
  exact (smul_eq_zero.1 this).resolve_left two_ne_zero

theorem h42_colAlt_poly {n : ℕ} {μ : YoungDiagram} (t : Tableau n μ) :
    columnAlt t (Pi.single (rowWord t) (1:ℂ)) = polytabloid t := by
  classical
  unfold columnAlt polytabloid
  rw [LinearMap.sum_apply]
  rfl

theorem h42_columnAlt_single {n : ℕ} {μ : YoungDiagram} (t : Tableau n μ)
    (g : Equiv.Perm (Fin n)) :
    columnAlt t (Pi.single (rowWord t ∘ g) 1) ∈
      Submodule.span ℂ {polytabloid t} := by
  classical
  by_cases hcol : ∃ i j, i ≠ j ∧ (t i).val.2 = (t j).val.2 ∧
      (rowWord t ∘ g) i = (rowWord t ∘ g) j
  · obtain ⟨i, j, hij, hc, ha⟩ := hcol
    rw [h42_collision t _ i j hij hc ha]; exact zero_mem _
  push Not at hcol
  let b := rowWord t ∘ g
  let F : Fin n → ℕ × ℕ := fun i => ((b i).val, (t i).val.2)
  have Finj : Function.Injective F := by
    intro i j hF
    by_contra hij
    simp only [F, Prod.mk.injEq] at hF
    exact hcol i j hij hF.2 (Fin.ext hF.1)
  let w : ℕ × ℕ → ℤ := fun p => 2 * ((μ.rowLen p.1 : ℤ) - p.2) - 1
  have hp : ∀ x ∈ μ.cells, 0 < w x := by
    rintro ⟨x1, x2⟩ hx
    have := YoungDiagram.mem_iff_lt_rowLen.1 ((YoungDiagram.mem_cells _).1 hx)
    simp only [w]; omega
  have hn : ∀ x ∉ μ.cells, w x < 0 := by
    rintro ⟨x1, x2⟩ hx
    have : ¬ x2 < μ.rowLen x1 := fun h =>
      hx ((YoungDiagram.mem_cells _).2 (YoungDiagram.mem_iff_lt_rowLen.2 h))
    simp only [w]; omega
  have hsumA : ∑ x ∈ Finset.univ.image F, w x = ∑ i, w (F i) :=
    Finset.sum_image (fun i _ j _ h => Finj h)
  have hsumB : ∑ x ∈ μ.cells, w x = ∑ i, w (t i).val := by
    rw [← Finset.sum_coe_sort μ.cells]
    exact (Equiv.sum_comp t (fun x => w x.val)).symm
  have e1 : ∑ i, (μ.rowLen (rowWord t (g i)).val : ℤ) = ∑ i, (μ.rowLen (rowWord t i).val : ℤ) :=
    Equiv.sum_comp g (fun i => (μ.rowLen (rowWord t i).val : ℤ))
  have hsum : ∑ i, w (F i) = ∑ i, w (t i).val := by
    have a1 : ∀ i, w (F i) = 2 * (μ.rowLen (rowWord t (g i)).val : ℤ) - (2 * ((t i).val.2 : ℤ) + 1) := by
      intro i; simp only [w, F, b, Function.comp_apply]; ring
    have a2 : ∀ i, w (t i).val = 2 * (μ.rowLen (rowWord t i).val : ℤ) - (2 * ((t i).val.2 : ℤ) + 1) := by
      intro i; simp only [w, rowWord]; ring
    simp_rw [a1, a2]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, e1]
  have heq := h42_finset_eq (Finset.univ.image F) μ.cells w hp hn (by rw [hsumA, hsumB, hsum])
  have hmem : ∀ i, F i ∈ μ.cells := fun i => heq ▸ Finset.mem_image_of_mem F (Finset.mem_univ i)
  let k : Fin n → Fin n := fun i => t.symm ⟨F i, hmem i⟩
  have kinj : Function.Injective k := by
    intro i j h
    apply Finj
    have := congrArg (fun x => (t x).val) h
    simpa [k] using this
  let h' := Equiv.ofBijective k (Finite.injective_iff_bijective.1 kinj)
  have hmemc : h' ∈ columnGroup t := by
    intro i; simp [h', k, F]
  have hrw : rowWord t ∘ (h' : Equiv.Perm (Fin n)) = b := by
    funext i; apply Fin.ext; simp [h', k, F, rowWord]
  have hb : Pi.single b (1:ℂ) = wordRep n _ h'⁻¹ (Pi.single (rowWord t) 1) := by
    rw [wordRep_single, inv_inv, hrw]
  change columnAlt t (Pi.single b 1) ∈ _
  rw [hb]
  have hm := congrArg (fun f => f (Pi.single (rowWord t) (1:ℂ)))
    (h42_columnAlt_mul (d := μ.colLen 0) t ⟨_, inv_mem hmemc⟩)
  simp only [Module.End.mul_apply, LinearMap.smul_apply] at hm
  rw [hm, h42_colAlt_poly]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

theorem h42_columnAlt_tabloid {n : ℕ} {μ : YoungDiagram} (t : Tableau n μ)
    {x : WordSpace n (μ.colLen 0)} (hx : x ∈ tabloidSub t) :
    columnAlt t x ∈ Submodule.span ℂ {polytabloid t} := by
  change x ∈ Submodule.span ℂ _ at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨g, rfl⟩ := hy
    dsimp only
    rw [wordRep_single]
    exact h42_columnAlt_single t _
  | zero => simp
  | add y z _ _ ihy ihz => rw [map_add]; exact Submodule.add_mem _ ihy ihz
  | smul c y _ ih => rw [map_smul]; exact Submodule.smul_mem _ c ih

theorem h42_poly_rw {n : ℕ} {μ : YoungDiagram} (t : Tableau n μ) :
    polytabloid t (rowWord t) = 1 := by
  classical
  unfold polytabloid
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (1 : columnGroup t)]
  · simp
  · intro g _ hg
    have key : rowWord t ∘ (g : Equiv.Perm (Fin n)) ≠ rowWord t := by
      intro h
      apply hg
      ext i : 2
      have h1 := congrFun h i
      have h2 := g.2 i
      have h3 : (t ((g : Equiv.Perm (Fin n)) i)).val = (t i).val := by
        simp only [rowWord, Function.comp_apply, Fin.mk.injEq] at h1
        exact Prod.ext h1 h2
      have := t.injective (Subtype.ext h3)
      simpa using this
    change _ * (Pi.single (rowWord t) (1:ℂ) : WordSpace n _) (rowWord t ∘ (g : Equiv.Perm (Fin n))) = 0
    rw [Pi.single_apply, if_neg key, mul_zero]
  · intro h; exact absurd (@Finset.mem_univ _ (Fintype.ofFinite _) _) h

theorem h42_dot_colAlt {n d : ℕ} {μ : YoungDiagram} (t : Tableau n μ) (u v : WordSpace n d) :
    dotProduct (columnAlt t u) v = dotProduct u (columnAlt t v) := by
  classical
  let _ := Fintype.ofFinite (columnGroup t)
  unfold columnAlt
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, sum_dotProduct, dotProduct_sum,
    smul_dotProduct, dotProduct_smul, wordPair_move]
  refine Fintype.sum_equiv (Equiv.inv _) _ _ (fun g => ?_)
  simp [signC_inv]

theorem h42_colAlt_mem {n d : ℕ} {μ : YoungDiagram} (t : Tableau n μ)
    (P : Subrepresentation (wordRep n d)) (u : WordSpace n d) (hu : u ∈ P.toSubmodule) :
    columnAlt t u ∈ P.toSubmodule := by
  classical
  let _ := Fintype.ofFinite (columnGroup t)
  unfold columnAlt
  rw [LinearMap.sum_apply]
  exact Submodule.sum_mem _ (fun g _ => Submodule.smul_mem _ _ (P.apply_mem_toSubmodule _ hu))

theorem solution (m : ℕ)
    (φ : (spechtRep (stairTableau m)).Equiv (signTwist (spechtRep (stairRowTableau m)))) :
    ∃ c : ℂ, c ≠ 0 ∧ (φ (rowAverage m)).val = c • polytabloid (stairRowTableau m) := by
  classical
  let _ := Fintype.ofFinite (columnGroup (stairRowTableau m))
  let R := stairRowTableau m
  let T := stairTableau m
  let p : Specht T := ⟨polytabloid T, mem_cyclic _ _⟩
  have hra : rowAverage m = ∑ g : columnGroup R, spechtRep T g.val p := rfl
  have hφg : ∀ g, φ (spechtRep T g p) = signC g • spechtRep R g (φ p) :=
    fun g => Representation.IntertwiningMap.isIntertwining _ _ φ.toIntertwiningMap g p
  have hval : (φ (rowAverage m)).val = columnAlt R (φ p).val := by
    rw [hra]
    rw [map_sum]
    simp only [hφg]
    rw [Submodule.coe_sum]
    unfold columnAlt
    rw [LinearMap.sum_apply]
    rfl
  have hStab : ∀ x ∈ (spechtSub R).toSubmodule, x ∈ (tabloidSub R).toSubmodule := by
    have hp : polytabloid R ∈ (tabloidSub R).toSubmodule := by
      rw [← h42_colAlt_poly]
      exact h42_colAlt_mem R _ _ (mem_cyclic _ _)
    have := (cyclic_le _ _ (tabloidSub R)).2 hp
    exact fun x hx => this hx
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (h42_columnAlt_tabloid R (hStab _ (φ p).2))
  refine ⟨c, ?_, by rw [hval, ← hc]⟩
  rintro rfl
  have h0 : φ (rowAverage m) = 0 := Subtype.ext (by rw [hval, ← hc, zero_smul]; rfl)
  have h1 : rowAverage m = 0 := EquivLike.injective φ (h0.trans (map_zero φ).symm)
  have h2 := congrArg (fun z : Specht T => z.val (rowWord T)) h1
  have hcoef : (rowAverage m).val (rowWord T) = (Fintype.card (columnGroup R) : ℂ) := by
    rw [hra]
    rw [Submodule.coe_sum, Finset.sum_apply]
    have : ∀ g : columnGroup R, (spechtRep T g.val p).val (rowWord T) = 1 := by
      intro g
      change polytabloid T (rowWord T ∘ g.val) = 1
      have e : rowWord T ∘ g.val = rowWord T := by
        funext i; apply Fin.ext
        have := g.2 i
        simpa [R, T, stairRowTableau, staircaseSwap, rowWord] using this
      rw [e, h42_poly_rw]
    simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  change (rowAverage m).val (rowWord T) = 0 at h2
  rw [hcoef] at h2
  simp at h2

