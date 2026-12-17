-- Prove2me | solution 1 for Sublemma.MO.mo_117659
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T01:39:22.346556+00:00
-- url     : https://prove2.me/submissions/081bd668-2ab1-4c7f-be95-f5a13ae77fa3

import Mathlib
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Euclidean.Circumcenter
import Definitions.hex_8e.hex_2c.Def_Sublemma_Rem_mo_117659

set_option autoImplicit false

open Problem

/-
# A conjecture on Mobius transformation

We resolve MathOverflow question 117659, posed by `woodbass` on December 30, 2012
(https://mathoverflow.net/questions/117659): for every integer `n > 1`, every mapping
`f : S^n -> S^n` (with no continuity, injectivity, or surjectivity hypothesis) that carries
every round circle into some round circle and whose range contains `n + 3` distinct points with
no `n + 2` contained in a single round `(n - 1)`-sphere belongs to the full Mobius group of
`S^n`.

More generally, we establish the arbitrary-codimension classification
`weakly_circle_preserving_into_sphere` for maps `f : S^n -> S^N` (`1 < n <= N`), combining:

1. An unconditional inductive two-sphere selection theorem (`exists_twoSphere_circularGP`)
   extracting a round `2`-sphere in `S^n` whose image contains `5` distinct points with no `4`
   concyclic, which also yields the sphere-coloring theorem
   `no_sphere_coloring_without_rich_hypersphere` for all `n > 1`.
2. A self-contained proof of the five-coloring theorem on `S^2` (`no_five_coloring_twoSphere`),
   the global six-point theorem (`weakly_circle_preserving_six_point`) via a Baire-category
   two-dense-colors argument, Miquel's pivot theorem, and real valuation rings, and the
   resulting five-point theorem (`weakly_circle_preserving_twoSphere`).
3. Inductive higher-dimensional lifting from `2`-spheres to `S^n`
   (`weakly_circle_preserving_into_sphere` and `mathoverflow_117659`), together with the
   weakly hypersphere-preserving corollary (`weakly_hypersphere_preserving_isMobius`) and dual
   sharpness constructions (`sharpness_n_plus_two` and `sharpness_cospherical_subfamily`).
-/

namespace Mathoverflow117659

/-- The unit sphere `S^n` in Euclidean `(n + 1)`-space. -/
abbrev Sph (n : ℕ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

/-- `C` is a round sphere in `S^n` cut out by an affine subspace of dimension `d`
(`d = 2` gives round circles, `d = 3` gives round `2`-spheres, and `d = n` gives round
`(n - 1)`-spheres). -/
def IsRoundSphere (n d : ℕ) (C : Set (EuclideanSpace ℝ (Fin (n + 1)))) : Prop :=
  ∃ P : AffineSubspace ℝ (EuclideanSpace ℝ (Fin (n + 1))),
    Module.finrank ℝ P.direction = d ∧
      C = (P : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩ Sph n ∧ C.Nontrivial

/-- Generators of the full Mobius group of `S^n`: restrictions of linear isometries of
Euclidean `(n + 1)`-space and of inversions in spheres orthogonal to `S^n`. -/
def MobiusGen (n : ℕ) : Set (Function.End (Sph n)) :=
  {g | (∃ A : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)),
          ∀ x : Sph n, ((g x : Sph n) : EuclideanSpace ℝ (Fin (n + 1))) = A x) ∨
       (∃ c : EuclideanSpace ℝ (Fin (n + 1)), 1 < ‖c‖ ∧
          ∀ x : Sph n, ((g x : Sph n) : EuclideanSpace ℝ (Fin (n + 1))) =
            c + ((‖c‖ ^ 2 - 1) / ‖(x : EuclideanSpace ℝ (Fin (n + 1))) - c‖ ^ 2) •
              ((x : EuclideanSpace ℝ (Fin (n + 1))) - c))}

/-- `f` belongs to the full Mobius group of `S^n` (including orientation-reversing maps). -/
def IsMobius (n : ℕ) (f : Sph n → Sph n) : Prop :=
  (f : Function.End (Sph n)) ∈ Submonoid.closure (MobiusGen n)

/-- `f : S^n -> S^N` is weakly circle-preserving: every round circle of `S^n` is mapped into
some round circle of `S^N`. -/
def IsWeaklyCirclePreserving (n N : ℕ) (f : Sph n → Sph N) : Prop :=
  ∀ C : Set (EuclideanSpace ℝ (Fin (n + 1))), IsRoundSphere n 2 C →
    ∃ C' : Set (EuclideanSpace ℝ (Fin (N + 1))), IsRoundSphere N 2 C' ∧
      ∀ x : Sph n, (x : EuclideanSpace ℝ (Fin (n + 1))) ∈ C →
        ((f x : Sph N) : EuclideanSpace ℝ (Fin (N + 1))) ∈ C'

/-- `f : S^n -> S^n` is weakly hypersphere-preserving: every round `(n - 1)`-sphere of `S^n`
is mapped into some round `(n - 1)`-sphere of `S^n`. -/
def IsWeaklyHyperspherePreserving (n : ℕ) (f : Sph n → Sph n) : Prop :=
  ∀ T : Set (EuclideanSpace ℝ (Fin (n + 1))), IsRoundSphere n n T →
    ∃ T' : Set (EuclideanSpace ℝ (Fin (n + 1))), IsRoundSphere n n T' ∧
      ∀ x : Sph n, (x : EuclideanSpace ℝ (Fin (n + 1))) ∈ T →
        ((f x : Sph n) : EuclideanSpace ℝ (Fin (n + 1))) ∈ T'

/-- The range of `f : S^n -> S^N` contains `n + 3` distinct points of which no `n + 2` lie in
a single round `(n - 1)`-sphere of `S^N`. -/
def HasGeneralPositionRange (n N : ℕ) (f : Sph n → Sph N) : Prop :=
  ∃ p : Fin (n + 3) → Sph N, Function.Injective p ∧ (∀ i, p i ∈ Set.range f) ∧
    ∀ i : Fin (n + 3), ¬ ∃ T : Set (EuclideanSpace ℝ (Fin (N + 1))), IsRoundSphere N n T ∧
      ∀ j : Fin (n + 3), j ≠ i → ((p j : Sph N) : EuclideanSpace ℝ (Fin (N + 1))) ∈ T

/-- `f : S^n -> S^N` is a Mobius embedding: a linear isometric inclusion of `S^n` into `S^N`
followed by a Mobius transformation of `S^N`. -/
def IsMobiusEmbedding (n N : ℕ) (f : Sph n → Sph N) : Prop :=
  ∃ (A : EuclideanSpace ℝ (Fin (n + 1)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (N + 1)))
    (M : Sph N → Sph N),
    IsMobius N M ∧
      ∀ (x : Sph n) (y : Sph N),
        (y : EuclideanSpace ℝ (Fin (N + 1))) = A (x : Sph n) → f x = M y

private abbrev Euc (m : ℕ) : Type := EuclideanSpace ℝ (Fin m)

private lemma mem_sph_iff {n : ℕ} {x : Euc (n + 1)} : x ∈ Sph n ↔ ‖x‖ = 1 :=
  mem_sphere_zero_iff_norm

private lemma sph_norm {n : ℕ} (x : Sph n) : ‖(x : Euc (n + 1))‖ = 1 :=
  mem_sphere_zero_iff_norm.mp x.2

private lemma sph_norm_sq {n : ℕ} (x : Sph n) : ‖(x : Euc (n + 1))‖ ^ 2 = 1 := by
  rw [sph_norm, one_pow]

private lemma sph_inner_self {n : ℕ} {x : Euc (n + 1)} (hx : x ∈ Sph n) :
    inner ℝ x x = (1 : ℝ) := by
  rw [real_inner_self_eq_norm_sq, mem_sph_iff.mp hx, one_pow]

private lemma line_inter_sph_eq {n : ℕ} {x y z : Euc (n + 1)}
    (hx : x ∈ Sph n) (hy : y ∈ Sph n) (hz : z ∈ Sph n) {t : ℝ}
    (hzxy : z = x + t • (y - x)) : z = x ∨ z = y := by
  by_cases hxy : y = x
  · left
    rw [hzxy, hxy, sub_self, smul_zero, add_zero]
  · have hns : 0 < ‖y - x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))
    have h1 : ‖x + (1 : ℝ) • (y - x)‖ ^ 2 = 1 := by
      rw [one_smul, add_sub_cancel, mem_sph_iff.mp hy, one_pow]
    have ht : ‖x + t • (y - x)‖ ^ 2 = 1 := by
      rw [← hzxy, mem_sph_iff.mp hz, one_pow]
    have hexp : ∀ s : ℝ, ‖x + s • (y - x)‖ ^ 2 =
        1 + 2 * s * inner ℝ x (y - x) + s ^ 2 * ‖y - x‖ ^ 2 := by
      intro s
      rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        inner_smul_right, mem_sph_iff.mp hx, one_pow]
      ring
    rw [hexp 1] at h1; rw [hexp t] at ht
    have hix : 2 * inner ℝ x (y - x) = -‖y - x‖ ^ 2 := by linarith only [h1]
    have hfac : t * (t - 1) * ‖y - x‖ ^ 2 = 0 := by
      have htx : 2 * t * inner ℝ x (y - x) = t * (2 * inner ℝ x (y - x)) := by ring
      rw [htx, hix] at ht; linarith only [ht]
    rcases mul_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right (ne_of_gt hns)) with rfl | ht1
    · left
      rw [hzxy, zero_smul, add_zero]
    · right
      have ht1' : t = 1 := sub_eq_zero.mp ht1
      rw [hzxy, ht1', one_smul, add_sub_cancel]

private lemma sph_collinear_nontrivial {n : ℕ} {x y z : Euc (n + 1)}
    (hx : x ∈ Sph n) (hy : y ∈ Sph n) (hz : z ∈ Sph n)
    (hcol : Collinear ℝ ({x, y, z} : Set (Euc (n + 1)))) :
    x = y ∨ x = z ∨ y = z := by
  by_cases hxy : x = y
  · exact Or.inl hxy
  · right
    have hzmem : z ∈ affineSpan ℝ ({x, y} : Set (Euc (n + 1))) :=
      hcol.mem_affineSpan_of_mem_of_ne (by simp only [Set.mem_insert_iff, true_or])
        (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true])
        (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_true]) hxy
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hzmem; rcases hzmem with ⟨t, rfl⟩
    exact (line_inter_sph_eq hx hy hz
      (by rw [AffineMap.lineMap_apply_module']; exact add_comm _ x)).imp Eq.symm Eq.symm

private lemma finrank_le_one_inter_sph_subsingleton {n : ℕ}
    {P : AffineSubspace ℝ (Euc (n + 1))} (hd : Module.finrank ℝ P.direction ≤ 1)
    {x y z : Euc (n + 1)} (hx : x ∈ (P : Set (Euc (n + 1))) ∩ Sph n)
    (hy : y ∈ (P : Set (Euc (n + 1))) ∩ Sph n)
    (hz : z ∈ (P : Set (Euc (n + 1))) ∩ Sph n) :
    x = y ∨ x = z ∨ y = z := by
  refine sph_collinear_nontrivial hx.2 hy.2 hz.2 ?_
  rw [collinear_iff_finrank_le_one]
  have hsub : (affineSpan ℝ ({x, y, z} : Set (Euc (n + 1)))).direction ≤ P.direction :=
    AffineSubspace.direction_le (affineSpan_le.mpr (by
      intro w hw; rcases hw with rfl | rfl | rfl
      · exact hx.1
      · exact hy.1
      · exact hz.1))
  rw [← direction_affineSpan]; exact (Submodule.finrank_mono hsub).trans hd

private lemma isRoundSphere_finrank_pos {n d : ℕ} {C : Set (Euc (n + 1))}
    (hC : IsRoundSphere n d C) : 0 < d := by
  rcases hC with ⟨P, rfl, rfl, ⟨x, hx, y, hy, hxy⟩⟩; by_contra h0
  have hd0 : Module.finrank ℝ P.direction = 0 := by clear * - h0; omega
  have hbot : P.direction = ⊥ := Submodule.finrank_eq_zero.mp hd0
  have hsub : y -ᵥ x ∈ P.direction := AffineSubspace.vsub_mem_direction hy.1 hx.1
  rw [hbot, Submodule.mem_bot, vsub_eq_zero_iff_eq] at hsub; exact hxy hsub.symm

private lemma isRoundSphere_of_mem_pair {n d : ℕ} (P : AffineSubspace ℝ (Euc (n + 1)))
    (hd : Module.finrank ℝ P.direction = d) {x y : Euc (n + 1)}
    (hxP : x ∈ P) (hyP : y ∈ P) (hxS : x ∈ Sph n) (hyS : y ∈ Sph n) (hxy : x ≠ y) :
    IsRoundSphere n d ((P : Set (Euc (n + 1))) ∩ Sph n) :=
  ⟨P, hd, rfl, ⟨x, ⟨hxP, hxS⟩, y, ⟨hyP, hyS⟩, hxy⟩⟩

private lemma exists_affineSubspace_of_le {m d : ℕ} (P : AffineSubspace ℝ (Euc m))
    (hP : (P : Set (Euc m)).Nonempty) (hd : Module.finrank ℝ P.direction ≤ d) (hdm : d ≤ m) :
    ∃ Q : AffineSubspace ℝ (Euc m), P ≤ Q ∧ Module.finrank ℝ Q.direction = d := by
  rcases hP with ⟨p₀, hp₀⟩
  have hdir : ∃ W : Submodule ℝ (Euc m), P.direction ≤ W ∧ Module.finrank ℝ W = d := by
    have hk : d - Module.finrank ℝ P.direction ≤ m - Module.finrank ℝ P.direction := by
      clear * - hd hdm; omega
    have hrec : ∀ k : ℕ, ∀ V : Submodule ℝ (Euc m), Module.finrank ℝ V + k ≤ m →
        ∃ W : Submodule ℝ (Euc m), V ≤ W ∧ Module.finrank ℝ W = Module.finrank ℝ V + k := by
      intro k
      induction k with
      | zero => exact fun V _ => ⟨V, le_rfl, rfl⟩
      | succ k ih =>
        intro V hVk
        have hlt : Module.finrank ℝ V < Module.finrank ℝ (Euc m) := by
          rw [finrank_euclideanSpace_fin]
          clear * - hVk; omega
        have hne : V ≠ ⊤ := by
          intro htop; rw [htop, finrank_top] at hlt; exact lt_irrefl _ hlt
        obtain ⟨v, hv⟩ : ∃ v : Euc m, v ∉ V := by
          by_contra hall; apply hne; rw [eq_top_iff]; intro x _; by_contra hx; exact hall ⟨x, hx⟩
        let V' : Submodule ℝ (Euc m) := V ⊔ Submodule.span ℝ {v}
        have hfv : Module.finrank ℝ V' = Module.finrank ℝ V + 1 := by
          have hdisj : Disjoint V (Submodule.span ℝ {v}) := by
            rw [Submodule.disjoint_def]; intro x hxV hxv; rw [Submodule.mem_span_singleton] at hxv
            rcases hxv with ⟨r, rfl⟩
            by_cases hr : r = 0
            · rw [hr, zero_smul]
            · exact False.elim (hv ((Submodule.smul_mem_iff V hr).mp hxV))
          have hv0 : v ≠ 0 := fun h => hv (h ▸ V.zero_mem)
          have hsup := Submodule.finrank_sup_add_finrank_inf_eq V (Submodule.span ℝ {v})
          rw [hdisj.eq_bot, finrank_bot ℝ (Euc m), add_zero, finrank_span_singleton hv0] at hsup
          exact hsup
        obtain ⟨W, hVW, hfW⟩ := ih V' (by rw [hfv]; clear * - hVk; omega)
        exact ⟨W, le_sup_left.trans hVW, by rw [hfW, hfv]; ring⟩
    obtain ⟨W, hPW, hfW⟩ := hrec (d - Module.finrank ℝ P.direction) P.direction
      (by clear * - hd hdm hk; omega)
    exact ⟨W, hPW, by clear * - hfW hd; omega⟩
  rcases hdir with ⟨W, hPW, hfW⟩
  let Q : AffineSubspace ℝ (Euc m) := AffineSubspace.mk' p₀ W
  refine ⟨Q, ?_, ?_⟩
  · intro x hx
    rw [AffineSubspace.mem_mk']; exact hPW (AffineSubspace.vsub_mem_direction hx hp₀)
  · rw [AffineSubspace.direction_mk']
    exact hfW

private lemma finrank_triple_direction_le {m : ℕ} (a b c : Euc m) :
    Module.finrank ℝ (affineSpan ℝ ({a, b, c} : Set (Euc m))).direction ≤ 2 := by
  rw [direction_affineSpan]
  calc Module.finrank ℝ (vectorSpan ℝ ({a, b, c} : Set (Euc m)))
      ≤ Module.finrank ℝ (Submodule.span ℝ ({b -ᵥ a, c -ᵥ a} : Set (Euc m))) :=
        Submodule.finrank_mono (by
          rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨x, hx, y, hy, rfl⟩
          dsimp only
          have hmem : ∀ z ∈ ({a, b, c} : Set (Euc m)),
              z -ᵥ a ∈ Submodule.span ℝ ({b -ᵥ a, c -ᵥ a} : Set (Euc m)) := by
            intro z hz; rcases hz with rfl | rfl | rfl
            · rw [vsub_self]
              exact Submodule.zero_mem _
            · exact Submodule.subset_span (by simp only [Set.mem_insert_iff, true_or])
            · exact Submodule.subset_span
                (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_true])
          rw [← vsub_sub_vsub_cancel_right x y a]
          exact Submodule.sub_mem _ (hmem x hx) (hmem y hy))
    _ ≤ 2 := by
        classical
        have h1 : ({b -ᵥ a, c -ᵥ a} : Finset (Euc m)).card ≤ 2 :=
          (Finset.card_insert_le _ _).trans (by simp only [Finset.card_singleton, le_refl])
        exact (finrank_span_le_card ({b -ᵥ a, c -ᵥ a} : Set (Euc m))).trans
          (by simpa only [Set.toFinset_insert, Set.toFinset_singleton] using h1)

private lemma exists_roundCircle_of_triple {n : ℕ} (hn : 1 ≤ n) {u v w : Euc (n + 1)}
    (hu : u ∈ Sph n) (hv : v ∈ Sph n) (huv : u ≠ v) (hw : w ∈ Sph n) :
    ∃ C : Set (Euc (n + 1)), IsRoundSphere n 2 C ∧ u ∈ C ∧ v ∈ C ∧ w ∈ C := by
  obtain ⟨Q, hPQ, hfQ⟩ := exists_affineSubspace_of_le (affineSpan ℝ ({u, v, w} : Set (Euc (n + 1))))
    ⟨u, subset_affineSpan ℝ _ (by simp only [Set.mem_insert_iff, true_or])⟩
    (finrank_triple_direction_le u v w) (by clear * - hn; omega)
  have huQ : u ∈ Q := hPQ (subset_affineSpan ℝ _ (by simp only [Set.mem_insert_iff, true_or]))
  have hvQ : v ∈ Q := hPQ (subset_affineSpan ℝ _
    (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true]))
  have hwQ : w ∈ Q := hPQ (subset_affineSpan ℝ _
    (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_true]))
  exact ⟨(Q : Set (Euc (n + 1))) ∩ Sph n,
    isRoundSphere_of_mem_pair Q hfQ huQ hvQ hu hv huv, ⟨huQ, hu⟩, ⟨hvQ, hv⟩, ⟨hwQ, hw⟩⟩

private lemma sph_neg_ne {n : ℕ} {x : Euc (n + 1)} (hx : x ∈ Sph n) : -x ≠ x := by
  intro heq
  have h0 : x = 0 := by
    ext i
    have hi := congr_arg (fun w : Euc (n + 1) => w i) heq
    simp only [PiLp.neg_apply] at hi; change x i = 0; linarith only [hi]
  have hn1 := mem_sph_iff.mp hx
  rw [h0, norm_zero] at hn1; linarith only [hn1]

private lemma exists_roundCircle_superset {n : ℕ} (hn : 1 ≤ n)
    {S : Set (Euc (n + 1))} (hS : S ⊆ Sph n)
    (hcard : ∃ a b c : Euc (n + 1), S ⊆ {a, b, c}) :
    ∃ C : Set (Euc (n + 1)), IsRoundSphere n 2 C ∧ S ⊆ C := by
  rcases hcard with ⟨a, b, c, hsub⟩
  by_cases hne : S.Nonempty
  · rcases hne with ⟨u, hu⟩
    have huS : u ∈ Sph n := hS hu
    by_cases h2 : ∃ v ∈ S, v ≠ u
    · rcases h2 with ⟨v, hv, hvu⟩
      have hvS : v ∈ Sph n := hS hv
      by_cases h3 : ∃ w ∈ S, w ≠ u ∧ w ≠ v
      · rcases h3 with ⟨w, hw, hwu, hwv⟩
        obtain ⟨C, hC, huC, hvC, hwC⟩ := exists_roundCircle_of_triple hn huS hvS hvu.symm (hS hw)
        refine ⟨C, hC, fun z hz => ?_⟩
        have hzu : z = u ∨ z = v ∨ z = w := by
          have h4 : u ∈ ({a, b, c} : Set (Euc (n + 1))) := hsub hu
          have h5 : v ∈ ({a, b, c} : Set (Euc (n + 1))) := hsub hv
          have h6 : w ∈ ({a, b, c} : Set (Euc (n + 1))) := hsub hw
          have h7 : z ∈ ({a, b, c} : Set (Euc (n + 1))) := hsub hz
          rcases h4 with rfl | rfl | rfl <;> rcases h5 with rfl | rfl | rfl <;>
            rcases h6 with rfl | rfl | rfl <;> rcases h7 with rfl | rfl | rfl <;> tauto
        rcases hzu with rfl | rfl | rfl
        · exact huC
        · exact hvC
        · exact hwC
      · obtain ⟨C, hC, huC, hvC, _⟩ :=
          exists_roundCircle_of_triple hn huS hvS hvu.symm huS
        refine ⟨C, hC, fun z hz => ?_⟩
        by_cases hzu : z = u
        · exact hzu ▸ huC
        · by_cases hzv : z = v
          · exact hzv ▸ hvC
          · exact False.elim (h3 ⟨z, hz, hzu, hzv⟩)
    · have hnuS : -u ∈ Sph n := by rw [mem_sph_iff, norm_neg, mem_sph_iff.mp huS]
      obtain ⟨C, hC, huC, _, _⟩ :=
        exists_roundCircle_of_triple hn huS hnuS (sph_neg_ne huS).symm huS
      refine ⟨C, hC, fun z hz => ?_⟩
      have hzu : z = u := by
        by_contra hzn; exact h2 ⟨z, hz, hzn⟩
      exact hzu ▸ huC
  · let e₀ : Euc (n + 1) := EuclideanSpace.single 0 1
    have he₀ : e₀ ∈ Sph n := by
      rw [mem_sph_iff, PiLp.norm_single, norm_one]
    have hne₀ : -e₀ ∈ Sph n := by rw [mem_sph_iff, norm_neg, mem_sph_iff.mp he₀]
    obtain ⟨C, hC, _, _, _⟩ := exists_roundCircle_of_triple hn he₀ hne₀ (sph_neg_ne he₀).symm he₀
    rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact ⟨C, hC, Set.empty_subset _⟩

private lemma unique_roundCircle_of_three {n : ℕ} {C₁ C₂ : Set (Euc (n + 1))}
    (hC₁ : IsRoundSphere n 2 C₁) (hC₂ : IsRoundSphere n 2 C₂)
    {a b c : Euc (n + 1)} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha₁ : a ∈ C₁) (hb₁ : b ∈ C₁) (hc₁ : c ∈ C₁)
    (ha₂ : a ∈ C₂) (hb₂ : b ∈ C₂) (hc₂ : c ∈ C₂) : C₁ = C₂ := by
  rcases hC₁ with ⟨P₁, hd₁, rfl, _⟩; rcases hC₂ with ⟨P₂, hd₂, rfl, _⟩
  suffices hP : P₁ = P₂ by rw [hP]
  have hle : P₁ ⊓ P₂ ≤ P₁ := inf_le_left
  by_contra hne
  have hlt : P₁ ⊓ P₂ < P₁ := lt_of_le_of_ne hle (fun heq => by
    have h12 : P₁ ≤ P₂ := heq ▸ inf_le_right
    have hdir : P₁.direction = P₂.direction :=
      Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le h12) (hd₁.trans hd₂.symm)
    exact hne (AffineSubspace.ext_of_direction_eq hdir ⟨a, ha₁.1, ha₂.1⟩))
  have haI : a ∈ P₁ ⊓ P₂ := ⟨ha₁.1, ha₂.1⟩
  have hdir_lt : (P₁ ⊓ P₂).direction < P₁.direction := by
    refine lt_of_le_of_ne (AffineSubspace.direction_le hle) (fun hdeq => ?_)
    exact hlt.ne (AffineSubspace.ext_of_direction_eq hdeq ⟨a, haI, ha₁.1⟩)
  have hfr : Module.finrank ℝ (P₁ ⊓ P₂).direction ≤ 1 := by
    have := Submodule.finrank_lt_finrank_of_lt hdir_lt
    clear * - this hd₁; omega
  rcases finrank_le_one_inter_sph_subsingleton hfr
    ⟨haI, ha₁.2⟩ ⟨⟨hb₁.1, hb₂.1⟩, hb₁.2⟩ ⟨⟨hc₁.1, hc₂.1⟩, hc₁.2⟩ with h | h | h
  · exact hab h
  · exact hac h
  · exact hbc h

private noncomputable def orthInvFun {n : ℕ} (c x : Euc (n + 1)) : Euc (n + 1) :=
  c + ((‖c‖ ^ 2 - 1) / ‖x - c‖ ^ 2) • (x - c)

private lemma orthInv_sub_ne_zero {n : ℕ} {c x : Euc (n + 1)} (hc : 1 < ‖c‖)
    (hx : x ∈ Sph n) : x - c ≠ 0 := by
  intro h
  have hxc : x = c := sub_eq_zero.mp h
  rw [← hxc, mem_sph_iff.mp hx] at hc; exact lt_irrefl _ hc

private lemma orthInvFun_mem_sph {n : ℕ} {c x : Euc (n + 1)} (hc : 1 < ‖c‖)
    (hx : x ∈ Sph n) : orthInvFun c x ∈ Sph n := by
  have hne : x - c ≠ 0 := orthInv_sub_ne_zero hc hx
  have hns : 0 < ‖x - c‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hns_ne : ‖x - c‖ ^ 2 ≠ 0 := ne_of_gt hns
  have hxc : ‖x - c‖ ^ 2 = 1 - 2 * inner ℝ x c + ‖c‖ ^ 2 := by
    rw [norm_sub_sq_real, mem_sph_iff.mp hx, one_pow]
  have hci : inner ℝ c (x - c) = inner ℝ x c - ‖c‖ ^ 2 := by
    rw [inner_sub_right, real_inner_comm c x, real_inner_self_eq_norm_sq]
  let t : ℝ := (‖c‖ ^ 2 - 1) / ‖x - c‖ ^ 2
  have hsq : ‖orthInvFun c x‖ ^ 2 = 1 := by
    change ‖c + t • (x - c)‖ ^ 2 = 1
    rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hci]
    have ht : t * ‖x - c‖ ^ 2 = ‖c‖ ^ 2 - 1 := div_mul_cancel₀ _ hns_ne
    calc ‖c‖ ^ 2 + 2 * (t * (inner ℝ x c - ‖c‖ ^ 2)) + t ^ 2 * ‖x - c‖ ^ 2
        = ‖c‖ ^ 2 + t * (2 * (inner ℝ x c - ‖c‖ ^ 2) + t * ‖x - c‖ ^ 2) := by ring
      _ = ‖c‖ ^ 2 + t * (2 * (inner ℝ x c - ‖c‖ ^ 2) + (‖c‖ ^ 2 - 1)) := by rw [ht]
      _ = ‖c‖ ^ 2 - t * ‖x - c‖ ^ 2 := by
          have : 2 * (inner ℝ x c - ‖c‖ ^ 2) + (‖c‖ ^ 2 - 1) = -‖x - c‖ ^ 2 := by
            linarith only [hxc]
          rw [this]; ring
      _ = 1 := by linarith only [ht]
  rw [mem_sph_iff]; nlinarith only [hsq, norm_nonneg (orthInvFun c x)]

private lemma orthInvFun_invol {n : ℕ} {c x : Euc (n + 1)} (hc : 1 < ‖c‖)
    (hx : x ∈ Sph n) : orthInvFun c (orthInvFun c x) = x := by
  have hns : 0 < ‖x - c‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (orthInv_sub_ne_zero hc hx))
  have hc2 : 0 < ‖c‖ ^ 2 - 1 := by nlinarith only [hc]
  set t : ℝ := (‖c‖ ^ 2 - 1) / ‖x - c‖ ^ 2
  have ht_pos : 0 < t := div_pos hc2 hns
  have hsub : orthInvFun c x - c = t • (x - c) := add_sub_cancel_left c _
  have hnorm2 : ‖orthInvFun c x - c‖ ^ 2 = t ^ 2 * ‖x - c‖ ^ 2 := by
    rw [hsub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  dsimp only [orthInvFun]
  change c + ((‖c‖ ^ 2 - 1) / ‖orthInvFun c x - c‖ ^ 2) • (orthInvFun c x - c) = x
  rw [hnorm2, hsub, smul_smul]
  have hcoeff : (‖c‖ ^ 2 - 1) / (t ^ 2 * ‖x - c‖ ^ 2) * t = 1 := by
    have ht_mul : t * ‖x - c‖ ^ 2 = ‖c‖ ^ 2 - 1 := div_mul_cancel₀ _ (ne_of_gt hns)
    have hden : t ^ 2 * ‖x - c‖ ^ 2 = t * (‖c‖ ^ 2 - 1) := by
      calc t ^ 2 * ‖x - c‖ ^ 2 = t * (t * ‖x - c‖ ^ 2) := by ring
        _ = t * (‖c‖ ^ 2 - 1) := by rw [ht_mul]
    rw [hden]
    have ht_ne : t ≠ 0 := ne_of_gt ht_pos
    have hc_ne : ‖c‖ ^ 2 - 1 ≠ 0 := ne_of_gt hc2
    field_simp
  rw [hcoeff, one_smul, add_sub_cancel]

private noncomputable def linIsoSph {n : ℕ} (A : Euc (n + 1) ≃ₗᵢ[ℝ] Euc (n + 1))
    (x : Sph n) : Sph n :=
  ⟨A x, by rw [mem_sph_iff, A.norm_map, sph_norm]⟩

private noncomputable def orthInvSph {n : ℕ} (c : Euc (n + 1)) (hc : 1 < ‖c‖)
    (x : Sph n) : Sph n :=
  ⟨orthInvFun c x, orthInvFun_mem_sph hc x.2⟩

private lemma isMobius_id (n : ℕ) : IsMobius n id :=
  Submonoid.one_mem (Submonoid.closure (MobiusGen n))

private lemma isMobius_comp {n : ℕ} {f g : Sph n → Sph n}
    (hf : IsMobius n f) (hg : IsMobius n g) : IsMobius n (f ∘ g) :=
  Submonoid.mul_mem (Submonoid.closure (MobiusGen n)) hf hg

private lemma isMobius_linIso {n : ℕ} (A : Euc (n + 1) ≃ₗᵢ[ℝ] Euc (n + 1)) :
    IsMobius n (linIsoSph A) :=
  Submonoid.subset_closure (Or.inl ⟨A, fun _ => rfl⟩)

private lemma isMobius_orthInv {n : ℕ} {c : Euc (n + 1)} (hc : 1 < ‖c‖) :
    IsMobius n (orthInvSph c hc) :=
  Submonoid.subset_closure (Or.inr ⟨c, hc, fun _ => rfl⟩)

private lemma isMobius_congr {n : ℕ} {f g : Sph n → Sph n} (hf : IsMobius n f)
    (hfg : ∀ x, f x = g x) : IsMobius n g := by
  have heq : g = f := funext fun x => (hfg x).symm
  exact heq ▸ hf

private lemma isMobius_inv {n : ℕ} {f : Sph n → Sph n} (hf : IsMobius n f) :
    ∃ g : Sph n → Sph n, IsMobius n g ∧ Function.LeftInverse g f ∧ Function.RightInverse g f := by
  refine Submonoid.closure_induction (motive := fun (h : Function.End (Sph n)) _ =>
      ∃ g : Sph n → Sph n, IsMobius n g ∧ Function.LeftInverse g h ∧ Function.RightInverse g h)
    ?_ ?_ ?_ hf
  · intro h hh
    rcases hh with ⟨A, hA⟩ | ⟨c, hc, hch⟩
    · refine ⟨linIsoSph A.symm, isMobius_linIso A.symm, fun x => ?_, fun x => ?_⟩
      · apply Subtype.ext
        change A.symm (h x : Euc (n + 1)) = x; rw [hA x, A.symm_apply_apply]
      · apply Subtype.ext
        rw [hA, show ((linIsoSph A.symm x : Sph n) : Euc (n + 1)) = A.symm x from rfl,
          A.apply_symm_apply]
    · refine ⟨orthInvSph c hc, isMobius_orthInv hc, fun x => ?_, fun x => ?_⟩
      · apply Subtype.ext
        change orthInvFun c (h x : Euc (n + 1)) = x; rw [hch x]; exact orthInvFun_invol hc x.2
      · apply Subtype.ext
        rw [hch]; exact orthInvFun_invol hc x.2
  · exact ⟨id, isMobius_id n, fun _ => rfl, fun _ => rfl⟩
  · rintro f₁ f₂ _ _ ⟨g₁, hg₁, hl₁, hr₁⟩ ⟨g₂, hg₂, hl₂, hr₂⟩
    exact ⟨g₂ ∘ g₁, isMobius_comp hg₂ hg₁, fun x => by
      change g₂ (g₁ (f₁ (f₂ x))) = x
      rw [hl₁, hl₂], fun x => by
      change f₁ (f₂ (g₂ (g₁ x))) = x
      rw [hr₂, hr₁]⟩

private lemma isMobius_bijective {n : ℕ} {f : Sph n → Sph n} (hf : IsMobius n f) :
    Function.Bijective f := by
  rcases isMobius_inv hf with ⟨g, _, hl, hr⟩; exact ⟨hl.injective, hr.surjective⟩

private lemma orthInv_hyperplane_iff {n : ℕ} {c u y : Euc (n + 1)} {r : ℝ}
    (hc : 1 < ‖c‖) (hy : y ∈ Sph n) :
    inner ℝ (orthInvFun c y) u = r ↔
      inner ℝ y ((‖c‖ ^ 2 - 1) • u - (2 * (inner ℝ c u - r)) • c) =
        r * (‖c‖ ^ 2 + 1) - 2 * inner ℝ c u := by
  have hns : 0 < ‖y - c‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (orthInv_sub_ne_zero hc hy))
  have hns_ne : ‖y - c‖ ^ 2 ≠ 0 := ne_of_gt hns
  have hyc : ‖y - c‖ ^ 2 = ‖c‖ ^ 2 + 1 - 2 * inner ℝ y c := by
    rw [norm_sub_sq_real, mem_sph_iff.mp hy, one_pow]; ring
  dsimp only [orthInvFun]
  rw [inner_add_left, inner_smul_left, inner_sub_left, inner_sub_right,
    inner_smul_right, inner_smul_right, starRingEnd_apply, star_trivial]
  constructor <;> intro h
  · have hmul : inner ℝ c u * ‖y - c‖ ^ 2 + (‖c‖ ^ 2 - 1) * (inner ℝ y u - inner ℝ c u) =
        r * ‖y - c‖ ^ 2 := by
      have := congr_arg (· * ‖y - c‖ ^ 2) h
      rw [add_mul, mul_right_comm, div_mul_cancel₀ _ hns_ne] at this; linarith only [this]
    rw [hyc] at hmul; linarith only [hmul]
  · have hmul : (inner ℝ c u - r) * ‖y - c‖ ^ 2 +
        (‖c‖ ^ 2 - 1) * (inner ℝ y u - inner ℝ c u) = 0 := by
      rw [hyc]; linarith only [h]
    have hdiv := congr_arg (· / ‖y - c‖ ^ 2) hmul
    rw [add_div, mul_div_cancel_right₀ _ hns_ne, mul_div_right_comm, zero_div] at hdiv
    linarith only [hdiv]

private lemma affineSubspace_eq_inter_hyperplanes {m d : ℕ} (P : AffineSubspace ℝ (Euc m))
    (hP : (P : Set (Euc m)).Nonempty) (hd : Module.finrank ℝ P.direction = d) :
    ∃ (u : Fin (m - d) → Euc m) (r : Fin (m - d) → ℝ),
      LinearIndependent ℝ u ∧
        (P : Set (Euc m)) = {x : Euc m | ∀ i : Fin (m - d), inner ℝ x (u i) = r i} := by
  rcases hP with ⟨p₀, hp₀⟩
  have hfr_orth : Module.finrank ℝ P.directionᗮ = m - d := by
    have hsum := P.direction.finrank_add_finrank_orthogonal
    rw [finrank_euclideanSpace_fin, hd] at hsum
    clear * - hsum; omega
  let b := stdOrthonormalBasis ℝ P.directionᗮ
  let e : Fin (m - d) ≃ Fin (Module.finrank ℝ P.directionᗮ) := finCongr hfr_orth.symm
  let u : Fin (m - d) → Euc m := fun i => (b (e i) : Euc m)
  let r : Fin (m - d) → ℝ := fun i => inner ℝ p₀ (u i)
  have hli : LinearIndependent ℝ u := by
    have hb : LinearIndependent ℝ (fun j => (b j : Euc m)) :=
      LinearIndependent.map' b.toBasis.linearIndependent P.directionᗮ.subtype
        (Submodule.ker_subtype _)
    exact hb.comp e e.injective
  refine ⟨u, r, hli, ?_⟩
  ext x; change x ∈ P ↔ ∀ i, inner ℝ x (u i) = inner ℝ p₀ (u i)
  constructor
  · intro hx i
    have hsub : x - p₀ ∈ P.direction := AffineSubspace.vsub_mem_direction hx hp₀
    have horth : inner ℝ (x - p₀) (u i) = 0 :=
      (Submodule.mem_orthogonal P.direction (u i)).mp (b (e i)).2 (x - p₀) hsub
    rw [inner_sub_left] at horth; linarith only [horth]
  · intro hx
    have horth : x - p₀ ∈ P.directionᗮᗮ := by
      rw [Submodule.mem_orthogonal]; intro w hw
      have hinner : ∀ z : P.directionᗮ, inner ℝ (z : Euc m) (x - p₀) = 0 := by
        intro z; rw [← b.sum_repr z, AddSubmonoidClass.coe_finsetSum, sum_inner]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [Submodule.coe_smul_of_tower, inner_smul_left, starRingEnd_apply, star_trivial]
        have hj : (b j : Euc m) = u (e.symm j) := by
          dsimp only [u]; rw [Equiv.apply_symm_apply]
        rw [hj, real_inner_comm, inner_sub_left, hx (e.symm j), sub_self, mul_zero]
      exact hinner ⟨w, hw⟩
    rw [Submodule.orthogonal_orthogonal] at horth
    have hmem : (x -ᵥ p₀) +ᵥ p₀ ∈ P := AffineSubspace.vadd_mem_of_mem_direction horth hp₀
    rwa [vsub_vadd] at hmem

private lemma finrank_inter_hyperplanes {m k : ℕ} {u : Fin k → Euc m} {r : Fin k → ℝ}
    (hli : LinearIndependent ℝ u) {x₀ : Euc m} (hx₀ : ∀ i, inner ℝ x₀ (u i) = r i) :
    ∃ Q : AffineSubspace ℝ (Euc m),
      Module.finrank ℝ Q.direction = m - k ∧
        (Q : Set (Euc m)) = {x : Euc m | ∀ i : Fin k, inner ℝ x (u i) = r i} := by
  let U : Submodule ℝ (Euc m) := Submodule.span ℝ (Set.range u)
  have hfU : Module.finrank ℝ U = k := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hfUo : Module.finrank ℝ Uᗮ = m - k := by
    have hsum := U.finrank_add_finrank_orthogonal
    rw [finrank_euclideanSpace_fin, hfU] at hsum
    clear * - hsum; omega
  let Q : AffineSubspace ℝ (Euc m) := AffineSubspace.mk' x₀ Uᗮ
  refine ⟨Q, by rw [AffineSubspace.direction_mk']; exact hfUo, ?_⟩
  ext x; rw [SetLike.mem_coe, AffineSubspace.mem_mk', Submodule.mem_orthogonal]
  change _ ↔ ∀ i, inner ℝ x (u i) = r i
  constructor
  · intro hx i
    have hi : inner ℝ (u i) (x -ᵥ x₀) = 0 := hx (u i) (Submodule.subset_span ⟨i, rfl⟩)
    rw [real_inner_comm, vsub_eq_sub, inner_sub_left, hx₀ i] at hi; linarith only [hi]
  · intro hx w hw
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨i, rfl⟩
      rw [real_inner_comm, vsub_eq_sub, inner_sub_left, hx i, hx₀ i, sub_self]
    · rw [inner_zero_left]
    · intro a b _ _ ha hb
      rw [inner_add_left, ha, hb, add_zero]
    · intro s a _ ha
      rw [inner_smul_left, ha, mul_zero]

private def sphImage {n N : ℕ} (f : Sph n → Sph N) (C : Set (Euc (n + 1))) :
    Set (Euc (N + 1)) :=
  {y | ∃ x : Sph n, (x : Euc (n + 1)) ∈ C ∧ (f x : Euc (N + 1)) = y}

private lemma orthInv_maps_roundSphere {n d : ℕ} {c : Euc (n + 1)} (hc : 1 < ‖c‖)
    {C : Set (Euc (n + 1))} (hC : IsRoundSphere n d C) :
    IsRoundSphere n d (sphImage (orthInvSph c hc) C) := by
  have hd_le : d ≤ n + 1 := by
    rcases hC with ⟨P, rfl, _, _⟩
    exact (Submodule.finrank_le P.direction).trans (by rw [finrank_euclideanSpace_fin])
  rcases hC with ⟨P, hd, rfl, ⟨x₁, hx₁, x₂, hx₂, hx₁₂⟩⟩
  obtain ⟨u, r, hli, hPeq⟩ := affineSubspace_eq_inter_hyperplanes P ⟨x₁, hx₁.1⟩ hd
  let v : Fin (n + 1 - d) → Euc (n + 1) :=
    fun i => (‖c‖ ^ 2 - 1) • u i - (2 * (inner ℝ c (u i) - r i)) • c
  let s : Fin (n + 1 - d) → ℝ :=
    fun i => r i * (‖c‖ ^ 2 + 1) - 2 * inner ℝ c (u i)
  have hv_li : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]; intro a ha i; by_contra hai
    let U : Euc (n + 1) := ∑ j, a j • u j
    let R : ℝ := ∑ j, a j * r j
    have hUne : U ≠ 0 := fun h0 => hai (Fintype.linearIndependent_iff.mp hli a h0 i)
    have hc2 : 0 < ‖c‖ ^ 2 - 1 := by nlinarith only [hc]
    have hrel : (‖c‖ ^ 2 - 1) • U = (2 * (inner ℝ c U - R)) • c := by
      have hexp : ∑ j, a j • v j =
          (‖c‖ ^ 2 - 1) • U - (2 * (inner ℝ c U - R)) • c := by
        simp only [v, U, R, smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, inner_sum,
          inner_smul_right, smul_smul]
        congr 1
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [mul_comm]
        · rw [← Finset.sum_smul]
          congr 1; rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
      rw [ha] at hexp; exact sub_eq_zero.mp hexp.symm
    let lam : ℝ := 2 * (inner ℝ c U - R) / (‖c‖ ^ 2 - 1)
    have hUeq : U = lam • c := by
      calc U = (‖c‖ ^ 2 - 1)⁻¹ • ((‖c‖ ^ 2 - 1) • U) := by
            rw [inv_smul_smul₀ (ne_of_gt hc2)]
        _ = lam • c := by
            rw [hrel, smul_smul]; dsimp only [lam]; rw [inv_mul_eq_div]
    have hlam : lam ≠ 0 := fun h0 => hUne (by rw [hUeq, h0, zero_smul])
    have hcU : inner ℝ c U = lam * ‖c‖ ^ 2 := by
      rw [hUeq, inner_smul_right, real_inner_self_eq_norm_sq]
    have hReq : 2 * R = lam * (‖c‖ ^ 2 + 1) := by
      have : lam * (‖c‖ ^ 2 - 1) = 2 * (inner ℝ c U - R) := div_mul_cancel₀ _ (ne_of_gt hc2)
      linarith only [this, hcU]
    have hx₁U : inner ℝ x₁ U = R := by
      have hx₁all : ∀ j, inner ℝ x₁ (u j) = r j := by
        have hm : x₁ ∈ (P : Set (Euc (n + 1))) := hx₁.1
        rwa [hPeq] at hm
      simp only [U, R, inner_sum, inner_smul_right, hx₁all]
    rw [hUeq, inner_smul_right] at hx₁U
    have hxc : inner ℝ x₁ c = (‖c‖ ^ 2 + 1) / 2 := by
      have hmul : lam * (2 * inner ℝ x₁ c - (‖c‖ ^ 2 + 1)) = 0 := by
        linarith only [hx₁U, hReq]
      linarith only [(mul_eq_zero.mp hmul).resolve_left hlam]
    have hcs : inner ℝ x₁ c ≤ ‖c‖ :=
      (real_inner_le_norm x₁ c).trans (by rw [mem_sph_iff.mp hx₁.2, one_mul])
    have hsq : 0 < (‖c‖ - 1) ^ 2 := sq_pos_of_pos (by linarith only [hc])
    nlinarith only [hxc, hcs, hsq]
  have hiff : ∀ y : Euc (n + 1), y ∈ Sph n →
      (y ∈ sphImage (orthInvSph c hc) ((P : Set (Euc (n + 1))) ∩ Sph n) ↔
        ∀ i, inner ℝ y (v i) = s i) := by
    intro y hy
    constructor
    · rintro ⟨x, ⟨hxP, _⟩, rfl⟩
      have hxy : orthInvFun c (orthInvFun c x) = x := orthInvFun_invol hc x.2
      have hxall : ∀ i, inner ℝ (x : Euc (n + 1)) (u i) = r i := by
        have hm : (x : Euc (n + 1)) ∈ (P : Set (Euc (n + 1))) := hxP
        rw [hPeq] at hm; exact hm
      intro i
      refine (orthInv_hyperplane_iff hc hy).mp ?_
      change inner ℝ (orthInvFun c (orthInvFun c x)) (u i) = r i; rw [hxy]; exact hxall i
    · intro hall
      let x : Sph n := ⟨orthInvFun c y, orthInvFun_mem_sph hc hy⟩
      refine ⟨x, ⟨?_, x.2⟩, orthInvFun_invol hc hy⟩
      change orthInvFun c y ∈ (P : Set (Euc (n + 1))); rw [hPeq]
      exact fun i => (orthInv_hyperplane_iff hc hy).mpr (hall i)
  let y₁ : Euc (n + 1) := orthInvFun c x₁
  let y₂ : Euc (n + 1) := orthInvFun c x₂
  have hy₁S : y₁ ∈ Sph n := orthInvFun_mem_sph hc hx₁.2
  have hy₂S : y₂ ∈ Sph n := orthInvFun_mem_sph hc hx₂.2
  have hy₁I : y₁ ∈ sphImage (orthInvSph c hc) ((P : Set (Euc (n + 1))) ∩ Sph n) :=
    ⟨⟨x₁, hx₁.2⟩, hx₁, rfl⟩
  have hy₂I : y₂ ∈ sphImage (orthInvSph c hc) ((P : Set (Euc (n + 1))) ∩ Sph n) :=
    ⟨⟨x₂, hx₂.2⟩, hx₂, rfl⟩
  have hy₁₂ : y₁ ≠ y₂ := fun h => by
    have := congr_arg (orthInvFun c) h
    rw [orthInvFun_invol hc hx₁.2, orthInvFun_invol hc hx₂.2] at this; exact hx₁₂ this
  obtain ⟨Q, hfQ, hQeq⟩ := finrank_inter_hyperplanes hv_li ((hiff y₁ hy₁S).mp hy₁I)
  refine ⟨Q, by rw [hfQ]; clear * - hd_le; omega, ?_, ⟨y₁, hy₁I, y₂, hy₂I, hy₁₂⟩⟩
  ext y
  constructor
  · intro hy
    rcases hy with ⟨x, hx, rfl⟩
    have hyS : orthInvFun c x ∈ Sph n := orthInvFun_mem_sph hc x.2
    refine ⟨?_, hyS⟩
    rw [hQeq]; exact (hiff _ hyS).mp ⟨x, hx, rfl⟩
  · rintro ⟨hyQ, hyS⟩
    rw [hQeq] at hyQ; exact (hiff y hyS).mpr hyQ

private lemma linIso_maps_roundSphere {n d : ℕ} (A : Euc (n + 1) ≃ₗᵢ[ℝ] Euc (n + 1))
    {C : Set (Euc (n + 1))} (hC : IsRoundSphere n d C) :
    IsRoundSphere n d (sphImage (linIsoSph A) C) := by
  rcases hC with ⟨P, hd, rfl, ⟨x₁, hx₁, x₂, hx₂, hx₁₂⟩⟩
  let Q : AffineSubspace ℝ (Euc (n + 1)) := P.map A.toLinearEquiv.toAffineEquiv.toAffineMap
  have hfQ : Module.finrank ℝ Q.direction = d := by
    rw [AffineSubspace.map_direction]
    have hli : Module.finrank ℝ (Submodule.map A.toLinearEquiv.toLinearMap P.direction) =
        Module.finrank ℝ P.direction := LinearEquiv.finrank_map_eq A.toLinearEquiv P.direction
    exact hli.trans hd
  refine ⟨Q, hfQ, ?_, ⟨A x₁, ⟨⟨x₁, hx₁.2⟩, hx₁, rfl⟩, A x₂, ⟨⟨x₂, hx₂.2⟩, hx₂, rfl⟩,
    fun h => hx₁₂ (A.injective h)⟩⟩
  ext y
  constructor
  · rintro ⟨x, ⟨hxP, _⟩, rfl⟩
    exact ⟨⟨x, hxP, rfl⟩, (linIsoSph A x).2⟩
  · rintro ⟨⟨x, hxP, rfl⟩, hyS⟩
    have hxS : x ∈ Sph n := by
      rw [mem_sph_iff]
      have hn1 : ‖A x‖ = 1 := mem_sph_iff.mp hyS
      rwa [A.norm_map] at hn1
    exact ⟨⟨x, hxS⟩, ⟨hxP, hxS⟩, rfl⟩

private lemma sphImage_comp {n₁ n₂ n₃ : ℕ} (f : Sph n₂ → Sph n₃) (g : Sph n₁ → Sph n₂)
    (C : Set (Euc (n₁ + 1))) :
    sphImage (f ∘ g) C = sphImage f (sphImage g C) := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨g x, ⟨x, hx, rfl⟩, rfl⟩
  · rintro ⟨w, ⟨x, hx, hgx⟩, rfl⟩
    have hw : g x = w := Subtype.ext hgx
    exact ⟨x, hx, by change (f (g x) : Euc (n₃ + 1)) = (f w : Euc (n₃ + 1)); rw [hw]⟩

private lemma isMobius_maps_roundSphere {n d : ℕ} {f : Sph n → Sph n} (hf : IsMobius n f)
    {C : Set (Euc (n + 1))} (hC : IsRoundSphere n d C) :
    IsRoundSphere n d (sphImage f C) := by
  refine Submonoid.closure_induction (motive := fun (h : Function.End (Sph n)) _ =>
      ∀ {S : Set (Euc (n + 1))}, IsRoundSphere n d S → IsRoundSphere n d (sphImage h S))
    ?_ ?_ ?_ hf hC
  · intro h hh S hS
    rcases hh with ⟨A, hA⟩ | ⟨c, hc, hch⟩
    · have heq : sphImage h S = sphImage (linIsoSph A) S := by
        ext y; dsimp only [sphImage]
        exact exists_congr fun x => and_congr_right fun _ => by rw [hA]; rfl
      rw [heq]; exact linIso_maps_roundSphere A hS
    · have heq : sphImage h S = sphImage (orthInvSph c hc) S := by
        ext y; dsimp only [sphImage]
        exact exists_congr fun x => and_congr_right fun _ => by rw [hch]; rfl
      rw [heq]; exact orthInv_maps_roundSphere hc hS
  · intro S hS
    have hsub : S ⊆ Sph n := by
      rcases hS with ⟨_, _, rfl, _⟩; exact Set.inter_subset_right
    have heq : sphImage (1 : Function.End (Sph n)) S = S := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact hx
      · intro hy
        exact ⟨⟨y, hsub hy⟩, hy, rfl⟩
    rwa [heq]
  · intro f₁ f₂ _ _ ih₁ ih₂ S hS
    have hsc : sphImage (f₁ * f₂ : Function.End (Sph n)) S = sphImage f₁ (sphImage f₂ S) :=
      sphImage_comp f₁ f₂ S
    rw [hsc]; exact ih₁ (ih₂ hS)

private noncomputable def isoEmbedSph {k n : ℕ} (A : Euc (k + 1) →ₗᵢ[ℝ] Euc (n + 1))
    (x : Sph k) : Sph n :=
  ⟨A x, by rw [mem_sph_iff, A.norm_map, sph_norm]⟩

private lemma isoEmbed_roundSphere {k n d : ℕ} (A : Euc (k + 1) →ₗᵢ[ℝ] Euc (n + 1))
    {C : Set (Euc (k + 1))} (hC : IsRoundSphere k d C) :
    IsRoundSphere n d (A '' C) := by
  rcases hC with ⟨P, hd, rfl, ⟨x₁, hx₁, x₂, hx₂, hx₁₂⟩⟩
  let Q : AffineSubspace ℝ (Euc (n + 1)) := P.map A.toLinearMap.toAffineMap
  have hfQ : Module.finrank ℝ Q.direction = d := by
    rw [AffineSubspace.map_direction]
    have hr : LinearMap.range (A.toLinearMap.comp P.direction.subtype) =
        Submodule.map A.toLinearMap P.direction := by
      rw [LinearMap.range_comp, Submodule.range_subtype]
    have hinj : Function.Injective (A.toLinearMap.comp P.direction.subtype) :=
      fun a b hab => Subtype.ext (A.injective hab)
    have hfr := LinearMap.finrank_range_of_inj hinj
    rw [hr] at hfr; exact hfr.trans hd
  refine ⟨Q, hfQ, ?_, ⟨A x₁, ⟨x₁, hx₁, rfl⟩, A x₂, ⟨x₂, hx₂, rfl⟩,
    fun h => hx₁₂ (A.injective h)⟩⟩
  ext y
  constructor
  · rintro ⟨x, ⟨hxP, hxS⟩, rfl⟩
    exact ⟨⟨x, hxP, rfl⟩, by rw [mem_sph_iff, A.norm_map, mem_sph_iff.mp hxS]⟩
  · rintro ⟨⟨x, hxP, rfl⟩, hyS⟩
    refine ⟨x, ⟨hxP, ?_⟩, rfl⟩
    rw [mem_sph_iff]
    have hn1 : ‖A x‖ = 1 := mem_sph_iff.mp hyS
    rwa [A.norm_map] at hn1

private lemma isoEmbed_preimage_roundSphere {k n d : ℕ} (A : Euc (k + 1) →ₗᵢ[ℝ] Euc (n + 1))
    {C' : Set (Euc (n + 1))} (hC' : IsRoundSphere n d C')
    (hsub : C' ⊆ Set.range A) :
    IsRoundSphere k d (A ⁻¹' C') := by
  rcases hC' with ⟨P', hd', rfl, ⟨y₁, hy₁, y₂, hy₂, hy₁₂⟩⟩; obtain ⟨x₁, rfl⟩ := hsub hy₁
  obtain ⟨x₂, rfl⟩ := hsub hy₂
  let P : AffineSubspace ℝ (Euc (k + 1)) := P'.comap A.toLinearMap.toAffineMap
  have hpre : A ⁻¹' ((P' : Set (Euc (n + 1))) ∩ Sph n) = (P : Set (Euc (k + 1))) ∩ Sph k := by
    ext x; change A x ∈ P' ∧ A x ∈ Sph n ↔ x ∈ P ∧ x ∈ Sph k
    rw [mem_sph_iff, mem_sph_iff, A.norm_map]
    rfl
  have hx₁₂ : x₁ ≠ x₂ := fun h => hy₁₂ (congr_arg A h)
  have hdir : P.direction = Submodule.comap A.toLinearMap P'.direction := by
    ext v
    constructor
    · intro hv
      have hx₁P : x₁ ∈ P := hy₁.1
      have hvx : v +ᵥ x₁ ∈ P := AffineSubspace.vadd_mem_of_mem_direction hv hx₁P
      have hAv : A (v + x₁) ∈ P' := hvx
      rw [map_add] at hAv
      have hsub := AffineSubspace.vsub_mem_direction hAv hy₁.1
      rwa [vsub_eq_sub, add_sub_cancel_right] at hsub
    · intro hv
      have hAv : A v +ᵥ A x₁ ∈ P' := AffineSubspace.vadd_mem_of_mem_direction hv hy₁.1
      have hvx : v + x₁ ∈ P := by
        change A (v + x₁) ∈ P'; rw [map_add]; exact hAv
      have hsub := AffineSubspace.vsub_mem_direction hvx hy₁.1
      rwa [vsub_eq_sub, add_sub_cancel_right] at hsub
  by_cases hle : P'.direction ≤ LinearMap.range A.toLinearMap
  · have hmap : Submodule.map A.toLinearMap P.direction = P'.direction := by
      rw [hdir, Submodule.map_comap_eq, inf_eq_right.mpr hle]
    have hfP : Module.finrank ℝ P.direction = d := by
      have hr : LinearMap.range (A.toLinearMap.comp P.direction.subtype) = P'.direction := by
        rw [LinearMap.range_comp, Submodule.range_subtype, hmap]
      have hinj : Function.Injective (A.toLinearMap.comp P.direction.subtype) :=
        fun a b hab => Subtype.ext (A.injective hab)
      have hfr := LinearMap.finrank_range_of_inj hinj
      rw [hr, hd'] at hfr; exact hfr.symm
    exact ⟨P, hfP, hpre, ⟨x₁, hy₁, x₂, hy₂, hx₁₂⟩⟩
  · exfalso
    obtain ⟨v, hvP, hvA⟩ : ∃ v ∈ P'.direction, v ∉ LinearMap.range A.toLinearMap := by
      by_contra hall
      exact hle fun v hv => by
        by_contra hnv; exact hall ⟨v, hv, hnv⟩
    let W : Submodule ℝ (Euc (n + 1)) := LinearMap.range A.toLinearMap
    let m : Euc (n + 1) := (1 / 2 : ℝ) • (A x₁ + A x₂)
    have hmP : m ∈ P' := by
      have : m = AffineMap.lineMap (A x₁) (A x₂) (1 / 2 : ℝ) := by
        rw [AffineMap.lineMap_apply_module']; ext i
        change (1 / 2 : ℝ) * (A x₁ i + A x₂ i) = (1 / 2 : ℝ) * (A x₂ i - A x₁ i) + A x₁ i; ring
      rw [this]; exact AffineMap.lineMap_mem (1 / 2 : ℝ) hy₁.1 hy₂.1
    have hm_lt : ‖m‖ ^ 2 < 1 := by
      have hpar : ‖A x₁ + A x₂‖ ^ 2 + ‖A x₁ - A x₂‖ ^ 2 =
          2 * (‖A x₁‖ ^ 2 + ‖A x₂‖ ^ 2) := by
        have hp := parallelogram_law_with_norm ℝ (A x₁) (A x₂)
        nlinarith only [hp]
      have hpos : 0 < ‖A x₁ - A x₂‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hy₁₂))
      have h1 : ‖A x₁‖ = 1 := mem_sph_iff.mp hy₁.2
      have h2 : ‖A x₂‖ = 1 := mem_sph_iff.mp hy₂.2
      have hm2 : ‖m‖ ^ 2 = (1 / 4 : ℝ) * ‖A x₁ + A x₂‖ ^ 2 := by
        dsimp only [m]; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
      nlinarith only [hpar, hpos, h1, h2, hm2]
    have hv_ne : v ≠ 0 := fun h0 => hvA (h0 ▸ W.zero_mem)
    have a_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
    let b : ℝ := 2 * inner ℝ m v
    let c0 : ℝ := ‖m‖ ^ 2 - 1
    have hdisc : 0 < b ^ 2 - 4 * ‖v‖ ^ 2 * c0 := by nlinarith only [a_pos, hm_lt]
    have hquad : ∃ t : ℝ, t ≠ 0 ∧ ‖m + t • v‖ ^ 2 = 1 := by
      have hs : 0 < Real.sqrt (b ^ 2 - 4 * ‖v‖ ^ 2 * c0) := Real.sqrt_pos.mpr hdisc
      have hsq := Real.sq_sqrt (le_of_lt hdisc)
      have hvn : 2 * ‖v‖ ^ 2 ≠ 0 := ne_of_gt (by linarith only [a_pos])
      by_cases hb : b ≤ 0
      · let t : ℝ := (-b + Real.sqrt (b ^ 2 - 4 * ‖v‖ ^ 2 * c0)) / (2 * ‖v‖ ^ 2)
        have htm : t * (2 * ‖v‖ ^ 2) = -b + Real.sqrt (b ^ 2 - 4 * ‖v‖ ^ 2 * c0) :=
          div_mul_cancel₀ _ hvn
        refine ⟨t, ne_of_gt (div_pos (by linarith only [hb, hs]) (by linarith only [a_pos])), ?_⟩
        have h1 : ‖m + t • v‖ ^ 2 = ‖m‖ ^ 2 + 2 * inner ℝ m (t • v) + ‖t • v‖ ^ 2 :=
          norm_add_sq_real m (t • v)
        have h2 : ‖t • v‖ ^ 2 = t ^ 2 * ‖v‖ ^ 2 := by
          rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        rw [h1, inner_smul_right, h2]
        have hbt : 2 * (t * inner ℝ m v) = b * t := by dsimp only [b]; ring
        have hmc : ‖m‖ ^ 2 = c0 + 1 := by dsimp only [c0]; ring
        rw [hbt, hmc]
        have htm2 : (t * (2 * ‖v‖ ^ 2) + b) ^ 2 = b ^ 2 - 4 * ‖v‖ ^ 2 * c0 := by
          have : t * (2 * ‖v‖ ^ 2) + b = Real.sqrt (b ^ 2 - 4 * ‖v‖ ^ 2 * c0) ∨
              t * (2 * ‖v‖ ^ 2) + b = -Real.sqrt (b ^ 2 - 4 * ‖v‖ ^ 2 * c0) := by
            by_cases hsign : t * (2 * ‖v‖ ^ 2) = -b + Real.sqrt (b ^ 2 - 4 * ‖v‖ ^ 2 * c0)
            · left; linarith only [hsign]
            · exact False.elim (hsign htm)
          rcases this with h1 | h1 <;> rw [h1] <;> simp only [neg_sq, hsq]
        nlinarith only [htm2, a_pos]
      · let t : ℝ := (-b - Real.sqrt (b ^ 2 - 4 * ‖v‖ ^ 2 * c0)) / (2 * ‖v‖ ^ 2)
        have htm : t * (2 * ‖v‖ ^ 2) = -b - Real.sqrt (b ^ 2 - 4 * ‖v‖ ^ 2 * c0) :=
          div_mul_cancel₀ _ hvn
        refine ⟨t, ne_of_lt (div_neg_of_neg_of_pos (by linarith only [hb, hs])
          (by linarith only [a_pos])), ?_⟩
        have h1 : ‖m + t • v‖ ^ 2 = ‖m‖ ^ 2 + 2 * inner ℝ m (t • v) + ‖t • v‖ ^ 2 :=
          norm_add_sq_real m (t • v)
        have h2 : ‖t • v‖ ^ 2 = t ^ 2 * ‖v‖ ^ 2 := by
          rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        rw [h1, inner_smul_right, h2]
        have hbt : 2 * (t * inner ℝ m v) = b * t := by dsimp only [b]; ring
        have hmc : ‖m‖ ^ 2 = c0 + 1 := by dsimp only [c0]; ring
        rw [hbt, hmc]
        have htm2 : (t * (2 * ‖v‖ ^ 2) + b) ^ 2 = b ^ 2 - 4 * ‖v‖ ^ 2 * c0 := by
          have : t * (2 * ‖v‖ ^ 2) + b = Real.sqrt (b ^ 2 - 4 * ‖v‖ ^ 2 * c0) ∨
              t * (2 * ‖v‖ ^ 2) + b = -Real.sqrt (b ^ 2 - 4 * ‖v‖ ^ 2 * c0) := by
            by_cases hsign : t * (2 * ‖v‖ ^ 2) = -b + Real.sqrt (b ^ 2 - 4 * ‖v‖ ^ 2 * c0)
            · left; linarith only [hsign]
            · right; linarith only [htm]
          rcases this with h1 | h1 <;> rw [h1] <;> simp only [neg_sq, hsq]
        nlinarith only [htm2, a_pos]
    rcases hquad with ⟨t, ht0, htn⟩
    let z : Euc (n + 1) := m + t • v
    have hzP : z ∈ P' := by
      have hz' : t • v +ᵥ m ∈ P' :=
        AffineSubspace.vadd_mem_of_mem_direction (P'.direction.smul_mem t hvP) hmP
      have heq : t • v +ᵥ m = z := add_comm (t • v) m
      rwa [heq] at hz'
    have hzS : z ∈ Sph n := by
      rw [mem_sph_iff]; nlinarith only [htn, norm_nonneg z]
    obtain ⟨xz, hxz⟩ := hsub ⟨hzP, hzS⟩
    have hmW : m ∈ W := W.smul_mem (1 / 2 : ℝ) (W.add_mem ⟨x₁, rfl⟩ ⟨x₂, rfl⟩)
    have htvW : t • v ∈ W := by
      have : t • v = z - m := eq_sub_of_add_eq' rfl
      have hzm : z = A xz := hxz.symm
      rw [this, hzm]; exact W.sub_mem ⟨xz, rfl⟩ hmW
    exact hvA ((Submodule.smul_mem_iff W ht0).mp htvW)

private lemma roundSphere_isometric_param {k n : ℕ} {S : Set (Euc (n + 1))}
    (hS : IsRoundSphere n (k + 1) S) :
    ∃ (A : Euc (k + 1) →ₗᵢ[ℝ] Euc (n + 1)) (M : Sph n → Sph n),
      IsMobius n M ∧ S = sphImage M (Set.range A ∩ Sph n) := by
  rcases hS with ⟨P, hd, rfl, ⟨x₁, hx₁, x₂, hx₂, hx₁₂⟩⟩
  let c₀ : Euc (n + 1) := x₁ - P.direction.starProjection x₁
  have hc₀P : c₀ ∈ P := by
    have hmem : -P.direction.starProjection x₁ ∈ P.direction :=
      P.direction.neg_mem (Submodule.starProjection_apply_mem P.direction x₁)
    have := AffineSubspace.vadd_mem_of_mem_direction hmem hx₁.1
    rwa [vadd_eq_add, neg_add_eq_sub] at this
  have hc₀_orth : c₀ ∈ P.directionᗮ := P.direction.sub_starProjection_mem_orthogonal x₁
  have hP_iff : ∀ y : Euc (n + 1), y ∈ P ↔ y - c₀ ∈ P.direction := fun y =>
    ⟨fun hy => AffineSubspace.vsub_mem_direction hy hc₀P, fun hy => by
      have := AffineSubspace.vadd_mem_of_mem_direction hy hc₀P
      rwa [vadd_eq_add, sub_add_cancel] at this⟩
  have hpyth : ∀ y ∈ (P : Set (Euc (n + 1))) ∩ Sph n, ‖c₀‖ ^ 2 + ‖y - c₀‖ ^ 2 = 1 := by
    intro y hy
    have horth : inner ℝ c₀ (y - c₀) = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal P.direction c₀).mp hc₀_orth (y - c₀) ((hP_iff y).mp hy.1)
    have hsum : c₀ + (y - c₀) = y := add_sub_cancel c₀ y
    have hn := norm_add_sq_real c₀ (y - c₀)
    rw [hsum, mem_sph_iff.mp hy.2, one_pow, horth, mul_zero, add_zero] at hn; exact hn.symm
  have hc₀_lt : ‖c₀‖ < 1 := by
    have hp₁ := hpyth x₁ hx₁
    have hp₂ := hpyth x₂ hx₂
    have hne : x₁ - c₀ ≠ 0 ∨ x₂ - c₀ ≠ 0 := by
      by_cases h1 : x₁ - c₀ = 0
      · right
        intro h2; exact hx₁₂ ((sub_eq_zero.mp h1).trans (sub_eq_zero.mp h2).symm)
      · exact Or.inl h1
    have hpos : 0 < ‖x₁ - c₀‖ ^ 2 ∨ 0 < ‖x₂ - c₀‖ ^ 2 :=
      hne.imp (fun h => sq_pos_of_pos (norm_pos_iff.mpr h))
        (fun h => sq_pos_of_pos (norm_pos_iff.mpr h))
    rcases hpos with h | h <;> nlinarith only [hp₁, hp₂, h, norm_nonneg c₀]
  let b := stdOrthonormalBasis ℝ P.direction
  let e : Fin (k + 1) ≃ Fin (Module.finrank ℝ P.direction) := finCongr hd.symm
  let A : Euc (k + 1) →ₗᵢ[ℝ] Euc (n + 1) :=
    (P.direction.subtypeₗᵢ).comp ((b.reindex e.symm).repr.symm.toLinearIsometry)
  have hrangeA : Set.range A = (P.direction : Set (Euc (n + 1))) := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      exact ((b.reindex e.symm).repr.symm z).2
    · intro hy
      refine ⟨(b.reindex e.symm).repr ⟨y, hy⟩, ?_⟩
      change (((b.reindex e.symm).repr.symm ((b.reindex e.symm).repr ⟨y, hy⟩) : P.direction) :
        Euc (n + 1)) = y
      rw [LinearIsometryEquiv.symm_apply_apply]
  by_cases hc₀0 : c₀ = 0
  · refine ⟨A, id, isMobius_id n, ?_⟩
    rw [hrangeA]; ext y
    constructor
    · intro hy
      refine ⟨⟨y, hy.2⟩, ⟨?_, hy.2⟩, rfl⟩
      have := (hP_iff y).mp hy.1
      rwa [hc₀0, sub_zero] at this
    · rintro ⟨x, ⟨hxD, hxS⟩, rfl⟩
      refine ⟨(hP_iff x).mpr ?_, hxS⟩
      rwa [hc₀0, sub_zero]
  · let r : ℝ := ‖c₀‖
    have hr_pos : 0 < r := norm_pos_iff.mpr hc₀0
    have hr_ne : r ≠ 0 := ne_of_gt hr_pos
    let u : Euc (n + 1) := r⁻¹ • c₀
    have hu_norm : ‖u‖ = 1 := by
      dsimp only [u]
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr_pos, inv_mul_cancel₀ hr_ne]
    have hu_orth : u ∈ P.directionᗮ := P.directionᗮ.smul_mem r⁻¹ hc₀_orth
    let s : ℝ := Real.sqrt (1 - r ^ 2)
    have hs2 : s ^ 2 = 1 - r ^ 2 :=
      Real.sq_sqrt (by nlinarith only [show r < 1 from hc₀_lt, hr_pos])
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by nlinarith only [show r < 1 from hc₀_lt, hr_pos])
    let α : ℝ := (1 + s) / r
    let c : Euc (n + 1) := α • u
    have hα_gt : 1 < α := by
      dsimp only [α]; rw [one_lt_div hr_pos]
      have hr1 : r < 1 := hc₀_lt
      linarith only [hr1, hs_pos]
    have hc_gt : 1 < ‖c‖ := by
      dsimp only [c]
      rw [norm_smul, Real.norm_eq_abs, hu_norm, mul_one, abs_of_pos (by linarith only [hα_gt])]
      exact hα_gt
    have hc_norm : ‖c‖ = α := by
      dsimp only [c]
      rw [norm_smul, Real.norm_eq_abs, hu_norm, mul_one, abs_of_pos (by linarith only [hα_gt])]
    have hα_eq : r * (α ^ 2 + 1) = 2 * α := by
      have hαr : α * r = 1 + s := div_mul_cancel₀ _ hr_ne
      have h1 : r ^ 2 * (α ^ 2 + 1) = 2 * r * α := by
        calc r ^ 2 * (α ^ 2 + 1) = (α * r) ^ 2 + r ^ 2 := by ring
          _ = (1 + s) ^ 2 + r ^ 2 := by rw [hαr]
          _ = 2 * (1 + s) := by linarith only [hs2]
          _ = 2 * r * α := by linarith only [hαr]
      nlinarith only [h1, hr_pos]
    have hc_orth : c ∈ P.directionᗮ := P.directionᗮ.smul_mem α hu_orth
    have hmap : ∀ y : Euc (n + 1), y ∈ Sph n →
        (orthInvFun c y ∈ P ↔ y ∈ P.direction) := by
      intro y hy
      have hP_orth : ∀ z : Euc (n + 1), z ∈ P ↔
          inner ℝ z u = r ∧ ∀ w ∈ P.directionᗮ, inner ℝ w u = 0 → inner ℝ z w = 0 := by
        intro z; rw [hP_iff]
        have hc₀u : c₀ = r • u := by
          dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hr_ne, one_smul]
        constructor
        · intro hz
          refine ⟨?_, fun w hw hwu => ?_⟩
          · have h0 : inner ℝ (z - c₀) u = 0 :=
              (Submodule.mem_orthogonal P.direction u).mp hu_orth (z - c₀) hz
            rw [inner_sub_left, hc₀u, inner_smul_left, starRingEnd_apply,
              star_trivial, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one] at h0
            linarith only [h0]
          · have h0 : inner ℝ (z - c₀) w = 0 :=
              (Submodule.mem_orthogonal P.direction w).mp hw (z - c₀) hz
            rw [inner_sub_left, hc₀u, inner_smul_left, starRingEnd_apply,
              star_trivial, show inner ℝ u w = 0 by rw [real_inner_comm]; exact hwu,
              mul_zero, sub_zero] at h0
            exact h0
        · rintro ⟨hzu, hzw⟩
          have hmem : z - c₀ ∈ P.directionᗮᗮ := by
            rw [Submodule.mem_orthogonal]; intro w hw
            let w' : Euc (n + 1) := w - inner ℝ w u • u
            have hw'o : w' ∈ P.directionᗮ :=
              P.directionᗮ.sub_mem hw (P.directionᗮ.smul_mem _ hu_orth)
            have hw'u : inner ℝ w' u = 0 := by
              dsimp only [w']
              rw [inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial,
                real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one, sub_self]
            have hzw' : inner ℝ z w' = 0 := hzw w' hw'o hw'u
            have hw_eq : w = w' + inner ℝ w u • u := (sub_add_cancel w _).symm
            have hc₀w' : inner ℝ c₀ w' = 0 := by
              rw [hc₀u, inner_smul_left, starRingEnd_apply, star_trivial,
                real_inner_comm, hw'u, mul_zero]
            have hc₀u' : inner ℝ c₀ u = r := by
              rw [hc₀u, inner_smul_left, starRingEnd_apply, star_trivial,
                real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one]
            have h1 : inner ℝ z (inner ℝ w u • u) = inner ℝ w u * r := by
              rw [inner_smul_right, hzu]
            have h2 : inner ℝ c₀ (inner ℝ w u • u) = inner ℝ w u * r := by
              rw [inner_smul_right, hc₀u']
            rw [real_inner_comm, inner_sub_left, hw_eq, inner_add_right,
              inner_add_right, hzw', hc₀w', zero_add, zero_add, h1, h2, sub_self]
          rwa [Submodule.orthogonal_orthogonal] at hmem
      have hdir_orth : ∀ z : Euc (n + 1), z ∈ P.direction ↔
          inner ℝ z u = 0 ∧ ∀ w ∈ P.directionᗮ, inner ℝ w u = 0 → inner ℝ z w = 0 := by
        intro z
        constructor
        · intro hz
          exact ⟨(Submodule.mem_orthogonal P.direction u).mp hu_orth z hz,
            fun w hw _ => (Submodule.mem_orthogonal P.direction w).mp hw z hz⟩
        · rintro ⟨hzu, hzw⟩
          have hmem : z ∈ P.directionᗮᗮ := by
            rw [Submodule.mem_orthogonal]; intro w hw
            let w' : Euc (n + 1) := w - inner ℝ w u • u
            have hw'o : w' ∈ P.directionᗮ :=
              P.directionᗮ.sub_mem hw (P.directionᗮ.smul_mem _ hu_orth)
            have hw'u : inner ℝ w' u = 0 := by
              dsimp only [w']
              rw [inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial,
                real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one, sub_self]
            have hw_eq : w = w' + inner ℝ w u • u := (sub_add_cancel w _).symm
            rw [real_inner_comm, hw_eq, inner_add_right, hzw w' hw'o hw'u, zero_add,
              inner_smul_right, hzu, mul_zero]
          rwa [Submodule.orthogonal_orthogonal] at hmem
      rw [hP_orth, hdir_orth]
      have hcu : inner ℝ c u = α := by
        dsimp only [c]
        rw [inner_smul_left, starRingEnd_apply, star_trivial,
          real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one]
      have hu_iff : inner ℝ (orthInvFun c y) u = r ↔ inner ℝ y u = 0 := by
        rw [orthInv_hyperplane_iff hc_gt hy, hc_norm, hcu]
        have hrhs : r * (α ^ 2 + 1) - 2 * α = 0 := by linarith only [hα_eq]
        have hvec : (α ^ 2 - 1) • u - (2 * (α - r)) • c =
            (2 * α * r - α ^ 2 - 1) • u := by
          change (α ^ 2 - 1) • u - (2 * (α - r)) • (α • u) = _; ext j
          simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
        have hcoef : 2 * α * r - α ^ 2 - 1 ≠ 0 := by
          have h2 : r * (2 * α * r - α ^ 2 - 1) = 2 * α * (r ^ 2 - 1) := by
            nlinarith only [hα_eq]
          intro h0; rw [h0, mul_zero] at h2
          have : r ^ 2 - 1 < 0 := by nlinarith only [show r < 1 from hc₀_lt, hr_pos]
          nlinarith only [h2, this, hα_gt]
        rw [hrhs, hvec, inner_smul_right, mul_eq_zero, or_iff_right hcoef]
      have hw_iff : ∀ w ∈ P.directionᗮ, inner ℝ w u = 0 →
          (inner ℝ (orthInvFun c y) w = 0 ↔ inner ℝ y w = 0) := by
        intro w _ hwu
        have hcw : inner ℝ c w = 0 := by
          dsimp only [c]
          rw [inner_smul_left, starRingEnd_apply, star_trivial, real_inner_comm, hwu, mul_zero]
        rw [orthInv_hyperplane_iff hc_gt hy, hcw, sub_zero, mul_zero, zero_smul, sub_zero,
          zero_mul, sub_zero, inner_smul_right, mul_eq_zero,
          or_iff_right (ne_of_gt (by nlinarith only [hc_gt]))]
      exact and_congr hu_iff (forall₂_congr fun w hw => imp_congr_right (hw_iff w hw))
    refine ⟨A, orthInvSph c hc_gt, isMobius_orthInv hc_gt, ?_⟩
    rw [hrangeA]; ext z
    constructor
    · rintro ⟨hzP, hzS⟩
      let y : Euc (n + 1) := orthInvFun c z
      have hyS : y ∈ Sph n := orthInvFun_mem_sph hc_gt hzS
      have hinv : orthInvFun c y = z := orthInvFun_invol hc_gt hzS
      have hiy : orthInvFun c y ∈ P := by rw [hinv]; exact hzP
      exact ⟨⟨y, hyS⟩, ⟨(hmap y hyS).mp hiy, hyS⟩, hinv⟩
    · rintro ⟨y, ⟨hyD, hyS⟩, rfl⟩
      exact ⟨(hmap y hyS).mpr hyD, orthInvFun_mem_sph hc_gt hyS⟩

private lemma extend_linIso {k n : ℕ} (A : Euc (k + 1) →ₗᵢ[ℝ] Euc (n + 1))
    (B : Euc (k + 1) ≃ₗᵢ[ℝ] Euc (k + 1)) :
    ∃ G : Euc (n + 1) ≃ₗᵢ[ℝ] Euc (n + 1), ∀ x : Euc (k + 1), G (A x) = A (B x) := by
  let W : Submodule ℝ (Euc (n + 1)) := LinearMap.range A.toLinearMap
  let aLI : Euc (k + 1) →ₗᵢ[ℝ] W :=
    ⟨A.toLinearMap.codRestrict W (fun x => ⟨x, rfl⟩), fun x => A.norm_map x⟩
  let eW : Euc (k + 1) ≃ₗᵢ[ℝ] W :=
    LinearIsometryEquiv.ofSurjective aLI (fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩)
  have heW : ∀ x : Euc (k + 1), (eW x : Euc (n + 1)) = A x := fun _ => rfl
  let BW : W ≃ₗᵢ[ℝ] W := (eW.symm.trans B).trans eW
  let f : Euc (n + 1) →ₗ[ℝ] Euc (n + 1) :=
    W.subtype.comp (BW.toLinearEquiv.toLinearMap.comp W.orthogonalProjectionOnto.toLinearMap) +
      Wᗮ.subtype.comp Wᗮ.orthogonalProjectionOnto.toLinearMap
  have hnorm : ∀ y : Euc (n + 1), ‖f y‖ = ‖y‖ := by
    intro y
    let y₁ : W := W.orthogonalProjectionOnto y
    let y₂ : Wᗮ := Wᗮ.orthogonalProjectionOnto y
    have hy : y = (y₁ : Euc (n + 1)) + (y₂ : Euc (n + 1)) :=
      (W.starProjection_add_starProjection_orthogonal y).symm
    have hfy : f y = (BW y₁ : Euc (n + 1)) + (y₂ : Euc (n + 1)) := rfl
    have ho₁ : inner ℝ (y₁ : Euc (n + 1)) (y₂ : Euc (n + 1)) = 0 :=
      (Submodule.mem_orthogonal W y₂).mp y₂.2 y₁ y₁.2
    have ho₂ : inner ℝ (BW y₁ : Euc (n + 1)) (y₂ : Euc (n + 1)) = 0 :=
      (Submodule.mem_orthogonal W y₂).mp y₂.2 (BW y₁) (BW y₁).2
    have hsq₁ : ‖f y‖ ^ 2 = ‖(BW y₁ : Euc (n + 1))‖ ^ 2 + ‖(y₂ : Euc (n + 1))‖ ^ 2 := by
      rw [hfy, norm_add_sq_real, ho₂, mul_zero, add_zero]
    have hsq₂ : ‖y‖ ^ 2 = ‖(y₁ : Euc (n + 1))‖ ^ 2 + ‖(y₂ : Euc (n + 1))‖ ^ 2 := by
      conv_lhs => rw [hy]
      rw [norm_add_sq_real, ho₁, mul_zero, add_zero]
    have hbw : ‖(BW y₁ : Euc (n + 1))‖ = ‖(y₁ : Euc (n + 1))‖ := BW.norm_map y₁
    rw [hbw] at hsq₁; nlinarith only [hsq₁, hsq₂, norm_nonneg (f y), norm_nonneg y]
  let fLI : Euc (n + 1) →ₗᵢ[ℝ] Euc (n + 1) := ⟨f, hnorm⟩
  have hsurj : Function.Surjective fLI := LinearMap.injective_iff_surjective.mp fLI.injective
  refine ⟨LinearIsometryEquiv.ofSurjective fLI hsurj, fun x => ?_⟩
  change (BW (W.orthogonalProjectionOnto (A x)) : Euc (n + 1)) +
    (Wᗮ.orthogonalProjectionOnto (A x) : Euc (n + 1)) = A (B x)
  have hAxW : A x ∈ W := ⟨x, rfl⟩
  have hp1 : W.orthogonalProjectionOnto (A x) = eW x := by
    apply Subtype.ext; rw [Submodule.coe_orthogonalProjectionOnto_apply, heW]
    exact Submodule.starProjection_eq_self_iff.mpr hAxW
  have hp2 : (Wᗮ.orthogonalProjectionOnto (A x) : Euc (n + 1)) = 0 := by
    rw [Submodule.coe_orthogonalProjectionOnto_apply,
      Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal]
    exact hAxW
  rw [hp1, hp2, add_zero]
  have hbw : BW (eW x) = eW (B x) := by
    dsimp only [BW]
    rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.symm_apply_apply]
  rw [hbw, heW]

private lemma extend_isMobius {k n : ℕ} (A : Euc (k + 1) →ₗᵢ[ℝ] Euc (n + 1))
    {g : Sph k → Sph k} (hg : IsMobius k g) :
    ∃ G : Sph n → Sph n, IsMobius n G ∧
      ∀ x : Sph k, G (isoEmbedSph A x) = isoEmbedSph A (g x) := by
  refine Submonoid.closure_induction (motive := fun (h : Function.End (Sph k)) _ =>
      ∃ G : Sph n → Sph n, IsMobius n G ∧ ∀ x : Sph k, G (isoEmbedSph A x) = isoEmbedSph A (h x))
    ?_ ?_ ?_ hg
  · intro h hh
    rcases hh with ⟨B, hB⟩ | ⟨c, hc, hch⟩
    · obtain ⟨G, hG⟩ := extend_linIso A B
      refine ⟨linIsoSph G, isMobius_linIso G, fun x => ?_⟩
      apply Subtype.ext; change G (A x) = A (h x); rw [hG x, hB x]
    · have hAc : 1 < ‖A c‖ := by rwa [A.norm_map]
      refine ⟨orthInvSph (A c) hAc, isMobius_orthInv hAc, fun x => ?_⟩
      apply Subtype.ext; change orthInvFun (A c) (A x) = A (h x); rw [hch x]
      dsimp only [orthInvFun]
      have hsub : A x - A c = A (x - c) := (A.map_sub x c).symm
      rw [A.norm_map, hsub, A.norm_map, map_add, map_smul, map_sub]
  · exact ⟨id, isMobius_id n, fun _ => rfl⟩
  · rintro f₁ f₂ _ _ ⟨G₁, hG₁, he₁⟩ ⟨G₂, hG₂, he₂⟩
    refine ⟨G₁ ∘ G₂, isMobius_comp hG₁ hG₂, fun x => ?_⟩
    change G₁ (G₂ (isoEmbedSph A x)) = isoEmbedSph A (f₁ (f₂ x)); rw [he₂, he₁]

private noncomputable def northPole (n : ℕ) : Euc (n + 1) :=
  EuclideanSpace.single (Fin.last n) 1

private lemma northPole_mem_sph (n : ℕ) : northPole n ∈ Sph n := by
  rw [mem_sph_iff, northPole, PiLp.norm_single, norm_one]

private noncomputable def splitVec {n : ℕ} (u : Euc n) (t : ℝ) : Euc (n + 1) :=
  WithLp.toLp 2 (Fin.lastCases t (fun i => u i))

private noncomputable def headVec {n : ℕ} (x : Euc (n + 1)) : Euc n :=
  WithLp.toLp 2 (fun i => x i.castSucc)

private lemma splitVec_castSucc {n : ℕ} (u : Euc n) (t : ℝ) (i : Fin n) :
    splitVec u t i.castSucc = u i := by
  change Fin.lastCases t (fun j => u j) i.castSucc = u i; exact Fin.lastCases_castSucc i

private lemma splitVec_last {n : ℕ} (u : Euc n) (t : ℝ) :
    splitVec u t (Fin.last n) = t := by
  change Fin.lastCases t (fun j => u j) (Fin.last n) = t; exact Fin.lastCases_last

private lemma splitVec_head_last {n : ℕ} (x : Euc (n + 1)) :
    splitVec (headVec x) (x (Fin.last n)) = x := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · rw [splitVec_last]
  · intro j
    rw [splitVec_castSucc]
    rfl

private lemma splitVec_northPole (n : ℕ) : splitVec (0 : Euc n) 1 = northPole n := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · simp only [splitVec_last, northPole, PiLp.single_apply, if_true]
  · intro j
    simp only [splitVec_castSucc, northPole, PiLp.single_apply, if_neg j.castSucc_ne_last]
    rfl

private lemma inner_splitVec {n : ℕ} (u₁ u₂ : Euc n) (t₁ t₂ : ℝ) :
    inner ℝ (splitVec u₁ t₁) (splitVec u₂ t₂) = inner ℝ u₁ u₂ + t₁ * t₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_castSucc, PiLp.inner_apply]
  simp only [splitVec_castSucc, splitVec_last, RCLike.inner_apply, conj_trivial]; ring

private lemma norm_sq_splitVec {n : ℕ} (u : Euc n) (t : ℝ) :
    ‖splitVec u t‖ ^ 2 = ‖u‖ ^ 2 + t ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_splitVec, real_inner_self_eq_norm_sq]; ring

private lemma splitVec_add {n : ℕ} (u₁ u₂ : Euc n) (t₁ t₂ : ℝ) :
    splitVec (u₁ + u₂) (t₁ + t₂) = splitVec u₁ t₁ + splitVec u₂ t₂ := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · simp only [splitVec_last, PiLp.add_apply]
  · intro j
    simp only [splitVec_castSucc, PiLp.add_apply]

private lemma splitVec_sub {n : ℕ} (u₁ u₂ : Euc n) (t₁ t₂ : ℝ) :
    splitVec (u₁ - u₂) (t₁ - t₂) = splitVec u₁ t₁ - splitVec u₂ t₂ := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · simp only [splitVec_last, PiLp.sub_apply]
  · intro j
    simp only [splitVec_castSucc, PiLp.sub_apply]

private lemma splitVec_smul {n : ℕ} (s : ℝ) (u : Euc n) (t : ℝ) :
    splitVec (s • u) (s * t) = s • splitVec u t := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · simp only [splitVec_last, PiLp.smul_apply, smul_eq_mul]
  · intro j
    simp only [splitVec_castSucc, PiLp.smul_apply, smul_eq_mul]

private lemma sph_eq_northPole_of_last_eq_one {n : ℕ} {x : Euc (n + 1)}
    (hx : x ∈ Sph n) (hl : x (Fin.last n) = 1) : x = northPole n := by
  have hsq : ‖headVec x‖ ^ 2 + 1 = 1 := by
    have := norm_sq_splitVec (headVec x) (x (Fin.last n))
    rw [splitVec_head_last, mem_sph_iff.mp hx, hl, one_pow] at this; exact this.symm
  have hh0 : headVec x = 0 := norm_eq_zero.mp (by nlinarith only [hsq, norm_nonneg (headVec x)])
  rw [← splitVec_head_last x, hh0, hl, splitVec_northPole]

private lemma sph_one_sub_last_pos {n : ℕ} {x : Euc (n + 1)}
    (hx : x ∈ Sph n) (hne : x ≠ northPole n) : 0 < 1 - x (Fin.last n) := by
  have hsq : ‖headVec x‖ ^ 2 + x (Fin.last n) ^ 2 = 1 := by
    have := norm_sq_splitVec (headVec x) (x (Fin.last n))
    rw [splitVec_head_last, mem_sph_iff.mp hx, one_pow] at this; exact this.symm
  have hle : x (Fin.last n) ≤ 1 := by nlinarith only [hsq, sq_nonneg ‖headVec x‖]
  have hlt : x (Fin.last n) < 1 := lt_of_le_of_ne hle
    (fun h1 => hne (sph_eq_northPole_of_last_eq_one hx h1))
  linarith only [hlt]

private noncomputable def stereoFromFun {n : ℕ} (u : Euc n) : Euc (n + 1) :=
  splitVec ((2 / (‖u‖ ^ 2 + 1)) • u) ((‖u‖ ^ 2 - 1) / (‖u‖ ^ 2 + 1))

private lemma stereoFromFun_mem_sph {n : ℕ} (u : Euc n) : stereoFromFun u ∈ Sph n := by
  have hden : 0 < ‖u‖ ^ 2 + 1 := by nlinarith only [sq_nonneg ‖u‖]
  have hsq : ‖stereoFromFun u‖ ^ 2 = 1 := by
    dsimp only [stereoFromFun]; rw [norm_sq_splitVec, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hd_ne : ‖u‖ ^ 2 + 1 ≠ 0 := ne_of_gt hden
    field_simp; ring
  rw [mem_sph_iff]; nlinarith only [hsq, norm_nonneg (stereoFromFun u)]

private lemma stereoFromFun_ne_northPole {n : ℕ} (u : Euc n) :
    stereoFromFun u ≠ northPole n := by
  intro h
  have hl := congr_arg (fun x : Euc (n + 1) => x (Fin.last n)) h
  simp only [stereoFromFun, splitVec_last, northPole, PiLp.single_apply, if_true] at hl
  have hden : 0 < ‖u‖ ^ 2 + 1 := by nlinarith only [sq_nonneg ‖u‖]
  have hmul := (div_eq_iff (ne_of_gt hden)).mp hl
  linarith only [hmul]

private noncomputable def stereoFrom (n : ℕ) : Option (Euc n) → Sph n
  | none => ⟨northPole n, northPole_mem_sph n⟩
  | some u => ⟨stereoFromFun u, stereoFromFun_mem_sph u⟩

private noncomputable def stereoTo (n : ℕ) (x : Sph n) : Option (Euc n) :=
  @ite _ ((x : Euc (n + 1)) = northPole n) (Classical.propDecidable _) none
    (some ((1 / (1 - (x : Euc (n + 1)) (Fin.last n))) • headVec (x : Euc (n + 1))))

private noncomputable def stereoEquiv (n : ℕ) : Sph n ≃ Option (Euc n) where
  toFun := stereoTo n
  invFun := stereoFrom n
  left_inv x := by
    apply Subtype.ext; dsimp only [stereoTo]
    split_ifs with h
    · exact h.symm
    · dsimp only [stereoFrom, stereoFromFun]
      set t : ℝ := (x : Euc (n + 1)) (Fin.last n)
      have hpos : 0 < 1 - t := sph_one_sub_last_pos x.2 h
      have hne : 1 - t ≠ 0 := ne_of_gt hpos
      have hsq : ‖headVec (x : Euc (n + 1))‖ ^ 2 = 1 - t ^ 2 := by
        have := norm_sq_splitVec (headVec (x : Euc (n + 1))) t
        rw [splitVec_head_last, sph_norm x, one_pow] at this; linarith only [this]
      set u : Euc n := (1 / (1 - t)) • headVec (x : Euc (n + 1))
      have hu2 : ‖u‖ ^ 2 + 1 = 2 / (1 - t) := by
        dsimp only [u]; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hsq]; field_simp; ring
      have h1 : 2 / (‖u‖ ^ 2 + 1) * (1 / (1 - t)) = 1 := by
        rw [hu2]; field_simp
      have h2 : (‖u‖ ^ 2 - 1) / (‖u‖ ^ 2 + 1) = t := by
        have hsub2 : 2 / (1 - t) - 2 = 2 * t / (1 - t) := by field_simp; ring
        have hu2' : ‖u‖ ^ 2 - 1 = 2 * t / (1 - t) := by linarith only [hu2, hsub2]
        rw [hu2', hu2]; field_simp
      rw [smul_smul, h1, one_smul, h2, splitVec_head_last]
  right_inv p := by
    cases p with
    | none =>
      dsimp only [stereoFrom, stereoTo]; rw [if_pos rfl]
    | some u =>
      dsimp only [stereoFrom, stereoTo]; rw [if_neg (stereoFromFun_ne_northPole u)]; congr 1
      have hden : ‖u‖ ^ 2 + 1 ≠ 0 := ne_of_gt (by nlinarith only [sq_nonneg ‖u‖])
      have hl : 1 - stereoFromFun u (Fin.last n) = 2 / (‖u‖ ^ 2 + 1) := by
        dsimp only [stereoFromFun]; rw [splitVec_last]; field_simp; ring
      have hh : headVec (stereoFromFun u) = (2 / (‖u‖ ^ 2 + 1)) • u := by
        ext i; change stereoFromFun u i.castSucc = _; dsimp only [stereoFromFun]
        rw [splitVec_castSucc]
      rw [hl, hh, smul_smul]
      have hc : 1 / (2 / (‖u‖ ^ 2 + 1)) * (2 / (‖u‖ ^ 2 + 1)) = 1 := by field_simp
      rw [hc, one_smul]

private lemma stereoFromFun_hyperplane_iff {n : ℕ} (a : Euc n) (b r : ℝ) (u : Euc n) :
    inner ℝ (stereoFromFun u) (splitVec a b) = r ↔
      (b - r) * ‖u‖ ^ 2 + 2 * inner ℝ u a = b + r := by
  have hden : ‖u‖ ^ 2 + 1 ≠ 0 := ne_of_gt (by nlinarith only [sq_nonneg ‖u‖])
  dsimp only [stereoFromFun]; rw [inner_splitVec, inner_smul_left, starRingEnd_apply, star_trivial]
  constructor <;> intro h
  · have h1 : 2 / (‖u‖ ^ 2 + 1) * inner ℝ u a * (‖u‖ ^ 2 + 1) = 2 * inner ℝ u a := by
      field_simp
    have h2 : (‖u‖ ^ 2 - 1) / (‖u‖ ^ 2 + 1) * b * (‖u‖ ^ 2 + 1) = (‖u‖ ^ 2 - 1) * b := by
      field_simp
    have hm : (2 / (‖u‖ ^ 2 + 1) * inner ℝ u a + (‖u‖ ^ 2 - 1) / (‖u‖ ^ 2 + 1) * b) *
        (‖u‖ ^ 2 + 1) = r * (‖u‖ ^ 2 + 1) := congr_arg (· * (‖u‖ ^ 2 + 1)) h
    linarith only [hm, h1, h2]
  · have h1 : 2 / (‖u‖ ^ 2 + 1) * inner ℝ u a + (‖u‖ ^ 2 - 1) / (‖u‖ ^ 2 + 1) * b =
        (2 * inner ℝ u a + (‖u‖ ^ 2 - 1) * b) / (‖u‖ ^ 2 + 1) := by field_simp
    have h2 : 2 * inner ℝ u a + (‖u‖ ^ 2 - 1) * b = r * (‖u‖ ^ 2 + 1) := by linarith only [h]
    rw [h1, h2, mul_div_cancel_right₀ _ hden]

private lemma stereo_hyperplane_roundSphere {n : ℕ} (Q : AffineSubspace ℝ (Euc n))
    {k : ℕ} (hk : 1 ≤ k) (hQ : Module.finrank ℝ Q.direction = k)
    (hne : (Q : Set (Euc n)).Nonempty) :
    IsRoundSphere n (k + 1)
      ({northPole n} ∪ (stereoFromFun '' (Q : Set (Euc n)))) := by
  have hk_le : k ≤ n := by
    have := Submodule.finrank_le Q.direction
    rwa [finrank_euclideanSpace_fin, hQ] at this
  obtain ⟨u, r, hli, hQeq⟩ := affineSubspace_eq_inter_hyperplanes Q hne hQ
  let v : Fin (n - k) → Euc (n + 1) := fun i => splitVec ((2 : ℝ) • u i) (2 * r i)
  let s : Fin (n - k) → ℝ := fun i => 2 * r i
  have hv_li : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]; intro a ha
    have hu0 : ∑ i, (2 * a i) • u i = 0 := by
      ext j
      have hj := congr_arg (fun w : Euc (n + 1) => w j.castSucc) ha
      have hev : ∀ {m : ℕ} (s : Finset (Fin (n - k))) (g : Fin (n - k) → Euc m) (idx : Fin m),
          (∑ i ∈ s, g i) idx = ∑ i ∈ s, g i idx := fun s g idx =>
        map_sum (EuclideanSpace.proj idx) g s
      have h1 : (∑ i, a i • v i) j.castSucc = ∑ i, a i * (2 * u i j) := by
        rw [hev]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [v]
        rw [PiLp.smul_apply, splitVec_castSucc, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
      have h2 : (∑ i, (2 * a i) • u i) j = ∑ i, 2 * a i * u i j := by
        rw [hev]; exact Finset.sum_congr rfl fun i _ => rfl
      have h0 : (0 : Euc (n + 1)) j.castSucc = 0 := rfl
      rw [h1, h0] at hj; rw [h2]
      have heq : ∑ i, 2 * a i * u i j = ∑ i, a i * (2 * u i j) :=
        Finset.sum_congr rfl fun i _ => by ring
      rw [heq, hj]
      rfl
    intro i
    have h2 : 2 * a i = 0 := Fintype.linearIndependent_iff.mp hli _ hu0 i
    linarith only [h2]
  have hnp : ∀ i, inner ℝ (northPole n) (v i) = s i := by
    intro i; rw [← splitVec_northPole]; dsimp only [v, s]
    rw [inner_splitVec, inner_zero_left, zero_add, one_mul]
  obtain ⟨P, hfP, hPeq⟩ := finrank_inter_hyperplanes hv_li hnp; rcases hne with ⟨q₀, hq₀⟩
  refine ⟨P, by rw [hfP]; clear * - hk hk_le; omega, ?_,
    ⟨northPole n, Set.mem_union_left _ rfl, stereoFromFun q₀,
      Set.mem_union_right _ ⟨q₀, hq₀, rfl⟩, (stereoFromFun_ne_northPole q₀).symm⟩⟩
  ext x
  constructor
  · rintro (rfl | ⟨q, hq, rfl⟩)
    · exact ⟨by rw [hPeq]; exact hnp, northPole_mem_sph n⟩
    · refine ⟨?_, stereoFromFun_mem_sph q⟩
      rw [hPeq]; intro i; dsimp only [v, s]
      rw [stereoFromFun_hyperplane_iff, sub_self, zero_mul, zero_add, inner_smul_right]
      have hqi : inner ℝ q (u i) = r i := by
        have hm : q ∈ (Q : Set (Euc n)) := hq
        rw [hQeq] at hm; exact hm i
      linarith only [hqi]
  · rintro ⟨hxP, hxS⟩
    by_cases hxn : x = northPole n
    · exact Or.inl hxn
    · right
      obtain ⟨q, hq⟩ : ∃ q : Euc n, stereoFromFun q = x := by
        have hst := (stereoEquiv n).symm_apply_apply ⟨x, hxS⟩
        rw [show (stereoEquiv n).symm = stereoFrom n from rfl] at hst
        cases hval : stereoEquiv n ⟨x, hxS⟩ with
        | none =>
          rw [hval] at hst; exact False.elim (hxn (congr_arg Subtype.val hst.symm))
        | some q =>
          rw [hval] at hst; exact ⟨q, congr_arg Subtype.val hst⟩
      refine ⟨q, ?_, hq⟩
      rw [hQeq]; intro i; rw [hPeq] at hxP
      have hi := hxP i
      rw [← hq] at hi; dsimp only [v, s] at hi
      rw [stereoFromFun_hyperplane_iff, sub_self, zero_mul, zero_add, inner_smul_right] at hi
      linarith only [hi]

private lemma stereo_euclidSphere_roundSphere {n : ℕ} (hn : 1 ≤ n) (c : Euc n) {r : ℝ}
    (hr : 0 < r) :
    IsRoundSphere n n (stereoFromFun '' Metric.sphere c r) := by
  let a : Euc n := -c
  let b : ℝ := (1 + r ^ 2 - ‖c‖ ^ 2) / 2
  let s : ℝ := (r ^ 2 - ‖c‖ ^ 2 - 1) / 2
  let v : Fin 1 → Euc (n + 1) := fun _ => splitVec a b
  have hiff : ∀ u : Euc n, u ∈ Metric.sphere c r ↔
      inner ℝ (stereoFromFun u) (splitVec a b) = s := by
    intro u; rw [stereoFromFun_hyperplane_iff, mem_sphere_iff_norm]
    have hbs1 : b - s = 1 := by dsimp only [b, s]; ring
    have hbs2 : b + s = r ^ 2 - ‖c‖ ^ 2 := by dsimp only [b, s]; ring
    rw [hbs1, hbs2, one_mul]; dsimp only [a]; rw [inner_neg_right, mul_neg]
    have hsub := norm_sub_sq_real u c
    constructor <;> intro h
    · have h2 : ‖u - c‖ ^ 2 = r ^ 2 := by rw [h]
      linarith only [hsub, h2]
    · have h2 : ‖u - c‖ ^ 2 = r ^ 2 := by linarith only [hsub, h]
      nlinarith only [h2, hr, norm_nonneg (u - c)]
  let e₀ : Euc n := EuclideanSpace.single ⟨0, hn⟩ 1
  have he₀ : ‖e₀‖ = 1 := by rw [PiLp.norm_single, norm_one]
  let u₁ : Euc n := c + r • e₀
  let u₂ : Euc n := c - r • e₀
  have hu₁ : u₁ ∈ Metric.sphere c r := by
    rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hr, he₀, mul_one]
  have hu₂ : u₂ ∈ Metric.sphere c r := by
    rw [mem_sphere_iff_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_pos hr, he₀, mul_one]
  have hu₁₂ : u₁ ≠ u₂ := by
    intro h
    have hd : (2 * r) • e₀ = 0 := by
      have : u₁ - u₂ = (2 * r) • e₀ := by
        dsimp only [u₁, u₂]; ext i
        simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [← this, h, sub_self]
    have h0 := (smul_eq_zero.mp hd).resolve_left (ne_of_gt (by linarith only [hr]))
    rw [h0, norm_zero] at he₀; linarith only [he₀]
  have hv_ne' : splitVec a b ≠ 0 := by
    intro h0
    have hi := (hiff u₁).mp hu₁
    rw [h0, inner_zero_right] at hi
    have hc0 : c = 0 := by
      apply neg_eq_zero.mp; ext j
      have := congr_arg (fun w : Euc (n + 1) => w j.castSucc) h0
      simpa only [a, splitVec_castSucc, PiLp.zero_apply] using this
    have hb0 : b = 0 := by
      have := congr_arg (fun w : Euc (n + 1) => w (Fin.last n)) h0
      simpa only [splitVec_last, PiLp.zero_apply] using this
    dsimp only [b, s] at hb0 hi; linarith only [hb0, hi]
  have hli : LinearIndependent ℝ v := linearIndependent_unique_iff.mpr hv_ne'
  obtain ⟨P, hfP, hPeq⟩ := finrank_inter_hyperplanes hli (fun _ => (hiff u₁).mp hu₁)
  have hst_inj : Function.Injective (@stereoFromFun n) := fun p q hpq =>
    Option.some_injective _ ((stereoEquiv n).symm.injective (Subtype.ext hpq))
  refine ⟨P, by rw [hfP]; clear * - hn; omega, ?_,
    ⟨stereoFromFun u₁, ⟨u₁, hu₁, rfl⟩, stereoFromFun u₂, ⟨u₂, hu₂, rfl⟩,
      fun h => hu₁₂ (hst_inj h)⟩⟩
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨by rw [hPeq]; intro _; exact (hiff u).mp hu, stereoFromFun_mem_sph u⟩
  · rintro ⟨hxP, hxS⟩
    rw [hPeq] at hxP
    have hxn : x ≠ northPole n := by
      rintro rfl
      have hnp := hxP 0
      rw [← splitVec_northPole] at hnp; dsimp only [v, b, s] at hnp
      rw [inner_splitVec, inner_zero_left, zero_add, one_mul] at hnp; linarith only [hnp]
    have hst := (stereoEquiv n).symm_apply_apply ⟨x, hxS⟩
    rw [show (stereoEquiv n).symm = stereoFrom n from rfl] at hst
    cases hval : stereoEquiv n ⟨x, hxS⟩ with
    | none =>
      rw [hval] at hst; exact False.elim (hxn (congr_arg Subtype.val hst.symm))
    | some u =>
      rw [hval] at hst
      have hux : stereoFromFun u = x := congr_arg Subtype.val hst
      refine ⟨u, (hiff u).mpr ?_, hux⟩
      rw [hux]; exact hxP 0

private lemma stereo_roundHypersphere_cases {n : ℕ}
    {T : Set (Euc (n + 1))} (hT : IsRoundSphere n n T) :
    (∃ Q : AffineSubspace ℝ (Euc n), Module.finrank ℝ Q.direction = n - 1 ∧
      (Q : Set (Euc n)).Nonempty ∧ T = {northPole n} ∪ (stereoFromFun '' (Q : Set (Euc n)))) ∨
    (∃ (c : Euc n) (r : ℝ), 0 < r ∧ T = stereoFromFun '' Metric.sphere c r) := by
  rcases hT with ⟨P, hd, rfl, ⟨x₁, hx₁, x₂, hx₂, hx₁₂⟩⟩
  obtain ⟨w, s, hli, hPeq⟩ := affineSubspace_eq_inter_hyperplanes P ⟨x₁, hx₁.1⟩ hd
  let idx : Fin (n + 1 - n) := ⟨0, by omega⟩
  let a : Euc n := headVec (w idx)
  let b : ℝ := w idx (Fin.last n)
  let r₀ : ℝ := s idx
  have hw_eq : w idx = splitVec a b := (splitVec_head_last (w idx)).symm
  have hw_ne : w idx ≠ 0 := hli.ne_zero idx
  have hmemP : ∀ x : Euc (n + 1), x ∈ P ↔ inner ℝ x (splitVec a b) = r₀ := by
    intro x; change x ∈ (P : Set (Euc (n + 1))) ↔ _; rw [hPeq, ← hw_eq]
    exact ⟨fun h => h idx, fun h i => by
      have : i = idx := Fin.ext (by omega)
      rwa [this]⟩
  by_cases hbr : b = r₀
  · left
    have ha_ne : a ≠ 0 := by
      intro ha0
      have h1 : inner ℝ x₁ (splitVec 0 b) = b := by
        have ht := (hmemP x₁).mp hx₁.1
        rwa [ha0, ← hbr] at ht
      have h2 : inner ℝ x₂ (splitVec 0 b) = b := by
        have ht := (hmemP x₂).mp hx₂.1
        rwa [ha0, ← hbr] at ht
      have hb_ne : b ≠ 0 := fun hb0 => hw_ne (by
        rw [hw_eq, ha0, hb0]; ext i; refine Fin.lastCases ?_ ?_ i
        · simp only [splitVec_last, PiLp.zero_apply]
        · intro j; simp only [splitVec_castSucc, PiLp.zero_apply])
      have hl1 : x₁ (Fin.last n) = 1 := by
        rw [← splitVec_head_last x₁, inner_splitVec, inner_zero_right, zero_add] at h1
        exact mul_right_cancel₀ hb_ne (h1.trans (one_mul b).symm)
      have hl2 : x₂ (Fin.last n) = 1 := by
        rw [← splitVec_head_last x₂, inner_splitVec, inner_zero_right, zero_add] at h2
        exact mul_right_cancel₀ hb_ne (h2.trans (one_mul b).symm)
      exact hx₁₂ ((sph_eq_northPole_of_last_eq_one hx₁.2 hl1).trans
        (sph_eq_northPole_of_last_eq_one hx₂.2 hl2).symm)
    have hne_pt : ∃ x ∈ (P : Set (Euc (n + 1))) ∩ Sph n, x ≠ northPole n := by
      by_cases h1 : x₁ = northPole n
      · exact ⟨x₂, hx₂, fun h2 => hx₁₂ (h1.trans h2.symm)⟩
      · exact ⟨x₁, hx₁, h1⟩
    rcases hne_pt with ⟨x₀, hx₀, hx₀n⟩
    have hu₀ : ∃ u₀ : Euc n, stereoFromFun u₀ = x₀ := by
      have hst := (stereoEquiv n).symm_apply_apply ⟨x₀, hx₀.2⟩
      rw [show (stereoEquiv n).symm = stereoFrom n from rfl] at hst
      cases hval : stereoEquiv n ⟨x₀, hx₀.2⟩ with
      | none => rw [hval] at hst; exact False.elim (hx₀n (congr_arg Subtype.val hst.symm))
      | some u => rw [hval] at hst; exact ⟨u, congr_arg Subtype.val hst⟩
    rcases hu₀ with ⟨u₀, rfl⟩
    have hu₀_eq : inner ℝ u₀ a = b := by
      have ht := (hmemP (stereoFromFun u₀)).mp hx₀.1
      rw [stereoFromFun_hyperplane_iff, ← hbr, sub_self, zero_mul, zero_add] at ht
      linarith only [ht]
    have hli_a : LinearIndependent ℝ (fun _ : Fin 1 => a) := linearIndependent_unique_iff.mpr ha_ne
    obtain ⟨Q, hfQ, hQeq⟩ := finrank_inter_hyperplanes hli_a (fun _ => hu₀_eq)
    refine ⟨Q, hfQ, ⟨u₀, by rw [hQeq]; intro _; exact hu₀_eq⟩, ?_⟩
    ext x
    constructor
    · rintro ⟨hxP, hxS⟩
      by_cases hxn : x = northPole n
      · exact Or.inl hxn
      · right
        have hst := (stereoEquiv n).symm_apply_apply ⟨x, hxS⟩
        rw [show (stereoEquiv n).symm = stereoFrom n from rfl] at hst
        cases hval : stereoEquiv n ⟨x, hxS⟩ with
        | none => rw [hval] at hst; exact False.elim (hxn (congr_arg Subtype.val hst.symm))
        | some u =>
          rw [hval] at hst
          have hux : stereoFromFun u = x := congr_arg Subtype.val hst
          refine ⟨u, ?_, hux⟩
          rw [hQeq]; intro _
          have ht := (hmemP x).mp hxP
          rw [← hux, stereoFromFun_hyperplane_iff, ← hbr, sub_self, zero_mul, zero_add] at ht
          linarith only [ht]
    · rintro (rfl | ⟨u, hu, rfl⟩)
      · refine ⟨(hmemP (northPole n)).mpr ?_, northPole_mem_sph n⟩
        rw [← splitVec_northPole, inner_splitVec, inner_zero_left, zero_add, one_mul, hbr]
      · refine ⟨(hmemP (stereoFromFun u)).mpr ?_, stereoFromFun_mem_sph u⟩
        rw [hQeq] at hu
        have hu0 : inner ℝ u a = b := hu 0
        rw [stereoFromFun_hyperplane_iff, hbr, sub_self, zero_mul, zero_add, hu0, hbr]; ring
  · right
    have hd_ne : b - r₀ ≠ 0 := sub_ne_zero.mpr hbr
    let c : Euc n := (-(1 / (b - r₀))) • a
    have hsph_eq : ∀ u : Euc n,
        inner ℝ (stereoFromFun u) (splitVec a b) = r₀ ↔
          ‖u - c‖ ^ 2 = (b + r₀) / (b - r₀) + ‖c‖ ^ 2 := by
      intro u; rw [stereoFromFun_hyperplane_iff, norm_sub_sq_real]
      have huc : inner ℝ u c = -(1 / (b - r₀)) * inner ℝ u a := by
        dsimp only [c]; rw [inner_smul_right]
      rw [huc]
      constructor <;> intro h
      · field_simp
        linarith only [h]
      · have h1 : ((b + r₀) / (b - r₀) + ‖c‖ ^ 2) * (b - r₀) =
            b + r₀ + (b - r₀) * ‖c‖ ^ 2 := by field_simp
        have h2 : (‖u‖ ^ 2 - 2 * (-(1 / (b - r₀)) * inner ℝ u a) + ‖c‖ ^ 2) * (b - r₀) =
            (b - r₀) * ‖u‖ ^ 2 + 2 * inner ℝ u a + (b - r₀) * ‖c‖ ^ 2 := by field_simp; ring
        have hm : (‖u‖ ^ 2 - 2 * (-(1 / (b - r₀)) * inner ℝ u a) + ‖c‖ ^ 2) * (b - r₀) =
            ((b + r₀) / (b - r₀) + ‖c‖ ^ 2) * (b - r₀) := congr_arg (· * (b - r₀)) h
        linarith only [hm, h1, h2]
    have hnot_np : ∀ x ∈ (P : Set (Euc (n + 1))) ∩ Sph n, x ≠ northPole n := by
      rintro _ ⟨hxP, _⟩ rfl
      have := (hmemP (northPole n)).mp hxP
      rw [← splitVec_northPole, inner_splitVec, inner_zero_left, zero_add, one_mul] at this
      exact hbr this
    obtain ⟨u₁, hu₁⟩ : ∃ u : Euc n, stereoFromFun u = x₁ := by
      have hst := (stereoEquiv n).symm_apply_apply ⟨x₁, hx₁.2⟩
      rw [show (stereoEquiv n).symm = stereoFrom n from rfl] at hst
      cases hval : stereoEquiv n ⟨x₁, hx₁.2⟩ with
      | none => rw [hval] at hst; exact False.elim (hnot_np x₁ hx₁ (congr_arg Subtype.val hst.symm))
      | some u => rw [hval] at hst; exact ⟨u, congr_arg Subtype.val hst⟩
    obtain ⟨u₂, hu₂⟩ : ∃ u : Euc n, stereoFromFun u = x₂ := by
      have hst := (stereoEquiv n).symm_apply_apply ⟨x₂, hx₂.2⟩
      rw [show (stereoEquiv n).symm = stereoFrom n from rfl] at hst
      cases hval : stereoEquiv n ⟨x₂, hx₂.2⟩ with
      | none => rw [hval] at hst; exact False.elim (hnot_np x₂ hx₂ (congr_arg Subtype.val hst.symm))
      | some u => rw [hval] at hst; exact ⟨u, congr_arg Subtype.val hst⟩
    let R2 : ℝ := (b + r₀) / (b - r₀) + ‖c‖ ^ 2
    have hR1 : ‖u₁ - c‖ ^ 2 = R2 := (hsph_eq u₁).mp (hu₁.symm ▸ (hmemP x₁).mp hx₁.1)
    have hR2 : ‖u₂ - c‖ ^ 2 = R2 := (hsph_eq u₂).mp (hu₂.symm ▸ (hmemP x₂).mp hx₂.1)
    have hR2_pos : 0 < R2 := by
      by_cases h1 : u₁ = c
      · have h2 : u₂ ≠ c := fun h =>
          hx₁₂ (hu₁.symm.trans ((congr_arg stereoFromFun (h1.trans h.symm)).trans hu₂))
        rw [← hR2]; exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h2))
      · rw [← hR1]
        exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h1))
    refine ⟨c, Real.sqrt R2, Real.sqrt_pos.mpr hR2_pos, ?_⟩
    have hsqR : Real.sqrt R2 ^ 2 = R2 := Real.sq_sqrt (le_of_lt hR2_pos)
    ext x
    constructor
    · rintro ⟨hxP, hxS⟩
      have hxn := hnot_np x ⟨hxP, hxS⟩
      have hst := (stereoEquiv n).symm_apply_apply ⟨x, hxS⟩
      rw [show (stereoEquiv n).symm = stereoFrom n from rfl] at hst
      cases hval : stereoEquiv n ⟨x, hxS⟩ with
      | none => rw [hval] at hst; exact False.elim (hxn (congr_arg Subtype.val hst.symm))
      | some u =>
        rw [hval] at hst
        have hux : stereoFromFun u = x := congr_arg Subtype.val hst
        refine ⟨u, ?_, hux⟩
        rw [mem_sphere_iff_norm]
        have huR : ‖u - c‖ ^ 2 = R2 := (hsph_eq u).mp (hux.symm ▸ (hmemP x).mp hxP)
        nlinarith only [huR, hsqR, norm_nonneg (u - c), Real.sqrt_nonneg R2]
    · rintro ⟨u, hu, rfl⟩
      rw [mem_sphere_iff_norm] at hu
      refine ⟨(hmemP _).mpr ((hsph_eq u).mpr (by rw [hu, hsqR])), stereoFromFun_mem_sph u⟩

private noncomputable def stereoConj {n : ℕ} (g : Option (Euc n) → Option (Euc n)) :
    Sph n → Sph n :=
  fun x => stereoFrom n (g (stereoTo n x))

private lemma stereoConj_id (n : ℕ) : IsMobius n (stereoConj id) :=
  isMobius_congr (isMobius_id n) fun x => ((stereoEquiv n).symm_apply_apply x).symm

private lemma stereoConj_comp {n : ℕ} {g₁ g₂ : Option (Euc n) → Option (Euc n)}
    (h₁ : IsMobius n (stereoConj g₁)) (h₂ : IsMobius n (stereoConj g₂)) :
    IsMobius n (stereoConj (g₁ ∘ g₂)) :=
  isMobius_congr (isMobius_comp h₁ h₂) fun x => by
    dsimp only [stereoConj, Function.comp_apply]
    exact congr_arg (stereoFrom n ∘ g₁)
      ((stereoEquiv n).apply_symm_apply (g₂ (stereoTo n x)))

private noncomputable def optMap {n : ℕ} (h : Euc n → Euc n) :
    Option (Euc n) → Option (Euc n)
  | none => none
  | some u => some (h u)

private lemma isMobius_stereo_linIso {n : ℕ} (B : Euc n ≃ₗᵢ[ℝ] Euc n) :
    IsMobius n (stereoConj (optMap B)) := by
  let f : Euc (n + 1) →ₗ[ℝ] Euc (n + 1) :=
    { toFun := fun x => splitVec (B (headVec x)) (x (Fin.last n))
      map_add' := fun x y => by
        have hh : headVec (x + y) = headVec x + headVec y := by ext i; rfl
        rw [hh, map_add, PiLp.add_apply, splitVec_add]
      map_smul' := fun s x => by
        have hh : headVec (s • x) = s • headVec x := by ext i; rfl
        rw [hh, map_smul, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, splitVec_smul] }
  have hnorm : ∀ x : Euc (n + 1), ‖f x‖ = ‖x‖ := fun x => by
    have h1 : ‖f x‖ ^ 2 = ‖x‖ ^ 2 := by
      change ‖splitVec (B (headVec x)) (x (Fin.last n))‖ ^ 2 = ‖x‖ ^ 2
      rw [norm_sq_splitVec, B.norm_map, ← norm_sq_splitVec, splitVec_head_last]
    nlinarith only [h1, norm_nonneg (f x), norm_nonneg x]
  let fLI : Euc (n + 1) →ₗᵢ[ℝ] Euc (n + 1) := ⟨f, hnorm⟩
  let A : Euc (n + 1) ≃ₗᵢ[ℝ] Euc (n + 1) :=
    LinearIsometryEquiv.ofSurjective fLI (LinearMap.injective_iff_surjective.mp fLI.injective)
  refine isMobius_congr (isMobius_linIso A) fun x => ?_
  obtain ⟨p, rfl⟩ := (stereoEquiv n).symm.surjective x
  change linIsoSph A (stereoFrom n p) = stereoFrom n (optMap B (stereoTo n (stereoFrom n p)))
  have hsf : stereoTo n (stereoFrom n p) = p := (stereoEquiv n).apply_symm_apply p
  rw [hsf]; apply Subtype.ext
  cases p with
  | none =>
    change splitVec (B (headVec (northPole n))) (northPole n (Fin.last n)) = northPole n
    have hh : headVec (northPole n) = 0 := by
      ext i; change northPole n i.castSucc = 0
      simp only [northPole, PiLp.single_apply, if_neg i.castSucc_ne_last]
    have hl : northPole n (Fin.last n) = 1 := by
      simp only [northPole, PiLp.single_apply, if_true]
    rw [hh, map_zero, hl, splitVec_northPole]
  | some u =>
    change splitVec (B (headVec (stereoFromFun u))) (stereoFromFun u (Fin.last n)) =
      stereoFromFun (B u)
    have hh : headVec (stereoFromFun u) = (2 / (‖u‖ ^ 2 + 1)) • u := by
      ext i; change stereoFromFun u i.castSucc = _; simp only [stereoFromFun, splitVec_castSucc]
    rw [hh, map_smul]; simp only [stereoFromFun, splitVec_last, B.norm_map]

private noncomputable def flipLastIso (n : ℕ) : Euc (n + 1) ≃ₗᵢ[ℝ] Euc (n + 1) :=
  LinearIsometryEquiv.ofSurjective
    { toFun := fun x => splitVec (headVec x) (-x (Fin.last n))
      map_add' := fun x y => by
        have hh : headVec (x + y) = headVec x + headVec y := by ext i; rfl
        rw [hh, PiLp.add_apply, neg_add, splitVec_add]
      map_smul' := fun s x => by
        have hh : headVec (s • x) = s • headVec x := by ext i; rfl
        rw [hh, PiLp.smul_apply, smul_eq_mul, ← mul_neg, RingHom.id_apply, splitVec_smul]
      norm_map' := fun x => by
        change ‖splitVec (headVec x) (-x (Fin.last n))‖ = ‖x‖
        have h1 : ‖splitVec (headVec x) (-x (Fin.last n))‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [norm_sq_splitVec, neg_sq, ← norm_sq_splitVec, splitVec_head_last]
        nlinarith only [h1, norm_nonneg (splitVec (headVec x) (-x (Fin.last n))), norm_nonneg x] }
    (fun y => ⟨splitVec (headVec y) (-y (Fin.last n)), by
      have hh : headVec (splitVec (headVec y) (-y (Fin.last n))) = headVec y := by
        ext i; change splitVec _ _ i.castSucc = _; rw [splitVec_castSucc]
      change splitVec _ _ = y
      rw [hh, splitVec_last, neg_neg, splitVec_head_last]⟩)

private noncomputable def unitInvOpt (n : ℕ) : Option (Euc n) → Option (Euc n)
  | none => some 0
  | some u =>
      @ite _ (u = 0) (Classical.propDecidable _) none (some ((1 / ‖u‖ ^ 2) • u))

private lemma isMobius_stereo_unitInv (n : ℕ) :
    IsMobius n (stereoConj (unitInvOpt n)) := by
  refine isMobius_congr (isMobius_linIso (flipLastIso n)) fun x => ?_
  obtain ⟨p, rfl⟩ := (stereoEquiv n).symm.surjective x
  change linIsoSph (flipLastIso n) (stereoFrom n p) =
    stereoFrom n (unitInvOpt n (stereoTo n (stereoFrom n p)))
  have hsf : stereoTo n (stereoFrom n p) = p := (stereoEquiv n).apply_symm_apply p
  rw [hsf]; apply Subtype.ext
  cases p with
  | none =>
    change splitVec (headVec (northPole n)) (-northPole n (Fin.last n)) = stereoFromFun 0
    have hh : headVec (northPole n) = 0 := by
      ext i; change northPole n i.castSucc = 0
      simp only [northPole, PiLp.single_apply, if_neg i.castSucc_ne_last]
    have hl : northPole n (Fin.last n) = 1 := by
      simp only [northPole, PiLp.single_apply, if_true]
    rw [hh, hl]
    simp only [stereoFromFun, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_add, smul_zero, zero_sub, div_one]
  | some u =>
    dsimp only [unitInvOpt]
    have hh : headVec (stereoFromFun u) = (2 / (‖u‖ ^ 2 + 1)) • u := by
      ext i; change stereoFromFun u i.castSucc = _; simp only [stereoFromFun, splitVec_castSucc]
    split_ifs with hu0
    · subst hu0
      change splitVec (headVec (stereoFromFun 0)) (-stereoFromFun 0 (Fin.last n)) = northPole n
      rw [hh, smul_zero]
      simp only [stereoFromFun, splitVec_last, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_add, zero_sub, div_one, neg_neg, splitVec_northPole]
    · change splitVec (headVec (stereoFromFun u)) (-stereoFromFun u (Fin.last n)) =
        stereoFromFun ((1 / ‖u‖ ^ 2) • u)
      have hun : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu0)
      have hun_ne : ‖u‖ ^ 2 ≠ 0 := ne_of_gt hun
      have hnorm : ‖(1 / ‖u‖ ^ 2) • u‖ ^ 2 = 1 / ‖u‖ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; field_simp
      rw [hh]; dsimp only [stereoFromFun]; rw [splitVec_last, hnorm, smul_smul]; congr 1
      · congr 1; field_simp; ring
      · field_simp; ring

private lemma isMobius_stereo_smul {n : ℕ} {a : ℝ} (ha : 0 < a) :
    IsMobius n (stereoConj (optMap (fun u : Euc n => a • u))) := by
  by_cases ha1 : a = 1
  · subst ha1
    have heq : optMap (fun u : Euc n => (1 : ℝ) • u) = id := by
      ext p; cases p <;> simp only [optMap, one_smul, id_eq]
    rw [heq]; exact stereoConj_id n
  · let α : ℝ := (a + 1) / (a - 1)
    have ha_ne : a - 1 ≠ 0 := sub_ne_zero.mpr ha1
    have hα2 : α ^ 2 - 1 = 4 * a / (a - 1) ^ 2 := by
      dsimp only [α]; field_simp; ring
    let c : Euc (n + 1) := splitVec 0 α
    have hc2 : ‖c‖ ^ 2 = α ^ 2 := by
      dsimp only [c]; rw [norm_sq_splitVec, norm_zero, zero_pow two_ne_zero, zero_add]
    have hc : 1 < ‖c‖ := by
      have : 1 < ‖c‖ ^ 2 := by
        rw [hc2]
        have hp : 0 < 4 * a / (a - 1) ^ 2 :=
          div_pos (by linarith only [ha]) (sq_pos_of_ne_zero ha_ne)
        linarith only [hα2, hp]
      nlinarith only [this, norm_nonneg c]
    refine isMobius_congr
      (isMobius_comp (isMobius_orthInv hc) (isMobius_linIso (flipLastIso n))) fun x => ?_
    obtain ⟨p, rfl⟩ := (stereoEquiv n).symm.surjective x
    change orthInvSph c hc (linIsoSph (flipLastIso n) (stereoFrom n p)) =
      stereoFrom n (optMap (fun u : Euc n => a • u) (stereoTo n (stereoFrom n p)))
    have hsf : stereoTo n (stereoFrom n p) = p := (stereoEquiv n).apply_symm_apply p
    rw [hsf]; apply Subtype.ext
    cases p with
    | none =>
      change orthInvFun c (splitVec (headVec (northPole n)) (-northPole n (Fin.last n))) =
        northPole n
      have hfl : splitVec (headVec (northPole n)) (-northPole n (Fin.last n)) =
          splitVec 0 (-1) := by
        ext i; refine Fin.lastCases ?_ ?_ i
        · simp only [splitVec_last, northPole, PiLp.single_apply, if_true]
        · intro j
          rw [splitVec_castSucc, splitVec_castSucc]; change northPole n j.castSucc = 0
          simp only [northPole, PiLp.single_apply, if_neg j.castSucc_ne_last]
      rw [hfl, ← splitVec_northPole]; dsimp only [orthInvFun, c]
      rw [hc2, ← splitVec_sub, norm_sq_splitVec, sub_zero, norm_zero, zero_pow two_ne_zero,
        zero_add, ← splitVec_smul, smul_zero, ← splitVec_add, add_zero]
      congr 1
      have hap : α + 1 = 2 * a / (a - 1) := by dsimp only [α]; field_simp; ring
      have hap_ne : α + 1 ≠ 0 := by
        rw [hap]; exact div_ne_zero (ne_of_gt (by linarith only [ha])) ha_ne
      have : (-1 - α) ^ 2 = (α + 1) ^ 2 := by ring
      rw [this]; field_simp; ring
    | some u =>
      change orthInvFun c (splitVec (headVec (stereoFromFun u))
        (-stereoFromFun u (Fin.last n))) = stereoFromFun (a • u)
      have hden_pos : 0 < ‖u‖ ^ 2 + 1 := by nlinarith only [sq_nonneg ‖u‖]
      have hden_ne : ‖u‖ ^ 2 + 1 ≠ 0 := ne_of_gt hden_pos
      set s₁ : ℝ := 2 / (‖u‖ ^ 2 + 1); set s₂ : ℝ := (1 - ‖u‖ ^ 2) / (‖u‖ ^ 2 + 1)
      have hfl : splitVec (headVec (stereoFromFun u)) (-stereoFromFun u (Fin.last n)) =
          splitVec (s₁ • u) s₂ := by
        ext i; refine Fin.lastCases ?_ ?_ i
        · simp only [splitVec_last, stereoFromFun, s₂]; ring
        · intro j
          rw [splitVec_castSucc, splitVec_castSucc]; change stereoFromFun u j.castSucc = (s₁ • u) j
          simp only [stereoFromFun, splitVec_castSucc, s₁]
      rw [hfl]; dsimp only [orthInvFun, c, stereoFromFun]
      rw [hc2, ← splitVec_sub, sub_zero, norm_sq_splitVec, ← splitVec_smul, smul_smul,
        ← splitVec_add, zero_add, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have hd2 : s₁ ^ 2 * ‖u‖ ^ 2 + (s₂ - α) ^ 2 =
          4 * (a ^ 2 * ‖u‖ ^ 2 + 1) / ((a - 1) ^ 2 * (‖u‖ ^ 2 + 1)) := by
        dsimp only [s₁, s₂, α]; field_simp; ring
      have hd2_ne : a ^ 2 * ‖u‖ ^ 2 + 1 ≠ 0 := ne_of_gt (by nlinarith only [sq_nonneg (a * ‖u‖)])
      rw [hd2, hα2]
      have ht : 4 * a / (a - 1) ^ 2 /
          (4 * (a ^ 2 * ‖u‖ ^ 2 + 1) / ((a - 1) ^ 2 * (‖u‖ ^ 2 + 1))) =
          a * (‖u‖ ^ 2 + 1) / (a ^ 2 * ‖u‖ ^ 2 + 1) := by
        field_simp
      have hnau : ‖a • u‖ ^ 2 = a ^ 2 * ‖u‖ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      rw [ht, hnau]; congr 1
      · rw [smul_smul]; congr 1
        dsimp only [s₁]; field_simp
      · dsimp only [s₂, α]; field_simp; ring

private noncomputable def reflVecLin {n : ℕ} (v : Euc n) : Euc n →ₗ[ℝ] Euc n where
  toFun u := u - (2 * inner ℝ u v / ‖v‖ ^ 2) • v
  map_add' u₁ u₂ := by
    rw [inner_add_left, mul_add, add_div, add_smul]; ext i
    simp only [PiLp.sub_apply, PiLp.add_apply]; ring
  map_smul' s u := by
    rw [inner_smul_left, starRingEnd_apply, star_trivial, RingHom.id_apply]; ext i
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

private lemma reflVecLin_invol {n : ℕ} {v : Euc n} (hv : v ≠ 0) (u : Euc n) :
    reflVecLin v (reflVecLin v u) = u := by
  have hvn : ‖v‖ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos (norm_pos_iff.mpr hv))
  change (u - (2 * inner ℝ u v / ‖v‖ ^ 2) • v) -
    (2 * inner ℝ (u - (2 * inner ℝ u v / ‖v‖ ^ 2) • v) v / ‖v‖ ^ 2) • v = u
  rw [inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial,
    real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hvn, sub_sub, ← add_smul]
  have h0 : 2 * inner ℝ u v / ‖v‖ ^ 2 +
      2 * (inner ℝ u v - 2 * inner ℝ u v) / ‖v‖ ^ 2 = 0 := by ring
  rw [h0, zero_smul, sub_zero]

private lemma reflVecLin_norm {n : ℕ} {v : Euc n} (hv : v ≠ 0) (u : Euc n) :
    ‖reflVecLin v u‖ = ‖u‖ := by
  have hvn : ‖v‖ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos (norm_pos_iff.mpr hv))
  have hdef : reflVecLin v u = u - (2 * inner ℝ u v / ‖v‖ ^ 2) • v := rfl
  have hsq : ‖reflVecLin v u‖ ^ 2 = ‖u‖ ^ 2 := by
    set k : ℝ := 2 * inner ℝ u v / ‖v‖ ^ 2
    have h1 : ‖u - k • v‖ ^ 2 = ‖u‖ ^ 2 - 2 * (k * inner ℝ u v) + k ^ 2 * ‖v‖ ^ 2 := by
      rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have h2 : k ^ 2 * ‖v‖ ^ 2 = 2 * (k * inner ℝ u v) := by
      dsimp only [k]; field_simp
    rw [hdef, h1, h2]; ring
  nlinarith only [hsq, norm_nonneg (reflVecLin v u), norm_nonneg u]

private noncomputable def reflVecIso {n : ℕ} (v : Euc n) (hv : v ≠ 0) :
    Euc n ≃ₗᵢ[ℝ] Euc n :=
  LinearIsometryEquiv.ofSurjective ⟨reflVecLin v, reflVecLin_norm hv⟩
    (fun u => ⟨reflVecLin v u, reflVecLin_invol hv u⟩)

private lemma isMobius_stereo_add {n : ℕ} (v : Euc n) :
    IsMobius n (stereoConj (optMap (fun u : Euc n => u + v))) := by
  by_cases hv : v = 0
  · subst hv
    have heq : optMap (fun u : Euc n => u + 0) = id := by
      ext p; cases p <;> simp only [optMap, add_zero, id_eq]
    rw [heq]; exact stereoConj_id n
  · have hvn_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    have hvn : ‖v‖ ^ 2 ≠ 0 := ne_of_gt hvn_pos
    let w : Euc n := (2 / ‖v‖ ^ 2) • v
    have hw2 : ‖w‖ ^ 2 = 4 / ‖v‖ ^ 2 := by
      dsimp only [w]; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; field_simp; ring
    have hw_pos : 0 < ‖w‖ ^ 2 := by rw [hw2]; exact div_pos (by norm_num) hvn_pos
    let c : Euc (n + 1) := splitVec w 1
    have hc2 : ‖c‖ ^ 2 = ‖w‖ ^ 2 + 1 := by
      dsimp only [c]; rw [norm_sq_splitVec, one_pow]
    have hc : 1 < ‖c‖ := by nlinarith only [hc2, hw_pos, norm_nonneg c]
    let g_refl : Option (Euc n) → Option (Euc n) := optMap (reflVecIso v hv)
    have hg1 : IsMobius n (stereoConj g_refl) := isMobius_stereo_linIso (reflVecIso v hv)
    refine isMobius_congr (isMobius_comp (isMobius_orthInv hc) hg1) fun x => ?_
    obtain ⟨p, rfl⟩ := (stereoEquiv n).symm.surjective x
    change orthInvSph c hc (stereoFrom n (g_refl (stereoTo n (stereoFrom n p)))) =
      stereoFrom n (optMap (fun u : Euc n => u + v) (stereoTo n (stereoFrom n p)))
    have hsf : stereoTo n (stereoFrom n p) = p := (stereoEquiv n).apply_symm_apply p
    rw [hsf]; apply Subtype.ext
    cases p with
    | none =>
      change orthInvFun c (northPole n) = northPole n; rw [← splitVec_northPole]
      dsimp only [orthInvFun, c]
      rw [hc2, add_sub_cancel_right, ← splitVec_sub, sub_self, norm_sq_splitVec,
        zero_sub, norm_neg, zero_pow two_ne_zero, add_zero, div_self (ne_of_gt hw_pos),
        one_smul, ← splitVec_add, add_neg_cancel, add_zero]
    | some u =>
      let u₁ : Euc n := reflVecIso v hv u
      change orthInvFun c (stereoFromFun u₁) = stereoFromFun (u + v)
      have hu₁_eq : u₁ + (2 * (1 - inner ℝ u₁ w) / ‖w‖ ^ 2) • w = u + v := by
        have huw : inner ℝ u₁ w = -(2 * inner ℝ u v / ‖v‖ ^ 2) := by
          change inner ℝ (u - (2 * inner ℝ u v / ‖v‖ ^ 2) • v) ((2 / ‖v‖ ^ 2) • v) = _
          rw [inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial,
            inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq]
          field_simp; ring
        change (u - (2 * inner ℝ u v / ‖v‖ ^ 2) • v) +
          (2 * (1 - inner ℝ u₁ w) / ‖w‖ ^ 2) • ((2 / ‖v‖ ^ 2) • v) = u + v
        rw [huw, hw2, smul_smul, sub_eq_add_neg, add_assoc, ← neg_smul, ← add_smul]; congr 1
        have hc1 : -(2 * inner ℝ u v / ‖v‖ ^ 2) +
            2 * (1 - -(2 * inner ℝ u v / ‖v‖ ^ 2)) / (4 / ‖v‖ ^ 2) * (2 / ‖v‖ ^ 2) = 1 := by
          field_simp; ring
        rw [hc1, one_smul]
      set y : Euc (n + 1) := orthInvFun c (stereoFromFun u₁)
      have hyS : y ∈ Sph n := orthInvFun_mem_sph hc (stereoFromFun_mem_sph u₁)
      have hd1 : 0 < ‖u₁‖ ^ 2 + 1 := by nlinarith only [sq_nonneg ‖u₁‖]
      have hsub_ne : 0 < ‖stereoFromFun u₁ - c‖ ^ 2 :=
        sq_pos_of_pos (norm_pos_iff.mpr (orthInv_sub_ne_zero hc (stereoFromFun_mem_sph u₁)))
      set t : ℝ := ‖w‖ ^ 2 / ‖stereoFromFun u₁ - c‖ ^ 2
      have ht_pos : 0 < t := div_pos hw_pos hsub_ne
      have h1sub : 1 - y (Fin.last n) = t * (2 / (‖u₁‖ ^ 2 + 1)) := by
        dsimp only [y, orthInvFun, c, stereoFromFun]; rw [hc2, add_sub_cancel_right]
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, splitVec_last, smul_eq_mul]
        change 1 - (1 + t * ((‖u₁‖ ^ 2 - 1) / (‖u₁‖ ^ 2 + 1) - 1)) = t * (2 / (‖u₁‖ ^ 2 + 1))
        have hfr : (‖u₁‖ ^ 2 - 1) / (‖u₁‖ ^ 2 + 1) - 1 = -(2 / (‖u₁‖ ^ 2 + 1)) := by
          have := ne_of_gt hd1; field_simp; ring
        rw [hfr]; ring
      have hyn : y ≠ northPole n := by
        intro h; rw [h] at h1sub
        simp only [northPole, PiLp.single_apply, if_true, sub_self] at h1sub
        have : 0 < t * (2 / (‖u₁‖ ^ 2 + 1)) := mul_pos ht_pos (div_pos (by norm_num) hd1)
        linarith only [h1sub, this]
      have hto : stereoTo n ⟨y, hyS⟩ = some (u + v) := by
        dsimp only [stereoTo]; rw [if_neg hyn, h1sub]; congr 1
        have hhy : headVec y = (t * (2 / (‖u₁‖ ^ 2 + 1))) • u₁ + (1 - t) • w := by
          ext i; change y i.castSucc = _; dsimp only [y, orthInvFun, c, stereoFromFun]
          rw [hc2, add_sub_cancel_right]
          simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, splitVec_castSucc,
            smul_eq_mul]
          change w i + t * (2 / (‖u₁‖ ^ 2 + 1) * u₁ i - w i) = _; ring
        have hd_eq : ‖stereoFromFun u₁ - c‖ ^ 2 =
            ‖w‖ ^ 2 + (2 / (‖u₁‖ ^ 2 + 1)) * (2 - 2 * inner ℝ u₁ w) := by
          rw [norm_sub_sq_real, mem_sph_iff.mp (stereoFromFun_mem_sph u₁), one_pow, hc2]
          dsimp only [stereoFromFun, c]
          rw [inner_splitVec, inner_smul_left, starRingEnd_apply, star_trivial]
          have := ne_of_gt hd1; field_simp; ring
        have hrat : (1 - t) / (t * (2 / (‖u₁‖ ^ 2 + 1))) =
            2 * (1 - inner ℝ u₁ w) / ‖w‖ ^ 2 := by
          have h1t : (1 - t) / t = (‖stereoFromFun u₁ - c‖ ^ 2 - ‖w‖ ^ 2) / ‖w‖ ^ 2 := by
            dsimp only [t]
            rw [one_sub_div (ne_of_gt hsub_ne), div_div_div_cancel_right₀ (ne_of_gt hsub_ne)]
          have : (1 - t) / (t * (2 / (‖u₁‖ ^ 2 + 1))) =
              ((1 - t) / t) / (2 / (‖u₁‖ ^ 2 + 1)) := div_mul_eq_div_div _ _ _
          rw [this, h1t, hd_eq, add_sub_cancel_left]
          have := ne_of_gt hd1
          have := ne_of_gt hw_pos
          field_simp
        have htp_ne : t * (2 / (‖u₁‖ ^ 2 + 1)) ≠ 0 :=
          ne_of_gt (mul_pos ht_pos (div_pos (by norm_num) hd1))
        rw [hhy, smul_add, smul_smul, one_div_mul_cancel htp_ne, one_smul, smul_smul,
          one_div_mul_eq_div, hrat, hu₁_eq]
      have hst := (stereoEquiv n).symm_apply_apply ⟨y, hyS⟩
      change y = (stereoFrom n (some (u + v)) : Euc (n + 1)); rw [← hto]
      exact (congr_arg Subtype.val hst).symm

private noncomputable def sphereInvOpt {n : ℕ} (c : Euc n) (r : ℝ) :
    Option (Euc n) → Option (Euc n)
  | none => some c
  | some u =>
      @ite _ (u = c) (Classical.propDecidable _) none
        (some (c + (r ^ 2 / ‖u - c‖ ^ 2) • (u - c)))

private lemma isMobius_stereo_sphereInv {n : ℕ} (c : Euc n) {r : ℝ} (hr : 0 < r) :
    IsMobius n (stereoConj (sphereInvOpt c r)) := by
  let g₁ := optMap (fun u : Euc n => u + c)
  let g₂ := optMap (fun u : Euc n => r ^ 2 • u)
  let g₃ := unitInvOpt n
  let g₄ := optMap (fun u : Euc n => u + (-c))
  have hcomp : IsMobius n (stereoConj (g₁ ∘ g₂ ∘ g₃ ∘ g₄)) :=
    stereoConj_comp (isMobius_stereo_add c)
      (stereoConj_comp (isMobius_stereo_smul (sq_pos_of_pos hr))
        (stereoConj_comp (isMobius_stereo_unitInv n) (isMobius_stereo_add (-c))))
  have heq : g₁ ∘ g₂ ∘ g₃ ∘ g₄ = sphereInvOpt c r := by
    ext p
    cases p with
    | none =>
      simp only [Function.comp_apply, g₄, g₃, g₂, g₁, optMap, unitInvOpt, sphereInvOpt,
        smul_zero, zero_add]
    | some u =>
      dsimp only [Function.comp_apply, g₄, g₃, g₂, g₁, optMap, unitInvOpt, sphereInvOpt]
      rw [← sub_eq_add_neg]
      by_cases huc : u = c
      · rw [if_pos (sub_eq_zero.mpr huc), if_pos huc]
      · rw [if_neg (sub_ne_zero.mpr huc), if_neg huc]
        dsimp only [optMap]; rw [smul_smul, mul_one_div, add_comm]
  rwa [heq] at hcomp

/-- A Mobius embedding `S^n -> S^n` of equal dimensions is precisely a Mobius transformation of
`S^n`. -/
theorem isMobiusEmbedding_self_iff (n : ℕ) (f : Sph n → Sph n) :
    IsMobiusEmbedding n n f ↔ IsMobius n f := by
  constructor
  · rintro ⟨A, M, hM, hf⟩
    have hsurj : Function.Surjective A := LinearMap.injective_iff_surjective.mp A.injective
    let Ae : Euc (n + 1) ≃ₗᵢ[ℝ] Euc (n + 1) := LinearIsometryEquiv.ofSurjective A hsurj
    refine isMobius_congr (isMobius_comp hM (isMobius_linIso Ae)) fun x => ?_
    exact (hf x (linIsoSph Ae x) rfl).symm
  · intro hf
    refine ⟨LinearIsometry.id, f, hf, fun x y hy => ?_⟩
    have hxy : y = x := Subtype.ext hy
    rw [hxy]

private abbrev s3a_P : Type := Option (Euc 2)
private abbrev s3a_K : Type := s3a_P → Fin 5
private abbrev s3a_r (c : s3a_K) (u : Euc 2) (t : ℝ) : Fin 5 := c (some (t • u))
private lemma s3a_r1 (c : s3a_K) (u : Euc 2) : s3a_r c u 1 = c (some u) := by
  simp only [s3a_r, one_smul]
private def s3a_3 (c : s3a_K) (q : s3a_P) (a b d : Fin 5) : Prop := c q = a ∨ c q = b ∨ c q = d
private def s3a_L (c : s3a_K) (u : Euc 2) (a b d : Fin 5) : Prop :=
  ∀ t : ℝ, s3a_3 c (some (t • u)) a b d
private lemma s3a_fn {a b : Fin 5} (h : a.1 ≠ b.1) : a ≠ b := fun e => h (congr_arg Fin.val e)
private def s3a_D (a b c d e : Fin 5) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e
private lemma s3a_d5 {a b c d e : Fin 5} : a.1 ≠ b.1 ∧ a.1 ≠ c.1 ∧ a.1 ≠ d.1 ∧ a.1 ≠ e.1 ∧
    b.1 ≠ c.1 ∧ b.1 ≠ d.1 ∧ b.1 ≠ e.1 ∧ c.1 ≠ d.1 ∧ c.1 ≠ e.1 ∧ d.1 ≠ e.1 → s3a_D a b c d e
  | ⟨p, q, r, s, t, u, v, w, x, y⟩ => ⟨s3a_fn p, s3a_fn q, s3a_fn r, s3a_fn s, s3a_fn t,
      s3a_fn u, s3a_fn v, s3a_fn w, s3a_fn x, s3a_fn y⟩
private lemma s3a_43 {a b c d e} : s3a_D a b c d e → s3a_D a b c e d
  | ⟨p, q, r, s, t, u, v, w, x, y⟩ => ⟨p, q, s, r, t, v, u, x, w, y.symm⟩
private lemma s3a_21 {a b c d e} : s3a_D a b c d e → s3a_D a c b d e
  | ⟨p, q, r, s, t, u, v, w, x, y⟩ => ⟨q, p, r, s, t.symm, w, x, u, v, y⟩
private lemma s3a_df {a b c d e} : s3a_D a b c d e → s3a_D a d e b c
  | ⟨p, q, r, s, t, u, v, w, x, y⟩ => ⟨r, s, p, q, y, u.symm, w.symm, v.symm, x.symm, t⟩
private def s3a_pj {k : ℕ} (j : Fin k) : Fin 5 :=
  if j.1 = 0 then 0 else if j.1 = 1 then 1 else if j.1 = 2 then 2 else if j.1 = 3 then 3 else 4
private noncomputable def s3a_vc (x y : ℝ) : Euc 2 :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun i => if i = 0 then x else y
private noncomputable def s3a_e : Euc 2 := s3a_vc 1 0
private lemma s3a_ex {u v : Euc 2} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i; fin_cases i; exacts [h0, h1]
private lemma s3a_in (u v : Euc 2) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp only [RCLike.inner_apply, conj_trivial, mul_comm]
private lemma s3a_nq (u : Euc 2) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, s3a_in]; ring
private lemma s3a_un {u : Euc 2} (hu : ‖u‖ = 1) : u ≠ 0 :=
  fun h => zero_ne_one ((norm_zero (E := Euc 2)).symm.trans (h ▸ hu))
private lemma s3a_us {v : Euc 2} (hv : v ≠ 0) : ‖‖v‖⁻¹ • v‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
private lemma s3a_nm {u : Euc 2} (hu : ‖u‖ = 1) (t : ℝ) : ‖t • u‖ = |t| := by
  rw [norm_smul, Real.norm_eq_abs, hu, mul_one]
private lemma s3a_n1 : ‖s3a_e‖ = 1 := by
  have h : ‖s3a_e‖ ^ 2 = 1 := by rw [s3a_nq]; change (1 : ℝ) ^ 2 + 0 ^ 2 = 1; norm_num
  nlinarith [norm_nonneg s3a_e]
private def s3a_dt (u v : Euc 2) : ℝ := u 0 * v 1 - u 1 * v 0
private lemma s3a_ds {u v : Euc 2} (h : s3a_dt u v ≠ 0) : s3a_dt v u ≠ 0 :=
  fun e => h (by simp only [s3a_dt] at e ⊢; linarith)
private lemma s3a_t3 (v1 v2 : Euc 2) (a b1 b2 : ℝ) :
    s3a_dt (b1 • v2 - a • v1) (b2 • v2 - a • v1) = a * (b1 - b2) * s3a_dt v1 v2 := by
  simp only [s3a_dt, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
private lemma s3a_pr {u v : Euc 2} (hv : v ≠ 0) (hd : s3a_dt u v = 0) : ∃ t : ℝ, u = t • v := by
  have h2 : v 0 ^ 2 + v 1 ^ 2 ≠ 0 := by
    rw [← s3a_nq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  refine ⟨(u 0 * v 0 + u 1 * v 1) / (v 0 ^ 2 + v 1 ^ 2), s3a_ex ?_ ?_⟩
  · change u 0 = _ * v 0; symm; rw [div_mul_eq_mul_div, div_eq_iff h2]
    rw [s3a_dt] at hd; linear_combination -v 1 * hd
  · change u 1 = _ * v 1; symm; rw [div_mul_eq_mul_div, div_eq_iff h2]
    rw [s3a_dt] at hd; linear_combination v 0 * hd
private lemma s3a_cm {u1 u2 : Euc 2} (hd : s3a_dt u1 u2 ≠ 0) (a b : ℝ) :
    ∃ o : Euc 2, inner ℝ o u1 = a ∧ inner ℝ o u2 = b := by
  refine ⟨s3a_vc ((a * u2 1 - b * u1 1) / s3a_dt u1 u2)
    ((u1 0 * b - u2 0 * a) / s3a_dt u1 u2), ?_, ?_⟩ <;>
    (rw [s3a_in]; change _ / _ * _ + _ / _ * _ = _; field_simp; unfold s3a_dt; ring)
private lemma s3a_k3 {p1 p2 p3 : Euc 2} (hd : s3a_dt (p2 - p1) (p3 - p1) ≠ 0) :
    ∃ (o : Euc 2) (r : ℝ), 0 < r ∧ p1 ∈ Metric.sphere o r ∧
      p2 ∈ Metric.sphere o r ∧ p3 ∈ Metric.sphere o r := by
  obtain ⟨w, h2, h3⟩ := s3a_cm hd (‖p2 - p1‖ ^ 2 / 2) (‖p3 - p1‖ ^ 2 / 2)
  have d12 : p2 - p1 ≠ 0 := fun e => hd (by rw [e, s3a_dt]; simp only [PiLp.zero_apply]; ring)
  have hr : 0 < ‖w‖ := norm_pos_iff.mpr fun e => by
    rw [e, inner_zero_left] at h2; linarith [sq_pos_of_pos (norm_pos_iff.mpr d12)]
  have hm : ∀ {p}, inner ℝ w (p - p1) = ‖p - p1‖ ^ 2 / 2 → p ∈ Metric.sphere (p1 + w) ‖w‖ :=
    fun {p} hp => mem_sphere_iff_norm.mpr <| by
      have q : ‖p - (p1 + w)‖ ^ 2 = ‖w‖ ^ 2 := by
        rw [show p - (p1 + w) = p - p1 - w by abel, norm_sub_sq_real, real_inner_comm, hp]; ring
      nlinarith [norm_nonneg (p - (p1 + w))]
  exact ⟨p1 + w, ‖w‖, hr, by rw [mem_sphere_iff_norm, show p1 - (p1 + w) = -w by abel, norm_neg],
    hm h2, hm h3⟩
private lemma s3a_rp {u o : Euc 2} {r t : ℝ} (hu : ‖u‖ = 1) (hr : 0 ≤ r) :
    t • u ∈ Metric.sphere o r ↔ t ^ 2 - 2 * t * inner ℝ o u + (‖o‖ ^ 2 - r ^ 2) = 0 := by
  rw [mem_sphere_iff_norm, show ‖t • u - o‖ = r ↔ ‖t • u - o‖ ^ 2 = r ^ 2 from
    ⟨fun h => h ▸ rfl, fun h => by nlinarith [norm_nonneg (t • u - o)]⟩, norm_sub_sq_real,
    s3a_nm hu, sq_abs, inner_smul_left, starRingEnd_apply, star_trivial, real_inner_comm]
  exact ⟨fun h => by linarith, fun h => by linarith⟩
private lemma s3a_kc {u1 u2 : Euc 2} (hu1 : ‖u1‖ = 1) (hu2 : ‖u2‖ = 1) (hd : s3a_dt u1 u2 ≠ 0)
    {x1 x2 y1 y2 : ℝ} (hp : x1 * x2 = y1 * y2) (hne : x1 ≠ x2) : ∃ (o : Euc 2) (r : ℝ), 0 < r ∧
      x1 • u1 ∈ Metric.sphere o r ∧ x2 • u1 ∈ Metric.sphere o r ∧
      y1 • u2 ∈ Metric.sphere o r ∧ y2 • u2 ∈ Metric.sphere o r := by
  obtain ⟨o, o1, o2⟩ := s3a_cm hd ((x1 + x2) / 2) ((y1 + y2) / 2)
  let r := ‖x1 • u1 - o‖; have nn : 0 ≤ r := norm_nonneg _
  have r2 : r ^ 2 = ‖o‖ ^ 2 - x1 * x2 := by
    change ‖x1 • u1 - o‖ ^ 2 = _; rw [norm_sub_sq_real, s3a_nm hu1, sq_abs, inner_smul_left,
      starRingEnd_apply, star_trivial, real_inner_comm, o1]; ring
  have m2 : x2 • u1 ∈ Metric.sphere o r := by rw [s3a_rp hu1 nn, o1, r2]; ring
  have hr : 0 < r := lt_of_le_of_ne nn fun e => hne <| sub_eq_zero.mp <| (smul_eq_zero.mp (by
    rw [sub_smul, sub_eq_zero.mp (norm_eq_zero.mp e.symm), sub_eq_zero.mp
      (norm_eq_zero.mp ((mem_sphere_iff_norm.mp m2).trans e.symm)), sub_self])).resolve_right
    (s3a_un hu1)
  exact ⟨o, r, hr, mem_sphere_iff_norm.mpr rfl, m2,
    by rw [s3a_rp hu2 nn, o2, r2, hp]; ring, by rw [s3a_rp hu2 nn, o2, r2, hp]; ring⟩
private lemma s3a_rr {u o : Euc 2} {r t1 t2 : ℝ} (hu : ‖u‖ = 1) (hr : 0 < r)
    (h1 : t1 • u ∈ Metric.sphere o r) (h2 : t2 • u ∈ Metric.sphere o r) (hne : t1 ≠ t2) :
    ‖o‖ ^ 2 - r ^ 2 = t1 * t2 := by
  have e1 := (s3a_rp hu (le_of_lt hr)).mp h1; have e2 := (s3a_rp hu (le_of_lt hr)).mp h2
  have s := (mul_eq_zero.mp (show (t1 - t2) * (t1 + t2 - 2 * inner ℝ o u) = 0 by
    linarith)).resolve_left (sub_ne_zero.mpr hne)
  linear_combination e1 - t1 * s
private lemma s3a_ri {u o : Euc 2} {r : ℝ} (hu : ‖u‖ = 1) (hr : 0 < r)
    (hi : ‖o‖ ^ 2 - r ^ 2 < 0) : ∃ t1 t2 : ℝ, 0 < t1 ∧ t2 < 0 ∧
      t1 • u ∈ Metric.sphere o r ∧ t2 • u ∈ Metric.sphere o r := by
  let b := inner ℝ o u; have dp : 0 < b ^ 2 - (‖o‖ ^ 2 - r ^ 2) := by nlinarith [sq_nonneg b]
  let d := Real.sqrt (b ^ 2 - (‖o‖ ^ 2 - r ^ 2))
  have := Real.sq_sqrt (le_of_lt dp); have := Real.sqrt_pos.mpr dp
  refine ⟨b + d, b - d, by nlinarith, by nlinarith, ?_, ?_⟩ <;>
    rw [s3a_rp hu (le_of_lt hr)] <;> change _ - 2 * _ * b + _ = 0 <;> linarith
private def s3a_ls (p v : Euc 2) : Set s3a_P :=
  insert none (Set.range fun t : ℝ => some (p + t • v))
private def s3a_rs (u : Euc 2) : Set s3a_P := insert none (Set.range fun t : ℝ => some (t • u))
private def s3a_C (K : Set s3a_P) : Prop :=
  (∃ p v, v ≠ 0 ∧ K = s3a_ls p v) ∨ ∃ (o : Euc 2) (r : ℝ), 0 < r ∧ K = some '' Metric.sphere o r
private lemma s3a_rl {u : Euc 2} (hu : u ≠ 0) : s3a_C (s3a_rs u) :=
  Or.inl ⟨0, u, hu, by simp only [s3a_ls, s3a_rs, zero_add]⟩
private lemma s3a_rm (u : Euc 2) (t : ℝ) : some (t • u) ∈ s3a_rs u := Or.inr ⟨t, rfl⟩
private lemma s3a_r0 (u : Euc 2) : some 0 ∈ s3a_rs u :=
  Or.inr ⟨0, congr_arg some (zero_smul ℝ u)⟩
private lemma s3a_si : Function.Injective (@stereoFromFun 2) := fun u v h =>
  Option.some_injective _ ((stereoEquiv 2).symm.injective (Subtype.ext
    (h : ((stereoFrom 2 (some u) : Sph 2) : Euc 3) = stereoFrom 2 (some v))))
private lemma s3a_cs {K : Set s3a_P} (hK : s3a_C K) :
    IsRoundSphere 2 2 ((fun q => ((stereoFrom 2 q : Sph 2) : Euc 3)) '' K) := by
  rcases hK with ⟨p, v, hv, rfl⟩ | ⟨o, r, hr, rfl⟩
  · let Q := AffineSubspace.mk' p (Submodule.span ℝ {v})
    convert stereo_hyperplane_roundSphere Q le_rfl
      (by rw [AffineSubspace.direction_mk', finrank_span_singleton hv])
      ⟨p, AffineSubspace.self_mem_mk' p _⟩ using 1
    ext x; exact ⟨by
      rintro ⟨_, rfl | ⟨t, rfl⟩, rfl⟩
      · exact Or.inl rfl
      · refine Or.inr ⟨p + t • v, ?_, rfl⟩; change p + t • v ∈ Q
        rw [AffineSubspace.mem_mk', vsub_eq_sub, add_sub_cancel_left]
        exact Submodule.mem_span_singleton.mpr ⟨t, rfl⟩, by
      rintro (rfl | ⟨u, hu, rfl⟩)
      · exact ⟨none, Or.inl rfl, rfl⟩
      · obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp (AffineSubspace.mem_mk'.mp hu)
        exact ⟨some u, Or.inr ⟨t, by dsimp only; rw [ht, vsub_eq_sub, add_sub_cancel]⟩, rfl⟩⟩
  · convert stereo_euclidSphere_roundSphere (by norm_num : 1 ≤ 2) o hr using 1
    ext x; exact ⟨by rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨u, hu, rfl⟩,
      by rintro ⟨u, hu, rfl⟩; exact ⟨some u, ⟨u, hu, rfl⟩, rfl⟩⟩
private lemma s3a_zs {C : Set (Euc 3)} (hC : IsRoundSphere 2 2 C) :
    s3a_C {q | ((stereoFrom 2 q : Sph 2) : Euc 3) ∈ C} := by
  rcases stereo_roundHypersphere_cases hC with ⟨Q, fQ, ⟨p, hp⟩, rfl⟩ | ⟨o, r, hr, rfl⟩
  · obtain ⟨⟨v, vQ⟩, vn, sp⟩ := finrank_eq_one_iff'.mp fQ
    refine Or.inl ⟨p, v, fun h => vn (Subtype.ext h), Set.ext fun q => ?_⟩
    cases q with
    | none => exact ⟨fun _ => Or.inl rfl, fun _ => Or.inl rfl⟩
    | some u =>
      refine ⟨fun h => Or.inr ?_, fun h => Or.inr ?_⟩
      · rcases h with h | ⟨w, hw, e⟩
        · exact False.elim (stereoFromFun_ne_northPole u h)
        · obtain ⟨t, ht⟩ := sp ⟨w - p, AffineSubspace.vsub_mem_direction hw hp⟩
          refine ⟨t, congr_arg some ?_⟩
          rw [← s3a_si e, ← add_sub_cancel p w]
          exact congr_arg (p + ·) (Subtype.ext_iff.mp ht)
      · rcases h with h | ⟨t, e⟩
        · cases h
        · refine ⟨u, ?_, rfl⟩; rw [← Option.some_injective _ e, add_comm, ← vadd_eq_add]
          exact AffineSubspace.vadd_mem_of_mem_direction (Q.direction.smul_mem t vQ) hp
  · refine Or.inr ⟨o, r, hr, Set.ext fun q => ?_⟩
    cases q with
    | none => exact ⟨fun ⟨u, _, e⟩ => False.elim (stereoFromFun_ne_northPole u e),
        fun ⟨_, _, e⟩ => by cases e⟩
    | some u => exact ⟨fun ⟨w, hw, e⟩ => ⟨w, hw, congr_arg some (s3a_si e)⟩,
        fun ⟨w, hw, e⟩ => ⟨w, hw, congr_arg _ (Option.some_injective _ e)⟩⟩
private lemma s3a_ci {K : Set s3a_P} (hK : s3a_C K) (h0 : some 0 ∈ K) (hi : none ∈ K) :
    ∃ u : Euc 2, ‖u‖ = 1 ∧ K = s3a_rs u := by
  rcases hK with ⟨p, v, hv, rfl⟩ | ⟨_, _, _, rfl⟩
  · rcases h0 with h | ⟨t0, ht0⟩
    · cases h
    · have hp : p = (-t0) • v := by
        rw [← add_sub_cancel_right p (t0 • v), Option.some_injective _ ht0, zero_sub, neg_smul]
      refine ⟨‖v‖⁻¹ • v, s3a_us hv, Set.ext fun q => ⟨?_, ?_⟩⟩
      · rintro (rfl | ⟨t, rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨(t - t0) * ‖v‖, congr_arg some (by
            rw [hp, smul_smul, mul_inv_cancel_right₀ (norm_ne_zero_iff.mpr hv), ← add_smul]; congr 1
            ring)⟩
      · rintro (rfl | ⟨s, rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨t0 + s * ‖v‖⁻¹, congr_arg some (by
            rw [hp, ← add_smul, smul_smul, neg_add_cancel_left])⟩
  · rcases hi with ⟨_, _, h⟩; cases h
private lemma s3a_mi {g : s3a_P → s3a_P} (hg : IsMobius 2 (stereoConj g)) :
    ∃ g', IsMobius 2 (stereoConj g') ∧ Function.LeftInverse g' g := by
  obtain ⟨M', hM', l, _⟩ := isMobius_inv hg
  have es : ∀ y, stereoFrom 2 (stereoTo 2 y) = y := (stereoEquiv 2).symm_apply_apply
  refine ⟨stereoTo 2 ∘ M' ∘ stereoFrom 2, isMobius_congr hM' fun x => by
    simp only [stereoConj, Function.comp_apply, es], fun q => ?_⟩
  have eq : ∀ p, stereoTo 2 (stereoFrom 2 p) = p := (stereoEquiv 2).apply_symm_apply
  have h := l (stereoFrom 2 q); simp only [stereoConj, Function.comp_apply, eq] at h ⊢; rw [h, eq]
private lemma s3a_ml {g : s3a_P → s3a_P} (hg : IsMobius 2 (stereoConj g))
    {K : Set s3a_P} (hK : s3a_C K) : s3a_C (g '' K) := by
  convert s3a_zs (isMobius_maps_roundSphere hg (s3a_cs hK)) using 1
  have eq : ∀ p, stereoTo 2 (stereoFrom 2 p) = p := (stereoEquiv 2).apply_symm_apply
  ext q; exact ⟨by rintro ⟨p, hp, rfl⟩; exact ⟨_, ⟨p, hp, rfl⟩, by simp only [stereoConj, eq]⟩,
    by rintro ⟨_, ⟨p, hp, r⟩, e⟩; rw [← Subtype.ext r] at e; simp only [stereoConj, eq] at e
       exact ⟨p, hp, (stereoEquiv 2).symm.injective (Subtype.ext e)⟩⟩
private def s3a_N (c : s3a_K) : Prop := ∀ K, s3a_C K → ∀ q1 ∈ K, ∀ q2 ∈ K, ∀ q3 ∈ K,
  ∀ q4 ∈ K, c q1 ≠ c q2 → c q1 ≠ c q3 → c q2 ≠ c q3 → s3a_3 c q4 (c q1) (c q2) (c q3)
private lemma s3a_f3 {c : s3a_K} (hc : s3a_N c) {K : Set s3a_P} (hK : s3a_C K)
    {q1 q2 q3 q : s3a_P} (h1 : q1 ∈ K) (h2 : q2 ∈ K) (h3 : q3 ∈ K) (hq : q ∈ K) {i1 i2 i3 : Fin 5}
    (c1 : c q1 = i1) (c2 : c q2 = i2) (c3 : c q3 = i3) (d1 : i1 ≠ i2) (d2 : i1 ≠ i3)
    (d3 : i2 ≠ i3) : s3a_3 c q i1 i2 i3 := by
  have m := hc K hK q1 h1 q2 h2 q3 h3 q hq (c1.symm ▸ c2.symm ▸ d1) (c1.symm ▸ c3.symm ▸ d2)
    (c2.symm ▸ c3.symm ▸ d3)
  unfold s3a_3 at m ⊢; rwa [c1, c2, c3] at m
private lemma s3a_fs {c : s3a_K} (hc : s3a_N c) {o : Euc 2} {r : ℝ} (hr : 0 < r)
    {p1 p2 p3 p : Euc 2} (h1 : p1 ∈ Metric.sphere o r) (h2 : p2 ∈ Metric.sphere o r)
    (h3 : p3 ∈ Metric.sphere o r) (hp : p ∈ Metric.sphere o r) {i1 i2 i3 : Fin 5}
    (c1 : c (some p1) = i1) (c2 : c (some p2) = i2) (c3 : c (some p3) = i3) (d1 : i1 ≠ i2)
    (d2 : i1 ≠ i3) (d3 : i2 ≠ i3) : s3a_3 c (some p) i1 i2 i3 :=
  s3a_f3 hc (Or.inr ⟨o, r, hr, rfl⟩) ⟨_, h1, rfl⟩ ⟨_, h2, rfl⟩ ⟨_, h3, rfl⟩ ⟨_, hp, rfl⟩
    c1 c2 c3 d1 d2 d3
private lemma s3a_fm {c : s3a_K} (hc : s3a_N c) {g : s3a_P → s3a_P}
    (hg : IsMobius 2 (stereoConj g)) : s3a_N (c ∘ g) :=
  fun _ hK q1 h1 q2 h2 q3 h3 q4 h4 => hc _ (s3a_ml hg hK) _ ⟨q1, h1, rfl⟩ _ ⟨q2, h2, rfl⟩
    _ ⟨q3, h3, rfl⟩ _ ⟨q4, h4, rfl⟩
private lemma s3a_sm (d : Euc 2) (hd : d ≠ 0) :
    ∃ f : Euc 2 →ₗ[ℝ] Euc 2, IsMobius 2 (stereoConj (optMap f)) ∧ f d = s3a_e := by
  have hn := norm_pos_iff.mpr hd; let u := ‖d‖⁻¹ • d; have hu : ‖u‖ = 1 := s3a_us hd
  obtain ⟨B, Bu⟩ : ∃ B : Euc 2 ≃ₗᵢ[ℝ] Euc 2, B u = s3a_e :=
    if e : u = s3a_e then ⟨LinearIsometryEquiv.refl ℝ _, e⟩ else by
      have ne := sub_ne_zero.mpr e; refine ⟨reflVecIso (u - s3a_e) ne, ?_⟩
      change u - (2 * inner ℝ u (u - s3a_e) / ‖u - s3a_e‖ ^ 2) • (u - s3a_e) = s3a_e
      rw [show 2 * inner ℝ u (u - s3a_e) = ‖u - s3a_e‖ ^ 2 by
        rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, hu, s3a_n1]; ring,
        div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr ne)), one_smul, sub_sub_cancel]
  have fg : optMap (‖d‖⁻¹ • ·) ∘ optMap B = optMap (‖d‖⁻¹ • B.toLinearMap) := by
    funext q; cases q <;> rfl
  refine ⟨‖d‖⁻¹ • B.toLinearMap, fg ▸ stereoConj_comp
    (isMobius_stereo_smul (inv_pos.mpr hn)) (isMobius_stereo_linIso B), ?_⟩
  change ‖d‖⁻¹ • B d = s3a_e
  have du : d = ‖d‖ • u := (smul_inv_smul₀ (ne_of_gt hn) d).symm
  rw [show B d = ‖d‖ • s3a_e by conv_lhs => rw [du]; rw [map_smul, Bu],
    inv_smul_smul₀ (ne_of_gt hn)]
private lemma s3a_m3 {q0 q1 q2 : s3a_P} (d01 : q0 ≠ q1) (d02 : q0 ≠ q2) (d12 : q1 ≠ q2) :
    ∃ g, IsMobius 2 (stereoConj g) ∧ g q0 = some 0 ∧ g q1 = none ∧ g q2 = some s3a_e := by
  obtain ⟨g1, hg1, h1⟩ : ∃ g1, IsMobius 2 (stereoConj g1) ∧ g1 q1 = none := match q1 with
    | none => ⟨id, stereoConj_id 2, rfl⟩
    | some p => ⟨sphereInvOpt p 1, isMobius_stereo_sphereInv p one_pos, by
        simp only [sphereInvOpt, sub_self, if_true]⟩
  obtain ⟨_, _, l1⟩ := s3a_mi hg1
  cases e0 : g1 q0 with
  | none => exact False.elim (d01 (l1.injective (e0.trans h1.symm)))
  | some p0 => cases e2 : g1 q2 with
    | none => exact False.elim (d12.symm (l1.injective (e2.trans h1.symm)))
    | some p2 =>
      obtain ⟨f, hf, hfd⟩ := s3a_sm (p2 - p0) (sub_ne_zero.mpr fun e =>
        d02 (l1.injective (e0.trans (e ▸ e2.symm))))
      exact ⟨optMap f ∘ optMap (· + -p0) ∘ g1,
        stereoConj_comp hf (stereoConj_comp (isMobius_stereo_add (-p0)) hg1),
        by simp only [Function.comp_apply, e0, optMap, add_neg_cancel, map_zero],
        by simp only [Function.comp_apply, h1, optMap],
        by simp only [Function.comp_apply, e2, optMap, ← sub_eq_add_neg, hfd]⟩
private lemma s3a_mx {u1 : Euc 2} (hu1 : ‖u1‖ = 1) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a ≠ b) : ∃ τ, IsMobius 2 (stereoConj τ) ∧ τ (some (b • u1)) = none ∧
      τ none = some ((b / a) • s3a_e) ∧
      ∀ t : ℝ, t ≠ b → τ (some (t • u1)) = some (((t - a) * b / ((t - b) * a)) • s3a_e) := by
  have ab := sub_ne_zero.mpr hab; let k := a / (-b * (a - b))
  have hk : k ≠ 0 := div_ne_zero ha (mul_ne_zero (neg_ne_zero.mpr hb) ab)
  obtain ⟨f, hf, fk⟩ := s3a_sm (k • u1) (smul_ne_zero hk (s3a_un hu1))
  have fm : ∀ m : ℝ, f (m • u1) = (m / k) • s3a_e := fun m => by
    rw [show m • u1 = (m / k) • (k • u1) by rw [smul_smul, div_mul_cancel₀ _ hk], map_smul, fk]
  refine ⟨optMap f ∘ optMap (· + -((a - b)⁻¹ • u1)) ∘ unitInvOpt 2 ∘ optMap (· + -(b • u1)),
    stereoConj_comp hf (stereoConj_comp (isMobius_stereo_add _)
      (stereoConj_comp (isMobius_stereo_unitInv 2) (isMobius_stereo_add _))),
    by simp only [Function.comp_apply, optMap, add_neg_cancel, unitInvOpt, if_true],
    ?_, fun t htb => ?_⟩
  · simp only [Function.comp_apply, optMap, unitInvOpt, zero_add, ← neg_smul, fm]
    congr 2; dsimp only [k]; field_simp
  · have ts := sub_ne_zero.mpr htb
    simp only [Function.comp_apply, optMap, show t • u1 + -(b • u1) = (t - b) • u1 by
      rw [← sub_eq_add_neg, sub_smul], unitInvOpt, if_neg (smul_ne_zero ts (s3a_un hu1))]
    rw [s3a_nm hu1, sq_abs, smul_smul, ← neg_smul, ← add_smul, fm]
    congr 2; dsimp only [k]; field_simp; ring
private structure s3a_A (c : s3a_K) (u1 u2 : Euc 2) (i0 i1 i2 i3 i4 : Fin 5) : Prop where
  nf : s3a_N c
  dist : s3a_D i0 i1 i2 i3 i4
  nu1 : ‖u1‖ = 1
  nu2 : ‖u2‖ = 1
  det : s3a_dt u1 u2 ≠ 0
  c0 : c (some 0) = i0
  ci : c none = i0
  l1 : s3a_L c u1 i0 i3 i4
  l2 : s3a_L c u2 i0 i1 i2
  e1 : ∃ y : ℝ, s3a_r c u2 y = i1
  e2 : ∃ y : ℝ, s3a_r c u2 y = i2
  opp : ∃ x3 x4 : ℝ, x3 * x4 < 0 ∧ s3a_r c u1 x3 = i3 ∧ s3a_r c u1 x4 = i4
private lemma s3a_pk {x a b c d e : Fin 5} (h1 : x = a ∨ x = b ∨ x = c)
    (h2 : x = d ∨ x = a ∨ x = e) (bd : b ≠ d) (be : b ≠ e) (cd : c ≠ d) (ce : c ≠ e) : x = a := by
  rcases h1 with rfl | rfl | rfl
  · rfl
  · exact h2.elim (fun h => False.elim (bd h)) fun o => o.elim id fun h => False.elim (be h)
  · exact h2.elim (fun h => False.elim (cd h)) fun o => o.elim id fun h => False.elim (ce h)
private lemma s3a_nr {c : s3a_K} (sj : Function.Surjective c) (nf : s3a_N c) :
    ∃ c' u1 u2 i0 i1 i2 i3 i4, s3a_A c' u1 u2 i0 i1 i2 i3 i4 := by
  obtain ⟨z0, hz0⟩ := sj 0; obtain ⟨z3, hz3⟩ := sj 3; obtain ⟨z4, hz4⟩ := sj 4
  have fn : ∀ {a b : Fin 5}, a.1 ≠ b.1 → ∀ {p q}, c p = a → c q = b → p ≠ q :=
    fun {_ _} h {_ _} ca cb e => s3a_fn h (ca.symm.trans ((congr_arg c e).trans cb))
  obtain ⟨g0, hg0, h0, h3, h4⟩ := s3a_m3 (fn (by norm_num) hz0 hz3) (fn (by norm_num) hz0 hz4)
    (fn (by norm_num) hz3 hz4)
  obtain ⟨g0', hg0', l0⟩ := s3a_mi hg0; let c1 : s3a_K := c ∘ g0'; have nf1 := s3a_fm nf hg0'
  have cg : ∀ q, c1 (g0 q) = c q := fun q => congr_arg c (l0 q)
  have c0 : c1 (some 0) = 0 := h0 ▸ (cg z0).trans hz0
  have c3 : c1 none = 3 := h3 ▸ (cg z3).trans hz3
  have c4 : c1 (some s3a_e) = 4 := h4 ▸ (cg z4).trans hz4
  have fin : ∀ j : Fin 5, j.1 ≠ 3 ∧ j.1 ≠ 0 ∧ j.1 ≠ 4 → ∃ p : Euc 2, c1 (some p) = j ∧ p 1 ≠ 0 :=
    fun j ⟨j3, j0, j4⟩ => by
      obtain ⟨z, hz⟩ := sj j
      cases hg : g0 z with
      | none => exact False.elim (s3a_fn j3 ((hz.symm.trans (cg z).symm).trans (hg ▸ c3)))
      | some p =>
        have hp : c1 (some p) = j := hg ▸ (cg z).trans hz
        refine ⟨p, hp, fun y0 => ?_⟩
        have pe : p 0 • s3a_e = p := s3a_ex (by change p 0 * 1 = p 0; ring)
          (by change p 0 * 0 = p 1; rw [y0, mul_zero])
        rcases s3a_f3 nf1 (s3a_rl (s3a_un s3a_n1)) (s3a_r0 s3a_e) (Or.inl rfl)
          (Or.inr ⟨1, congr_arg some (one_smul ℝ s3a_e)⟩) (pe ▸ s3a_rm s3a_e (p 0))
          c0 c3 c4 (s3a_fn (by norm_num)) (s3a_fn (by norm_num)) (s3a_fn (by norm_num)) with
          e | e | e
        · exact s3a_fn j0 (hp.symm.trans e)
        · exact s3a_fn j3 (hp.symm.trans e)
        · exact s3a_fn j4 (hp.symm.trans e)
  obtain ⟨p1, hp1, y1⟩ := fin 1 (by norm_num); obtain ⟨p2, hp2, y2⟩ := fin 2 (by norm_num)
  let G0 := ∃ (p0 v w3 w4 : Euc 2) (r1 r2 : ℝ) (i1 i2 i3 i4 : Fin 5),
    s3a_D 3 i1 i2 i3 i4 ∧ v ≠ 0 ∧ c1 (some (p0 + r1 • v)) = i1 ∧ c1 (some (p0 + r2 • v)) = i2 ∧
    c1 (some w3) = i3 ∧ c1 (some w4) = i4 ∧ s3a_dt (w3 - p0) v < 0 ∧ 0 < s3a_dt (w4 - p0) v
  obtain ⟨p0, v, w3, w4, r1, r2, i1, i2, i3, i4, hd, hv, a1, a2, c3w, c4w, d3, d4⟩ : G0 := by
    by_cases hs : p1 1 * p2 1 < 0
    · have mk : ∀ {q3 q4 : Euc 2} {j3 j4}, s3a_D 3 0 4 j3 j4 → c1 (some q3) = j3 →
          c1 (some q4) = j4 → 0 < q3 1 → q4 1 < 0 → G0 := fun {q3 q4 j3 j4} dd a b g l =>
        ⟨0, s3a_e, q3, q4, 0, 1, 0, 4, j3, j4, dd, s3a_un s3a_n1,
          by simp only [zero_smul, add_zero, c0], by simp only [one_smul, zero_add, c4], a, b,
          by rw [sub_zero, s3a_dt]; change q3 0 * 0 - q3 1 * 1 < 0; linarith,
          by rw [sub_zero, s3a_dt]; change 0 < q4 0 * 0 - q4 1 * 1; linarith⟩
      exact (lt_or_gt_of_ne y1).elim (fun l => mk (s3a_d5 (by norm_num)) hp2 hp1 (by nlinarith) l)
        fun g => mk (s3a_d5 (by norm_num)) hp1 hp2 g (by nlinarith)
    · have pr : 0 < p1 1 * p2 1 := lt_of_le_of_ne (le_of_not_gt hs) (mul_ne_zero y1 y2).symm
      have vs : ∀ {q : Euc 2}, q 1 ≠ 0 → q - s3a_e ≠ 0 := fun {q} qy e => qy <| by
        have h := congr_arg (fun w : Euc 2 => w 1) e
        change q 1 - 0 = 0 at h; linarith
      have dn : s3a_dt (p2 - s3a_e) (p1 - s3a_e) ≠ 0 := fun d0 => by
        obtain ⟨t, ht⟩ := s3a_pr (vs y1) d0
        rcases s3a_f3 nf1 (Or.inl ⟨s3a_e, p1 - s3a_e, vs y1, rfl⟩) (Or.inl rfl)
          (Or.inr ⟨0, by dsimp only; rw [zero_smul, add_zero]⟩)
          (Or.inr ⟨1, by dsimp only; rw [one_smul, add_sub_cancel]⟩)
          (Or.inr ⟨t, congr_arg some (by rw [← ht, add_sub_cancel])⟩) c3 c4 hp1
          (s3a_fn (by norm_num)) (s3a_fn (by norm_num)) (s3a_fn (by norm_num)) with e | e | e <;>
          exact s3a_fn (by norm_num) (hp2.symm.trans e)
      obtain ⟨q1, q2, j1, j2, dd, cq1, cq2, qy, sg⟩ :
          ∃ (q1 q2 : Euc 2) (j1 j2 : Fin 5), s3a_D 3 j1 4 0 j2 ∧ c1 (some q1) = j1 ∧
            c1 (some q2) = j2 ∧ q1 1 ≠ 0 ∧ 0 < q1 1 * s3a_dt (q2 - s3a_e) (q1 - s3a_e) :=
        (lt_or_gt_of_ne (mul_ne_zero y1 dn)).elim
          (fun l => ⟨p2, p1, 2, 1, s3a_d5 (by norm_num), hp2, hp1, y2, by
            have : s3a_dt (p1 - s3a_e) (p2 - s3a_e) = -s3a_dt (p2 - s3a_e) (p1 - s3a_e) := by
              simp only [s3a_dt]; ring
            rw [this]; nlinarith [sq_pos_of_ne_zero y1]⟩)
          (fun g => ⟨p1, p2, 1, 2, s3a_d5 (by norm_num), hp1, hp2, y1, g⟩)
      have d0v : s3a_dt (0 - s3a_e) (q1 - s3a_e) = -q1 1 := by
        rw [s3a_dt]; change (0 - 1) * (q1 1 - 0) - (0 - 0) * _ = _; ring
      have mk : ∀ {a b : Euc 2} {j3 j4}, s3a_D 3 j1 4 j3 j4 → c1 (some a) = j3 →
          c1 (some b) = j4 → s3a_dt (a - s3a_e) (q1 - s3a_e) < 0 →
          0 < s3a_dt (b - s3a_e) (q1 - s3a_e) → G0 := fun {a b j3 j4} d' ca cb l g =>
        ⟨s3a_e, q1 - s3a_e, a, b, 1, 0, j1, 4, j3, j4, d', vs qy,
          by simp only [one_smul, add_sub_cancel, cq1], by simp only [zero_smul, add_zero, c4],
          ca, cb, l, g⟩
      exact (lt_or_gt_of_ne qy).elim
        (fun l => mk (s3a_43 dd) cq2 c0 (by nlinarith) (by rw [d0v]; linarith))
        fun g => mk dd c0 cq2 (by rw [d0v]; linarith) (by nlinarith)
  let dv := w4 - w3; have de : s3a_dt dv v = s3a_dt (w4 - p0) v - s3a_dt (w3 - p0) v := by
    simp only [dv, s3a_dt, PiLp.sub_apply]; ring
  have df : 0 < s3a_dt dv v := by linarith
  have wn : dv ≠ 0 := fun e => by
    rw [e, s3a_dt] at df; simp only [PiLp.zero_apply, zero_mul, sub_zero, lt_self_iff_false] at df
  let t0 := -s3a_dt (w3 - p0) v / s3a_dt dv v; have ht0 : 0 < t0 := div_pos (by linarith) df
  have h1t : 0 < 1 - t0 := sub_pos.mpr ((div_lt_one df).mpr (by linarith)); let q1 := w3 + t0 • dv
  obtain ⟨r0, hr0⟩ := s3a_pr hv (by
    have : s3a_dt (q1 - p0) v = s3a_dt (w3 - p0) v + t0 * s3a_dt dv v := by
      simp only [q1, s3a_dt, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [this, div_mul_cancel₀ _ (ne_of_gt df)]; ring)
  have qe : q1 = p0 + r0 • v := by rw [← hr0, add_sub_cancel]
  have KL : ∀ t : ℝ, s3a_3 c1 (some (p0 + t • v)) 3 i1 i2 := fun t =>
    s3a_f3 nf1 (Or.inl ⟨p0, v, hv, rfl⟩) (Or.inl rfl) (Or.inr ⟨r1, rfl⟩) (Or.inr ⟨r2, rfl⟩)
      (Or.inr ⟨t, rfl⟩) c3 a1 a2 hd.1 hd.2.1 hd.2.2.2.2.1
  have KW : ∀ t : ℝ, s3a_3 c1 (some (w3 + t • dv)) 3 i3 i4 := fun t =>
    s3a_f3 nf1 (Or.inl ⟨w3, dv, wn, rfl⟩) (Or.inl rfl)
      (Or.inr ⟨0, by dsimp only; rw [zero_smul, add_zero]⟩)
      (Or.inr ⟨1, by dsimp only [dv]; rw [one_smul, add_sub_cancel]⟩) (Or.inr ⟨t, rfl⟩) c3 c3w c4w
      hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.2.2.2.2.2
  have cq : c1 (some q1) = 3 := by
    obtain ⟨_, _, _, _, _, d13, d14, d23, d24, _⟩ := hd
    exact s3a_pk (qe ▸ KL r0) ((KW t0).elim (Or.inr ∘ Or.inl) fun o => o.elim Or.inl
      (Or.inr ∘ Or.inr)) d13 d14 d23 d24
  let u1 := ‖dv‖⁻¹ • dv; let u2 := ‖v‖⁻¹ • v
  have dp := norm_pos_iff.mpr wn; have vp := norm_pos_iff.mpr hv; have dt : s3a_dt u1 u2 ≠ 0 := by
    have : s3a_dt u1 u2 = ‖dv‖⁻¹ * ‖v‖⁻¹ * s3a_dt dv v := by
      simp only [u1, u2, s3a_dt, PiLp.smul_apply, smul_eq_mul]; ring
    rw [this]; exact ne_of_gt (by positivity)
  have mX : ∀ t : ℝ, t • u1 + q1 = w3 + (t0 + t * ‖dv‖⁻¹) • dv := fun t => by
    dsimp only [u1, q1]; rw [smul_smul, add_smul]; abel
  have mY : ∀ t : ℝ, t • u2 + q1 = p0 + (r0 + t * ‖v‖⁻¹) • v := fun t => by
    dsimp only [u2]; rw [qe, smul_smul, add_smul]; abel
  have yE : ∀ r : ℝ, r0 + (r - r0) * ‖v‖ * ‖v‖⁻¹ = r := fun r => by
    rw [mul_inv_cancel_right₀ (ne_of_gt vp), add_sub_cancel]
  have d0 := ne_of_gt dp
  exact ⟨c1 ∘ optMap (· + q1), u1, u2, 3, i1, i2, i3, i4, s3a_fm nf1 (isMobius_stereo_add q1),
    hd, s3a_us wn, s3a_us hv, dt, show c1 (some (0 + q1)) = 3 by rw [zero_add]; exact cq, c3,
    fun t => show s3a_3 c1 (some (_ + q1)) _ _ _ by rw [mX]; exact KW _,
    fun t => show s3a_3 c1 (some (_ + q1)) _ _ _ by rw [mY]; exact KL _,
    ⟨_, show c1 (some (_ + q1)) = i1 by rw [mY, yE]; exact a1⟩,
    ⟨_, show c1 (some (_ + q1)) = i2 by rw [mY, yE]; exact a2⟩,
    ⟨-t0 * ‖dv‖, (1 - t0) * ‖dv‖, by nlinarith [mul_pos ht0 dp, mul_pos h1t dp],
      show c1 (some (_ + q1)) = i3 by
        rw [mX, mul_inv_cancel_right₀ d0, add_neg_cancel, zero_smul, add_zero]; exact c3w,
      show c1 (some (_ + q1)) = i4 by
        rw [mX, mul_inv_cancel_right₀ d0, add_sub_cancel, one_smul, add_sub_cancel]; exact c4w⟩⟩
private noncomputable def s3a_sc (c : s3a_K) (r : ℝ) : s3a_K := c ∘ optMap (r • ·)
private lemma s3a_ss (c : s3a_K) (r t : ℝ) (u : Euc 2) :
    s3a_r (s3a_sc c r) u t = s3a_r c u (r * t) := by
  simp only [s3a_r, s3a_sc, Function.comp_apply, optMap, smul_smul]
private lemma s3a_as {c : s3a_K} {u1 u2 : Euc 2} {i0 i1 i2 i3 i4 : Fin 5}
    (h : s3a_A c u1 u2 i0 i1 i2 i3 i4) {r : ℝ} (hr : r ≠ 0) :
    s3a_A (s3a_sc c r) u1 u2 i0 i1 i2 i3 i4 := by
  have hm : IsMobius 2 (stereoConj (optMap (r • ·))) := (lt_or_gt_of_ne hr).elim (fun hn =>
    (show optMap ((-r) • ·) ∘ optMap (LinearIsometryEquiv.neg ℝ : Euc 2 → Euc 2) = optMap (r • ·) by
      funext q; cases q with
      | none => rfl
      | some z => exact congr_arg some (by
          change (-r) • -z = r • z; rw [smul_neg, neg_smul, neg_neg])) ▸
      stereoConj_comp (isMobius_stereo_smul (neg_pos.mpr hn))
        (isMobius_stereo_linIso (LinearIsometryEquiv.neg ℝ))) isMobius_stereo_smul
  obtain ⟨y1, hy1⟩ := h.e1; obtain ⟨y2, hy2⟩ := h.e2; obtain ⟨a3, a4, ha, ha3, ha4⟩ := h.opp
  exact ⟨s3a_fm h.nf hm, h.dist, h.nu1, h.nu2, h.det,
    show c (some (r • 0)) = i0 by rw [smul_zero]; exact h.c0, h.ci,
    fun t => show s3a_3 c (some (r • _)) _ _ _ by rw [smul_smul]; exact h.l1 _,
    fun t => show s3a_3 c (some (r • _)) _ _ _ by rw [smul_smul]; exact h.l2 _,
    ⟨y1 / r, by rw [s3a_ss, mul_div_cancel₀ _ hr]; exact hy1⟩,
    ⟨y2 / r, by rw [s3a_ss, mul_div_cancel₀ _ hr]; exact hy2⟩,
    ⟨a3 / r, a4 / r, by
      rw [div_mul_div_comm, ← sq]; exact div_neg_of_neg_of_pos ha (sq_pos_of_ne_zero hr),
      by rw [s3a_ss, mul_div_cancel₀ _ hr]; exact ha3,
      by rw [s3a_ss, mul_div_cancel₀ _ hr]; exact ha4⟩⟩
private structure s3a_O (c : s3a_K) (u1 u2 : Euc 2) (i1 i2 i3 : Fin 5) (G : Set ℝ) : Prop where
  one : (1 : ℝ) ∈ G
  mul : ∀ {a b : ℝ}, a ∈ G → b ∈ G → a * b ∈ G
  inv : ∀ {a : ℝ}, a ∈ G → a⁻¹ ∈ G
  p3 : ∃ x : ℝ, 0 < x ∧ s3a_r c u1 x = i3
  n4 : ∃ x : ℝ, x < 0 ∧ x ∈ G
  p1 : ∃ y : ℝ, 0 < y ∧ s3a_r c u2 y = i1 ∧ ∀ {z : ℝ}, s3a_r c u2 z = i1 → z / y ∈ G
  n2 : ∃ y : ℝ, y < 0 ∧ s3a_r c u2 y = i2 ∧ y ^ 4 ∈ G ∧
    ∀ {z : ℝ}, s3a_r c u2 z = i2 → z / y ∈ G
  sq3 : ∀ {x : ℝ}, s3a_r c u1 x = i3 → x ^ 2 ∈ G
  pY1 : ∀ {y : ℝ}, s3a_r c u2 y = i1 → y ^ 4 ∈ G
  p12 : ∀ {y1 y2 : ℝ}, s3a_r c u2 y1 = i1 → s3a_r c u2 y2 = i2 → y1 * y2 ∈ G
  mY : ∀ {j : Fin 5} {g y : ℝ}, j = i1 ∨ j = i2 → g ∈ G → s3a_r c u2 y = j →
    c (some ((g * y) • u2)) = j
private lemma s3a_cn {c : s3a_K} {i0 i : Fin 5} (hc0 : c (some 0) = i0) (hi : i0 ≠ i)
    {u : Euc 2} {t : ℝ} (ht : c (some (t • u)) = i) : t ≠ 0 := by
  rintro rfl; rw [zero_smul, hc0] at ht; exact hi ht
private lemma s3a_p4 {G : Set ℝ} (hm : ∀ {a b : ℝ}, a ∈ G → b ∈ G → a * b ∈ G) {a : ℝ}
    (ha : a ∈ G) : a ^ 4 ∈ G := (show a * a * (a * a) = a ^ 4 by ring) ▸ hm (hm ha ha) (hm ha ha)
private lemma s3a_ch {c : s3a_K} (nf : s3a_N c) {v1 v2 : Euc 2} (hv1 : ‖v1‖ = 1)
    (hv2 : ‖v2‖ = 1) (hd : s3a_dt v1 v2 ≠ 0) {i0 j1 j2 i i' : Fin 5} (hds : s3a_D i0 j1 j2 i i')
    (hc0 : c (some 0) = i0) (hL : s3a_L c v1 i0 i i') {x b1 b2 : ℝ} (hx : s3a_r c v1 x = i)
    (hb1 : s3a_r c v2 b1 = j1) (hb2 : s3a_r c v2 b2 = j2) (hne : b1 * b2 ≠ x ^ 2) :
    c (some ((b1 * b2 / x) • v1)) = i := by
  have x0 := s3a_cn hc0 hds.2.2.1 hx
  obtain ⟨o, r, hr, m1, m2, m3, m4⟩ := s3a_kc hv1 hv2 hd (mul_div_cancel₀ (b1 * b2) x0)
    fun e => hne (by have m := congr_arg (· * x) e; rw [div_mul_cancel₀ _ x0] at m; nlinarith)
  obtain ⟨d01, d02, _, _, d12, d13, d14, d23, d24, _⟩ := hds
  exact s3a_pk (s3a_fs nf hr m1 m3 m4 m2 hx hb1 hb2 d13.symm d23.symm d12) (hL _)
    d01.symm d14 d02.symm d24
private lemma s3a_co {c : s3a_K} {u1 u2 : Euc 2} {i0 i1 i2 i3 i4 : Fin 5}
    (h : s3a_A c u1 u2 i0 i1 i2 i3 i4) (ce : c (some u1) = i4) :
    s3a_O c u1 u2 i1 i2 i3 {x : ℝ | s3a_r c u1 x = i4} := by
  let F (u : Euc 2) (t : ℝ) := s3a_r c u t; let G : Set ℝ := {x : ℝ | F u1 x = i4}
  let gf : ∀ {a b : ℝ}, a ∈ G → a = b → b ∈ G := fun ha e => e ▸ ha
  let yf : ∀ {j} {a b : ℝ}, F u2 a = j → a = b → F u2 b = j :=
    fun ha e => e ▸ ha
  obtain ⟨d01, d02, d03, d04, _, _, _, _, _, _⟩ := h.dist
  have h1G : (1 : ℝ) ∈ G := (s3a_r1 c u1).trans ce
  have g0 : ∀ {g : ℝ}, g ∈ G → g ≠ 0 := s3a_cn h.c0 d04
  have nn : ∀ {s x : ℝ}, s < 0 → s ≠ x ^ 2 := fun s => ne_of_lt (lt_of_lt_of_le s (sq_nonneg _))
  have pn : ∀ {a b : ℝ}, 0 < a → b < 0 → a * b < 0 := mul_neg_of_pos_of_neg
  have np : ∀ {a b : ℝ}, a < 0 → 0 < b → a * b < 0 := mul_neg_of_neg_of_pos
  have dn : ∀ {a b : ℝ}, a < 0 → 0 < b → a / b < 0 := div_neg_of_neg_of_pos
  have dp : ∀ {a b : ℝ}, a < 0 → b < 0 → 0 < a / b := div_pos_of_neg_of_neg
  have ch4 : ∀ {x b1 b2 : ℝ}, x ∈ G → F u2 b1 = i1 → F u2 b2 = i2 →
      b1 * b2 ≠ x ^ 2 → b1 * b2 / x ∈ G := fun hx b1 b2 hn =>
    s3a_ch h.nf h.nu1 h.nu2 h.det (s3a_43 h.dist) h.c0 (fun t => (h.l1 t).imp_right Or.symm)
      hx b1 b2 hn
  have ch4n : ∀ {x b1 b2 : ℝ}, x ∈ G → F u2 b1 = i1 → F u2 b2 = i2 →
      b1 * b2 < 0 → b1 * b2 / x ∈ G := fun hx b1 b2 s => ch4 hx b1 b2 (nn s)
  have ch3n : ∀ {x b1 b2 : ℝ}, F u1 x = i3 → F u2 b1 = i1 →
      F u2 b2 = i2 → b1 * b2 < 0 → c (some ((b1 * b2 / x) • u1)) = i3 :=
    fun hx b1 b2 s => s3a_ch h.nf h.nu1 h.nu2 h.det h.dist h.c0 h.l1 hx b1 b2 (nn s)
  have ch2n : ∀ {j : Fin 5}, j = i1 ∨ j = i2 → ∀ {y a3 a4 : ℝ}, F u2 y = j →
      F u1 a3 = i3 → a4 ∈ G → a3 * a4 < 0 → c (some ((a3 * a4 / y) • u2)) = j := by
    rintro _ (rfl | rfl) y a3 a4 hy a3c a4c s
    · exact s3a_ch h.nf h.nu2 h.nu1 (s3a_ds h.det) (s3a_df h.dist) h.c0 h.l2 hy a3c a4c (nn s)
    · exact s3a_ch h.nf h.nu2 h.nu1 (s3a_ds h.det) (s3a_43 (s3a_df h.dist)) h.c0
        (fun t => (h.l2 t).imp_right Or.symm) hy a3c a4c (nn s)
  have j0 : ∀ {j}, j = i1 ∨ j = i2 → i0 ≠ j := by rintro _ (rfl | rfl); exacts [d01, d02]
  obtain ⟨a3, a4, an, ha3, ha4⟩ := h.opp
  have bY : ∀ {j}, j = i1 ∨ j = i2 → (∃ y : ℝ, F u2 y = j) →
      (∃ y : ℝ, 0 < y ∧ F u2 y = j) ∧ (∃ y : ℝ, y < 0 ∧ F u2 y = j) :=
    fun hj ⟨y, hy⟩ => (lt_or_gt_of_ne (s3a_cn h.c0 (j0 hj) hy)).elim
      (fun l => ⟨⟨_, dp an l, ch2n hj hy ha3 ha4 an⟩, ⟨y, l, hy⟩⟩)
      (fun g => ⟨⟨y, g, hy⟩, ⟨_, dn an g, ch2n hj hy ha3 ha4 an⟩⟩)
  obtain ⟨⟨y1, y1p, hy1⟩, _⟩ := bY (Or.inl rfl) h.e1
  obtain ⟨⟨y2p, y2pp, hy2p⟩, ⟨y2, y2n, hy2⟩⟩ := bY (Or.inr rfl) h.e2
  let w := y1 * y2; have wn := pn y1p y2n; have w0 := ne_of_lt wn
  have y10 := ne_of_gt y1p; have y20 := ne_of_lt y2n
  have wG : w ∈ G := gf (ch4n h1G hy1 hy2 wn) (div_one w)
  obtain ⟨x3, x3p, hx3⟩ : ∃ x : ℝ, 0 < x ∧ F u1 x = i3 :=
    (lt_or_gt_of_ne (s3a_cn h.c0 d03 ha3)).elim
      (fun l => ⟨_, dp wn l, ch3n ha3 hy1 hy2 wn⟩) fun g => ⟨a3, g, ha3⟩
  have x30 := ne_of_gt x3p; let xn := w / x3; have xnn := dn wn x3p; have xn0 := ne_of_lt xnn
  have hxn := ch3n hx3 hy1 hy2 wn; have xn1 : xn * 1 < 0 := by linarith
  have rt : ∀ {b z z' : ℝ}, b ∈ G → F u2 z = i1 → F u2 z' = i1 →
      z < 0 → z' < 0 → z' / z * b ∈ G := fun hb hz hz' zl zl' => by
    have := ne_of_lt zl; have := g0 hb; have := ne_of_gt y2pp
    exact gf (ch4n (ch4n hb hz hy2p (np zl y2pp)) hz' hy2p (np zl' y2pp)) (by field_simp)
  have u1c := ch2n (Or.inl rfl) hy1 hxn h1G xn1; have u1n := dn xn1 y1p
  have pG : ∀ {a : ℝ}, a ∈ G → 0 < a → (∀ {b : ℝ}, b ∈ G → a * b ∈ G) ∧ a⁻¹ ∈ G :=
    fun {a} ha ap => by
      have := ne_of_gt ap; have n2 := np xnn ap
      have ua := ch2n (Or.inl rfl) hy1 hxn ha n2; have uan := dn n2 y1p
      exact ⟨fun hb => gf (rt hb u1c ua u1n uan) (by field_simp),
        gf (rt h1G ua u1c uan u1n) (by field_simp)⟩
  have pY : ∀ {j}, j = i1 ∨ j = i2 → ∀ {a z : ℝ}, a ∈ G → 0 < a → F u2 z = j →
      c (some ((a * z) • u2)) = j := fun {j} hj {_ _} ha ap hz => by
    have := s3a_cn h.c0 (j0 hj) hz
    exact yf (ch2n hj (ch2n hj hz hxn h1G xn1) hxn ha (np xnn ap)) (by field_simp)
  have xwn := pn x3p wn
  have x3s : x3 ^ 2 ∈ G := gf (rt h1G u1c (ch2n (Or.inl rfl) hy1 hx3 wG xwn) u1n
    (dn xwn y1p)) (by dsimp only [w]; field_simp)
  have fxy : ∀ {j} {y q : ℝ}, j = i1 ∨ j = i2 → y ≠ 0 → q ≠ 0 → y * q = w → F u2 y = j →
      (∀ {z : ℝ}, F u2 z = j → z * q ≠ w ^ 2 → z * q / w ∈ G) → x3 * y ^ 2 ∈ G :=
    fun {j y q} hj y0 q0 yq hy k =>
      if e : xn * 1 / y * q = w ^ 2 then by
        dsimp only [xn] at e; rw [← yq] at e; field_simp at e; rwa [mul_comm, ← e]
      else gf (ch4n (k (ch2n hj hy hxn h1G xn1) e) hy1 hy2 wn) (by rw [← yq]; field_simp)
  have xy1 := fxy (Or.inl rfl) y10 y20 rfl hy1 fun hz => ch4 wG hz hy2
  have xy2 := fxy (Or.inr rfl) y20 y10 (mul_comm y2 y1) hy2 fun hz he => by
    rw [mul_comm]; exact ch4 wG hy1 hz (mul_comm _ y1 ▸ he)
  have w2G : w ^ 2 ∈ G := gf ((pG (pG x3s (sq_pos_of_pos x3p)).2
    (inv_pos.mpr (sq_pos_of_pos x3p))).1 ((pG xy1 (by positivity)).1 xy2))
    (by dsimp only [w]; field_simp)
  have gw : ∀ {g : ℝ}, g ∈ G → g < 0 → g / w ∈ G ∧ 0 < g / w := fun hg gn =>
    ⟨inv_div w _ ▸ (pG (ch4n hg hy1 hy2 wn) (dp wn gn)).2, dp gn wn⟩
  have Gm : ∀ {a b : ℝ}, a ∈ G → b ∈ G → a * b ∈ G := fun {a b} ha hb =>
    (lt_or_gt_of_ne (g0 ha)).elim (fun an => (lt_or_gt_of_ne (g0 hb)).elim
      (fun bn => gf ((pG (gw ha an).1 (gw ha an).2).1 ((pG (gw hb bn).1 (gw hb bn).2).1 w2G))
        (by dsimp only [w]; field_simp)) fun bp => mul_comm b a ▸ (pG hb bp).1 ha)
      fun ap => (pG ha ap).1 hb
  have Gi : ∀ {a : ℝ}, a ∈ G → a⁻¹ ∈ G := fun ha => (lt_or_gt_of_ne (g0 ha)).elim
    (fun an => by
      have := ne_of_lt an
      exact gf (Gm (pG w2G (sq_pos_of_ne_zero w0)).2 (Gm (pG (gw ha an).1 (gw ha an).2).2 wG))
        (by dsimp only [w]; field_simp)) fun ap => (pG ha ap).2
  have Y1 : ∀ {z : ℝ}, F u2 z = i1 → z / y1 ∈ G := fun hz =>
    (lt_or_gt_of_ne (s3a_cn h.c0 d01 hz)).elim
      (fun l => by
        have := ne_of_lt l
        exact gf (Gm xy2 (Gi (ch4n h1G (ch2n (Or.inl rfl) hz hx3 wG xwn) hy2
          (pn (dp xwn l) y2n))))
          (by dsimp only [w]; field_simp))
      fun p => gf (Gm (ch4n h1G hz hy2 (pn p y2n)) (Gi wG))
        (by dsimp only [w]; field_simp)
  have Y2 : ∀ {z : ℝ}, F u2 z = i2 → z / y2 ∈ G := fun hz =>
    (lt_or_gt_of_ne (s3a_cn h.c0 d02 hz)).elim
      (fun l => gf (Gm (ch4n h1G hy1 hz (pn y1p l)) (Gi wG))
        (by dsimp only [w]; field_simp))
      fun p => by
        have := ne_of_gt p
        exact gf (Gm xy1 (Gi (ch4n h1G hy1 (ch2n (Or.inr rfl) hz hx3 wG xwn)
          (pn y1p (dn xwn p)))))
          (by dsimp only [w]; field_simp)
  have f4 : ∀ {y : ℝ}, y ≠ 0 → x3 * y ^ 2 ∈ G → y ^ 4 ∈ G := fun y0 xy =>
    gf (Gm (Gi x3s) (Gm xy xy)) (by field_simp)
  have mYk : ∀ {j} {y g z : ℝ}, j = i1 ∨ j = i2 → y ≠ 0 → F u2 y = j →
      x3 * y ^ 2 ∈ G → z / y ∈ G → g ∈ G → c (some ((g * z) • u2)) = j :=
    fun {j y g z} hj y0 hy xy zy hg => by
      have y2s := sq_pos_of_ne_zero y0; have q := Gm hg zy
      exact (lt_or_gt_of_ne (g0 q)).elim
        (fun qn => yf (pY hj (Gm (Gi xy) (f4 y0 xy)) (mul_pos (inv_pos.mpr (mul_pos x3p y2s))
          (by nlinarith)) (ch2n hj hy hx3 q (pn x3p qn))) (by field_simp))
        fun qp => yf (pY hj q qp hy) (by field_simp)
  have pc : ∀ {p : ℝ}, 0 < p → F u1 p = i3 → p / x3 ∈ G := fun {p} hp h3 => by
    have := ne_of_gt hp; have n2 : w / p * 1 < 0 := by rw [mul_one]; exact dn wn hp
    exact gf (rt h1G (ch2n (Or.inl rfl) hy1 (ch3n h3 hy1 hy2 wn) h1G n2) u1c
      (dn n2 y1p) u1n) (by field_simp)
  exact ⟨h1G, Gm, Gi, ⟨x3, x3p, hx3⟩, ⟨w, wn, wG⟩, ⟨y1, y1p, hy1, Y1⟩,
    ⟨y2, y2n, hy2, f4 y20 xy2, Y2⟩,
    fun hx => (lt_or_gt_of_ne (s3a_cn h.c0 d03 hx)).elim
      (fun l => by
        have := ne_of_lt l; have q := pc (dp wn l) (ch3n hx hy1 hy2 wn)
        exact gf (Gm w2G (Gi (Gm x3s (Gm q q)))) (by dsimp only [w]; field_simp))
      fun p => let q := pc p hx; gf (Gm (Gm q q) x3s) (by field_simp),
    fun hz => gf (Gm (s3a_p4 Gm (Y1 hz)) (f4 y10 xy1)) (by field_simp),
    fun z1 z2 => gf (Gm (Gm (Y1 z1) (Y2 z2)) wG) (by dsimp only [w]; field_simp),
    by rintro _ g z (rfl | rfl) hg hz
       · exact mYk (Or.inl rfl) y10 hy1 xy1 (Y1 hz) hg
       · exact mYk (Or.inr rfl) y20 hy2 xy2 (Y2 hz) hg⟩
private lemma s3a_dc {c : s3a_K} {u v : Euc 2} (hv : ‖v‖ = 1) {i b0 b1 b2 : Fin 5}
    (hL : s3a_L c v b0 b1 b2) (d0 : i ≠ b0) (d1 : i ≠ b1) (d2 : i ≠ b2)
    (hex : ∃ t : ℝ, s3a_r c u t = i) : s3a_dt u v ≠ 0 := fun hd0 => by
  obtain ⟨t, ht⟩ := hex; obtain ⟨s, hs⟩ := s3a_pr (s3a_un hv) hd0
  unfold s3a_r at ht; rw [hs, smul_smul] at ht; rcases hL (t * s) with e | e | e
  · exact d0 (ht.symm.trans e)
  · exact d1 (ht.symm.trans e)
  · exact d2 (ht.symm.trans e)
private lemma s3a_ec {c : s3a_K} (nf : s3a_N c) {v1 v2 u : Euc 2} (hv2 : ‖v2‖ = 1)
    (hu : ‖u‖ = 1) (hd : s3a_dt v1 v2 ≠ 0) {a b1 b2 : ℝ} (ha : a ≠ 0) (hb : b1 * b2 < 0)
    {i1 i2 i3 : Fin 5} (d12 : i1 ≠ i2) (d13 : i1 ≠ i3) (d23 : i2 ≠ i3)
    (c1 : s3a_r c v1 a = i1) (c2 : s3a_r c v2 b1 = i2) (c3 : s3a_r c v2 b2 = i3) :
    ∃ t1 t2 : ℝ, 0 < t1 ∧ t2 < 0 ∧ s3a_3 c (some (t1 • u)) i1 i2 i3 ∧
      s3a_3 c (some (t2 • u)) i1 i2 i3 := by
  have bn : b1 ≠ b2 := fun e => by rw [e] at hb; nlinarith [sq_nonneg b2]
  obtain ⟨o, r, hr, m1, m2, m3⟩ := s3a_k3 (p1 := a • v1) (p2 := b1 • v2) (p3 := b2 • v2)
    (by rw [s3a_t3]; exact mul_ne_zero (mul_ne_zero ha (sub_ne_zero.mpr bn)) hd)
  obtain ⟨t1, t2, ht1, ht2, mt1, mt2⟩ := s3a_ri hu hr (by rw [s3a_rr hv2 hr m2 m3 bn]; exact hb)
  have k : ∀ {t : ℝ}, t • u ∈ Metric.sphere o r → _ := fun mt =>
    s3a_fs nf hr m1 m2 m3 mt c1 c2 c3 d12 d13 d23
  exact ⟨t1, t2, ht1, ht2, k mt1, k mt2⟩
private lemma s3a_nx {c : s3a_K} {u1 u2 u : Euc 2} {i0 i1 i2 i3 i4 : Fin 5}
    (nf : s3a_N c) (hd : s3a_D i0 i1 i2 i3 i4) (nu1 : ‖u1‖ = 1) (nu2 : ‖u2‖ = 1) (hu : ‖u‖ = 1)
    (hdt : s3a_dt u1 u2 ≠ 0) (hc0 : c (some 0) = i0) (hci : c none = i0)
    (l1 : s3a_L c u1 i0 i3 i4) (l2 : s3a_L c u2 i0 i1 i2) {x4 y1 y2 : ℝ}
    (hx4 : s3a_r c u1 x4 = i4) (hy1 : s3a_r c u2 y1 = i1) (hy2 : s3a_r c u2 y2 = i2)
    (hyn : y1 * y2 < 0) (hL : s3a_L c u i0 i1 i3) (h1 : ∃ t : ℝ, s3a_r c u t = i1)
    (h3 : ∃ t : ℝ, s3a_r c u t = i3) : False := by
  have si := Option.some_injective (Euc 2)
  obtain ⟨d01, d02, d03, d04, d12, d13, d14, d23, d24, d34⟩ := hd; have x40 := s3a_cn hc0 d04 hx4
  have d1u := s3a_ds (s3a_dc nu1 l1 d01.symm d13 d14 h1)
  have du2 := s3a_dc nu2 l2 d03.symm d13.symm d23.symm h3
  obtain ⟨tp, tn, htp, htn, cp, cn⟩ := s3a_ec nf nu2 hu hdt x40 hyn d14.symm d24.symm d12
    hx4 hy1 hy2
  have pk : ∀ {t : ℝ}, s3a_3 c (some (t • u)) i4 i1 i2 → s3a_r c u t = i1 := fun o =>
    s3a_pk (o.elim (Or.inr ∘ Or.inl) fun q => q.elim Or.inl (Or.inr ∘ Or.inr)) (hL _)
      d04.symm d34.symm d02.symm d23
  obtain ⟨c3, hc3⟩ := h3
  obtain ⟨c1, hc1, c13⟩ : ∃ c1 : ℝ, s3a_r c u c1 = i1 ∧ c1 * c3 < 0 :=
    (lt_or_gt_of_ne (s3a_cn hc0 d03 hc3)).elim
      (fun l => ⟨tp, pk cp, mul_neg_of_pos_of_neg htp l⟩)
      fun g => ⟨tn, pk cn, mul_neg_of_neg_of_pos htn g⟩
  have c13n : c1 ≠ c3 := fun e => by rw [e] at c13; nlinarith [sq_nonneg c3]
  obtain ⟨o3, r3, hr3, my2, mc1, mc3⟩ := s3a_k3 (p1 := y2 • u2) (p2 := c1 • u) (p3 := c3 • u)
    (by rw [s3a_t3]; exact mul_ne_zero (mul_ne_zero (s3a_cn hc0 d02 hy2)
          (sub_ne_zero.mpr c13n)) (s3a_ds du2))
  have ins : ‖o3‖ ^ 2 - r3 ^ 2 < 0 := by rw [s3a_rr hu hr3 mc1 mc3 c13n]; exact c13
  obtain ⟨a, b, ap, bn, ma, mb⟩ := s3a_ri nu1 hr3 ins
  have K3 : ∀ z ∈ Metric.sphere o3 r3, s3a_3 c (some z) i3 i1 i2 := fun _ hz =>
    s3a_fs nf hr3 mc3 mc1 my2 hz hc3 hc1 hy2 d13.symm d23.symm d12
  have ca := s3a_pk (K3 _ ma) (l1 a) d01.symm d14 d02.symm d24
  have cb := s3a_pk (K3 _ mb) (l1 b) d01.symm d14 d02.symm d24
  have a0 := ne_of_gt ap; have b0 := ne_of_lt bn; have ab := ne_of_gt (lt_trans bn ap)
  obtain ⟨τ, hτ, τb, τi, τl⟩ := s3a_mx nu1 a0 b0 ab; obtain ⟨τ', hτ', lτ⟩ := s3a_mi hτ
  have τa : τ (some (a • u1)) = some 0 := by rw [τl a ab, sub_self, zero_mul, zero_div, zero_smul]
  have τ0 : τ (some 0) = some s3a_e := by
    have m := τl 0 b0.symm
    rwa [zero_smul, show (0 - a) * b / ((0 - b) * a) = 1 by field_simp; ring, one_smul] at m
  obtain ⟨u0, hu0, K3e⟩ := s3a_ci (s3a_ml hτ (Or.inr ⟨o3, r3, hr3, rfl⟩))
    ⟨_, ⟨_, ma, rfl⟩, τa⟩ ⟨_, ⟨_, mb, rfl⟩, τb⟩
  have dt' : s3a_dt s3a_e u0 ≠ 0 := fun d0 => by
    obtain ⟨s, hs⟩ := s3a_pr (s3a_un hu0) d0
    obtain ⟨_, ⟨z, hz, rfl⟩, ze⟩ : some s3a_e ∈ τ '' (some '' Metric.sphere o3 r3) :=
      K3e.symm ▸ Or.inr ⟨s, congr_arg some hs.symm⟩
    rw [si (lτ.injective (ze.trans τ0.symm)), mem_sphere_iff_norm, zero_sub,
      norm_neg] at hz; linarith [hz ▸ ins]
  let c' : s3a_K := c ∘ τ'; have ct : ∀ q, c' (τ q) = c q := fun q => congr_arg c (lτ q)
  have x4b : x4 ≠ b := fun e => d34 (cb.symm.trans (e ▸ hx4))
  have hs4 : c' (some (((x4 - a) * b / ((x4 - b) * a)) • s3a_e)) = i4 := by
    rw [← τl x4 x4b, ct]; exact hx4
  have c'0 : c' (some 0) = i3 := by rw [← τa, ct, ca]
  have c'e : c' (some s3a_e) = i0 := by rw [← τ0, ct, hc0]
  have c'x : c' (some ((b / a) • s3a_e)) = i0 := by rw [← τi, ct, hci]
  have xn := div_neg_of_neg_of_pos bn ap
  have on3 : ∀ {z}, z ∈ Metric.sphere o3 r3 → z ≠ b • u1 → ∃ t : ℝ, τ (some z) = some (t • u0) :=
    fun {z} hz zn => (show τ (some z) ∈ s3a_rs u0 from K3e ▸ ⟨_, ⟨_, hz, rfl⟩, rfl⟩).elim
      (fun e => False.elim (zn (si (lτ.injective (e.trans τb.symm)))))
      fun ⟨t, ht⟩ => ⟨t, ht.symm⟩
  obtain ⟨t1, ht1⟩ := on3 mc1 fun e => d13 (hc1.symm.trans ((congr_arg (c ∘ some) e).trans cb))
  obtain ⟨t2, ht2⟩ := on3 my2 fun e => d23 (hy2.symm.trans ((congr_arg (c ∘ some) e).trans cb))
  have ct1 : c' (some (t1 • u0)) = i1 := by rw [← ht1, ct]; exact hc1
  have ct2 : c' (some (t2 • u0)) = i2 := by rw [← ht2, ct]; exact hy2
  have ho' := s3a_co (c := c') ⟨s3a_fm nf hτ',
    ⟨d13.symm, d23.symm, d34, d03.symm, d12, d14, d01.symm, d24, d02.symm, d04.symm⟩,
    s3a_n1, hu0, dt', c'0, show c' none = i3 by rw [← τb, ct]; exact cb, fun s =>
      if hs : s = b / a then Or.inr (Or.inr (hs ▸ c'x)) else by
        have hd' : b - s * a ≠ 0 := fun e => hs ((eq_div_iff a0).mpr (by linarith))
        let t := a * b * (1 - s) / (b - s * a); have tb : t - b = b * (a - b) / (b - s * a) := by
          dsimp only [t]; rw [div_sub' hd']; congr 1; ring
        have ta : t - a = a * (a - b) * s / (b - s * a) := by
          dsimp only [t]; rw [div_sub' hd']; congr 1; ring
        have ts : τ (some (t • u1)) = some (s • s3a_e) := by
          rw [τl t (sub_ne_zero.mp (tb ▸ div_ne_zero (mul_ne_zero b0 (sub_ne_zero.mpr ab)) hd')),
            ta, tb]; congr 2; have : b - a * s ≠ 0 := by rwa [mul_comm] at hd'
          field_simp
        change c' _ = _ ∨ _; rw [← ts, ct]
        exact (l1 t).elim (Or.inr ∘ Or.inr) fun o => o.elim Or.inl (Or.inr ∘ Or.inl),
    fun s => by
      obtain ⟨_, ⟨z, hz, rfl⟩, zs⟩ : some (s • u0) ∈ τ '' (some '' Metric.sphere o3 r3) :=
        K3e.symm ▸ s3a_rm u0 s
      change c' _ = _ ∨ _; rw [← zs, ct]; exact K3 z hz,
    ⟨t1, ct1⟩, ⟨t2, ct2⟩, (lt_or_gt_of_ne (s3a_cn c'0 d34 hs4)).elim
      (fun l => ⟨_, 1, by linarith, hs4, (s3a_r1 c' s3a_e).trans c'e⟩)
      fun g => ⟨_, b / a, mul_neg_of_pos_of_neg g xn, hs4, c'x⟩⟩ c'e
  have ni : none ∉ τ '' s3a_rs u := by
    rintro ⟨q, hq, qn⟩; rw [lτ.injective (qn.trans τb.symm)] at hq
    rcases hq with h0 | ⟨t, ht⟩
    · cases h0
    · have e := si ht
      have d0 : t * s3a_dt u1 u = 0 := by
        calc t * s3a_dt u1 u = s3a_dt u1 (t • u) := by
              simp only [s3a_dt, PiLp.smul_apply, smul_eq_mul]; ring
          _ = 0 := by rw [e]; simp only [s3a_dt, PiLp.smul_apply, smul_eq_mul]; ring
      exact d1u ((mul_eq_zero.mp d0).resolve_left fun t0 =>
        smul_ne_zero b0 (s3a_un nu1) (by rw [← e, t0, zero_smul]))
  obtain ⟨o', r', hr', Me⟩ := (s3a_ml hτ (s3a_rl (s3a_un hu))).resolve_left
    fun ⟨_, _, _, e⟩ => ni (e ▸ Or.inl rfl)
  have inf' : ∀ {w : Euc 2} {q}, q ∈ s3a_rs u → τ q = some w → w ∈ Metric.sphere o' r' :=
    fun {w _} hq qw => by
      obtain ⟨z, hz, zw⟩ : some w ∈ some '' Metric.sphere o' r' := Me ▸ ⟨_, hq, qw⟩
      exact si zw ▸ hz
  obtain ⟨t3, ht3⟩ := on3 mc3 fun e => ni ⟨_, s3a_rm u c3, e ▸ τb⟩
  have ct3 : c' (some (t3 • u0)) = i3 := by rw [← ht3, ct]; exact hc3
  have p1 := s3a_rr s3a_n1 hr'
    (by rw [one_smul]; exact inf' (s3a_r0 u) τ0 : (1 : ℝ) • s3a_e ∈ _)
    (inf' (Or.inl rfl) τi) (ne_of_gt (lt_trans xn one_pos))
  have p2 := s3a_rr hu0 hr' (inf' (s3a_rm u c1) ht1) (inf' (s3a_rm u c3) ht3)
    fun e => d13 (ct1.symm.trans (e ▸ ct3))
  have := s3a_cn c'0 d13.symm ct1; have := s3a_cn c'0 d23.symm ct2
  have m := ho'.mY (Or.inr rfl) (ho'.mul c'x (ho'.inv (ho'.p12 ct1 ct2))) ct2
  rw [show b / a * (t1 * t2)⁻¹ * t2 = t3 by
    rw [show b / a = t1 * t3 by linarith]; field_simp] at m
  exact d23 (m.symm.trans ct3)
private lemma s3a_34 {c : s3a_K} {u1 u2 u : Euc 2} {i0 i1 i2 i3 i4 : Fin 5}
    (h : s3a_A c u1 u2 i0 i1 i2 i3 i4) (ce : c (some u1) = i4) (hu : ‖u‖ = 1)
    (hL : s3a_L c u i0 i3 i4) (h3 : ∃ t : ℝ, s3a_r c u t = i3)
    (h4 : ∃ t : ℝ, s3a_r c u t = i4) {s : ℝ} (hs : s3a_r c u s ≠ i0) :
    s3a_r c u1 (s ^ 4) = i4 := by
  have ho := s3a_co h ce
  let gf : ∀ {a b : ℝ}, s3a_r c u1 a = i4 → a = b → s3a_r c u1 b = i4 :=
    fun ha e => e ▸ ha
  obtain ⟨y1, y1p, hy1, Y1⟩ := ho.p1; obtain ⟨y2, y2n, hy2, _, _⟩ := ho.n2
  have wn := mul_neg_of_pos_of_neg y1p y2n; have y10 := ne_of_gt y1p
  obtain ⟨t3, ht3⟩ := h3; obtain ⟨t4, ht4⟩ := h4
  have t30 := s3a_cn h.c0 h.dist.2.2.1 ht3; have t40 := s3a_cn h.c0 h.dist.2.2.2.1 ht4
  have hd := s3a_dc h.nu2 h.l2 h.dist.2.2.2.1.symm h.dist.2.2.2.2.2.2.1.symm
    h.dist.2.2.2.2.2.2.2.2.1.symm ⟨t4, ht4⟩
  have op : ∃ a3 a4 : ℝ, a3 * a4 < 0 ∧ s3a_r c u a3 = i3 ∧ s3a_r c u a4 = i4 :=
    if hn : t3 * t4 < 0 then ⟨t3, t4, hn, ht3, ht4⟩ else
      ⟨y1 * y2 / t3, t4, by
        rw [show y1 * y2 / t3 * t4 = y1 * y2 * (t3 * t4) / t3 ^ 2 by field_simp]
        exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos wn
          (lt_of_le_of_ne (le_of_not_gt hn) (mul_ne_zero t30 t40).symm)) (sq_pos_of_ne_zero t30),
        s3a_ch h.nf hu h.nu2 hd h.dist h.c0 hL ht3 hy1 hy2
          (ne_of_lt (lt_of_lt_of_le wn (sq_nonneg t3))), ht4⟩
  have ho' := s3a_co (s3a_as
    ⟨h.nf, h.dist, hu, h.nu2, hd, h.c0, h.ci, hL, h.l2, h.e1, h.e2, op⟩ t40) ht4
  have hy1' : s3a_r (s3a_sc c t4) u2 (y1 / t4) = i1 := by
    rw [s3a_ss, mul_div_cancel₀ _ t40]; exact hy1
  have sub : ∀ {g : ℝ}, s3a_r (s3a_sc c t4) u g = i4 → s3a_r c u1 g = i4 := fun {g} hg => by
    have m : s3a_r (s3a_sc c t4) u2 _ = i1 := ho'.mY (Or.inl rfl) hg hy1'
    rw [s3a_ss, show t4 * (g * (y1 / t4)) = g * y1 by field_simp] at m
    exact gf (Y1 m) (mul_div_cancel_right₀ g y10)
  have eqs : s3a_r (s3a_sc c t4) u (s / t4) = s3a_r c u s := by
    rw [s3a_ss, mul_div_cancel₀ _ t40]
  have qG : c (some ((s / t4) ^ 4 • u1)) = i4 := (hL s).elim (fun e => False.elim (hs e))
    fun o => o.elim (fun s3 => let q := sub (ho'.sq3 (eqs.trans s3)); gf (ho.mul q q) (by ring))
      fun s4 => s3a_p4 ho.mul (sub (eqs.trans s4))
  have t4G : s3a_r c u1 (t4 ^ 4) = i4 :=
    gf (ho.mul (ho.pY1 hy1) (ho.inv (sub (ho'.pY1 hy1')))) (by field_simp)
  exact gf (ho.mul qG t4G) (by field_simp)
private lemma s3a_rd {c : s3a_K} {u1 u2 : Euc 2} {i0 i1 i2 i3 i4 : Fin 5}
    (h : s3a_A c u1 u2 i0 i1 i2 i3 i4) (ce : c (some u1) = i4) {z : Euc 2}
    (hz : c (some z) ≠ i0) : s3a_r c u1 (‖z‖ ^ 4) = i4 := by
  have ho := s3a_co h ce; obtain ⟨d01, d02, d03, d04, d12, d13, d14, d23, d24, d34⟩ := h.dist
  let s := ‖z‖; have sp : 0 < s := norm_pos_iff.mpr fun e => hz (e ▸ h.c0)
  let u := s⁻¹ • z; have hu : ‖u‖ = 1 := s3a_us (norm_pos_iff.mp sp)
  have su : s • u = z := smul_inv_smul₀ (ne_of_gt sp) z
  let P : Fin 5 → Prop := fun i => ∃ t : ℝ, s3a_r c u t = i
  have pr : ∀ {a b}, i0 ≠ a → i0 ≠ b → a ≠ b → P a → P b → s3a_L c u i0 a b :=
    fun da db ab ⟨ta, ca⟩ ⟨tb, cb⟩ t => s3a_f3 h.nf (s3a_rl (s3a_un hu)) (s3a_r0 u)
      (s3a_rm u ta) (s3a_rm u tb) (s3a_rm u t) h.c0 ca cb da db ab
  obtain ⟨x3, x3p, hx3⟩ := ho.p3; obtain ⟨y1, y1p, hy1, _⟩ := ho.p1
  obtain ⟨y2, y2n, hy2, y24, Y2⟩ := ho.n2
  have w1 := mul_neg_of_pos_of_neg y1p y2n; have y20 := ne_of_lt y2n
  have h1c : s3a_r c u1 1 = i4 := (s3a_r1 c u1).trans ce
  by_cases h34 : P i3 ∧ P i4
  · exact s3a_34 h ce hu (pr d03 d04 d34 h34.1 h34.2) h34.1 h34.2 fun e => hz (su ▸ e)
  · by_cases h12 : P i1 ∧ P i2
    · obtain ⟨t1, ht1⟩ := h12.1; obtain ⟨t2, ht2⟩ := h12.2
      have hL := pr d01 d02 d12 ⟨t1, ht1⟩ ⟨t2, ht2⟩
      have hr := s3a_34 (s3a_as ⟨h.nf, s3a_df h.dist, h.nu2, h.nu1, s3a_ds h.det, h.c0,
        h.ci, h.l2, h.l1, ⟨x3, hx3⟩, ⟨1, h1c⟩, ⟨y1, y2, w1, hy1, hy2⟩⟩ y20)
        hy2 hu (fun t => show s3a_3 c (some (y2 • _)) _ _ _ by rw [smul_smul]; exact hL _)
        ⟨t1 / y2, by rw [s3a_ss, mul_div_cancel₀ _ y20]; exact ht1⟩
        ⟨t2 / y2, by rw [s3a_ss, mul_div_cancel₀ _ y20]; exact ht2⟩ (s := s / y2)
        (by rw [s3a_ss, mul_div_cancel₀ _ y20]; exact fun e => hz (su ▸ e))
      rw [s3a_ss] at hr
      have m := ho.mul (mul_div_cancel_left₀ ((s / y2) ^ 4) y20 ▸ Y2 hr) y24
      rwa [show (s / y2) ^ 4 * y2 ^ 4 = s ^ 4 by field_simp] at m
    · exfalso; obtain ⟨x4, x4n, hx4⟩ := ho.n4; have w2 := mul_neg_of_pos_of_neg x3p x4n
      have tr : ∀ {a b d}, (∃ t1 t2 : ℝ, 0 < t1 ∧ t2 < 0 ∧ s3a_3 c (some (t1 • u)) a b d ∧
          s3a_3 c (some (t2 • u)) a b d) → P a ∨ P b ∨ P d :=
        fun ⟨t, _, _, _, o, _⟩ => o.imp (fun e => ⟨t, e⟩) fun q =>
          q.imp (fun e => ⟨t, e⟩) fun e => ⟨t, e⟩
      have e1 := tr (s3a_ec h.nf h.nu2 hu h.det (ne_of_gt x3p) w1 d13.symm d23.symm d12 hx3 hy1 hy2)
      have e2 := tr (s3a_ec h.nf h.nu2 hu h.det one_ne_zero w1 d14.symm d24.symm d12 h1c hy1 hy2)
      have e3 := tr (s3a_ec h.nf h.nu1 hu (s3a_ds h.det) (ne_of_gt y1p) w2 d13 d14 d34 hy1 hx3 hx4)
      have e4 := tr (s3a_ec h.nf h.nu1 hu (s3a_ds h.det) y20 w2 d23 d24 d34 hy2 hx3 hx4)
      have s1 : ∀ {b3 b4} {x : ℝ}, s3a_D i0 i1 i2 b3 b4 → s3a_L c u1 i0 b3 b4 →
          s3a_r c u1 x = b4 → P b3 → False := fun dd l1' hx pb =>
        (e1.elim (fun p3 => e2.elim (fun p4 => False.elim (h34 ⟨p3, p4⟩)) id) id).elim
          (fun pa => s3a_nx h.nf dd h.nu1 h.nu2 hu h.det h.c0 h.ci l1' h.l2 hx hy1 hy2 w1
            (pr dd.1 dd.2.2.1 dd.2.2.2.2.2.1 pa pb) pa pb)
          fun pa => let dd' := s3a_21 dd; s3a_nx h.nf dd' h.nu1 h.nu2 hu h.det h.c0 h.ci l1'
            (fun t => (h.l2 t).imp_right Or.symm) hx hy2 hy1 (mul_comm y1 y2 ▸ w1)
            (pr dd'.1 dd'.2.2.1 dd'.2.2.2.2.2.1 pa pb) pa pb
      exact (e3.elim (fun p1 => e4.elim (fun p2 => False.elim (h12 ⟨p1, p2⟩)) id) id).elim
        (s1 h.dist h.l1 h1c)
        (s1 (s3a_43 h.dist) (fun t => (h.l1 t).imp_right Or.symm) hx3)
private lemma s3a_af {c : s3a_K} {u1 u2 : Euc 2} {i0 i1 i2 i3 i4 : Fin 5}
    (h0 : s3a_A c u1 u2 i0 i1 i2 i3 i4) : False := by
  obtain ⟨_, x4, _, _, hx4⟩ := h0.opp; have h := s3a_as h0 (s3a_cn h0.c0 h0.dist.2.2.2.1 hx4)
  let d := s3a_sc c x4; have ce : d (some u1) = i4 := hx4; have ho := s3a_co h ce
  obtain ⟨d01, d02, d03, d04, d12, d13, d14, d23, d24, d34⟩ := h.dist
  obtain ⟨y1, y1p, hy1, _⟩ := ho.p1; obtain ⟨y2, y2n, hy2, _, _⟩ := ho.n2
  obtain ⟨x3, x3p, hx3⟩ := ho.p3
  obtain ⟨x, i, xp, xy, xi, di0, di1, di2⟩ : ∃ (x : ℝ) (i : Fin 5), 0 < x ∧ x ≠ y1 ∧
      s3a_r d u1 x = i ∧ i ≠ i0 ∧ i ≠ i1 ∧ i ≠ i2 :=
    if hy : y1 = 1 then ⟨x3, i3, x3p, fun e => d34 (hx3.symm.trans (by
      rw [e, hy, s3a_r1]; exact ce)), hx3, d03.symm, d13.symm, d23.symm⟩
    else ⟨1, i4, one_pos, Ne.symm hy, (s3a_r1 d u1).trans ce, d04.symm, d14.symm, d24.symm⟩
  obtain ⟨o, ρ, hρ, mx, my1, my2⟩ := s3a_k3 (p1 := x • u1) (p2 := y1 • u2) (p3 := y2 • u2)
    (by rw [s3a_t3]; exact mul_ne_zero (mul_ne_zero (ne_of_gt xp) (by linarith)) h.det)
  have dp : 0 < ‖o‖ := norm_pos_iff.mpr fun e => xy <| by
    rw [e, mem_sphere_iff_norm, sub_zero, s3a_nm h.nu1, abs_of_pos xp] at mx
    rw [e, mem_sphere_iff_norm, sub_zero, s3a_nm h.nu2, abs_of_pos y1p] at my1
    exact mx.trans my1.symm
  let H : Set ℝ := {r : ℝ | 0 < r ∧ s3a_r d u1 (r ^ 4) = i4}
  have Hm : ∀ {a b : ℝ}, a ∈ H → b ∈ H → a * b ∈ H := fun {a b} ha hb =>
    ⟨mul_pos ha.1 hb.1, mul_pow a b 4 ▸ ho.mul ha.2 hb.2⟩
  have Hi : ∀ {a : ℝ}, a ∈ H → a⁻¹ ∈ H := fun {a} ha =>
    ⟨inv_pos.mpr ha.1, inv_pow a 4 ▸ ho.inv ha.2⟩
  let v := ‖o‖⁻¹ • o; let vp := s3a_vc (-v 1) (v 0)
  have hv : v 0 ^ 2 + v 1 ^ 2 = 1 := by rw [← s3a_nq, s3a_us (norm_pos_iff.mp dp), one_pow]
  have ort : ∀ p q : ℝ, ‖p • v + q • vp‖ ^ 2 = p ^ 2 + q ^ 2 := fun p q => by
    rw [s3a_nq]; change (p * v 0 + q * -v 1) ^ 2 + (p * v 1 + q * v 0) ^ 2 = _
    linear_combination (p ^ 2 + q ^ 2) * hv
  have ov : o = ‖o‖ • v := (smul_inv_smul₀ (ne_of_gt dp) o).symm
  have hI : ∀ {r : ℝ}, |‖o‖ - ρ| < r → r < ‖o‖ + ρ → r ∈ H := fun {r} lo hi => by
    have rp := lt_of_le_of_lt (abs_nonneg _) lo; have h2 : 0 < 2 * ‖o‖ * ρ := by positivity
    let s := (r ^ 2 - ‖o‖ ^ 2 - ρ ^ 2) / (2 * ‖o‖ * ρ)
    have sm : s * (2 * ‖o‖ * ρ) = _ := div_mul_cancel₀ _ (ne_of_gt h2)
    have hl : (‖o‖ - ρ) ^ 2 < r ^ 2 := by
      nlinarith only [lo, sq_abs (‖o‖ - ρ), abs_nonneg (‖o‖ - ρ)]
    have hh : r ^ 2 < (‖o‖ + ρ) ^ 2 := by nlinarith only [hi, rp]
    have s1 : -1 < s := by nlinarith only [hl, sm, h2]
    have s2 : s < 1 := by nlinarith only [hh, sm, h2]
    have t2 := Real.sq_sqrt (by nlinarith only [s1, s2] : 0 ≤ 1 - s ^ 2)
    let z := (‖o‖ + ρ * s) • v + (ρ * Real.sqrt (1 - s ^ 2)) • vp
    have zK : z ∈ Metric.sphere o ρ := mem_sphere_iff_norm.mpr (by
      have q : ‖z - o‖ ^ 2 = ρ ^ 2 := by
        rw [show z - o = (ρ * s) • v + (ρ * Real.sqrt (1 - s ^ 2)) • vp by
          dsimp only [z]; rw [add_smul, ← ov]; abel, ort]; nlinarith only [t2]
      nlinarith only [q, norm_nonneg (z - o), hρ])
    have zr : ‖z‖ = r := by
      nlinarith only [show ‖z‖ ^ 2 = r ^ 2 by rw [ort]; nlinarith only [t2, sm], norm_nonneg z, rp]
    refine ⟨rp, zr ▸ s3a_rd h ce fun h0' => ?_⟩
    rcases s3a_fs h.nf hρ mx my1 my2 zK xi hy1 hy2 di1 di2 d12 with e | e | e
    · exact di0 (e.symm.trans h0')
    · exact d01 (h0'.symm.trans e)
    · exact d02 (h0'.symm.trans e)
  let a := |‖o‖ - ρ|; let b := ‖o‖ + ρ
  have ab : a < b := abs_lt.mpr ⟨by linarith only [dp], by linarith only [hρ]⟩
  let α := (a + b) / 2; let lam := (α + b) / 2 / α
  have αp : 0 < α := by dsimp only [α, a]; linarith only [abs_nonneg (‖o‖ - ρ), ab]
  have aα : a < α := by dsimp only [α]; linarith only [ab]
  have lg : 1 < lam := (one_lt_div αp).mpr (by dsimp only [α]; linarith only [ab])
  have h1 : ∀ {u : ℝ}, 1 ≤ u → u ≤ lam → u ∈ H := fun {u} u1 ul => by
    have m := mul_le_mul_of_nonneg_left ul (le_of_lt αp); rw [mul_div_cancel₀ _ (ne_of_gt αp)] at m
    have αb : α < b := by dsimp only [α]; linarith only [ab]
    have k := Hm (hI (lt_of_lt_of_le aα (le_mul_of_one_le_right (le_of_lt αp) u1))
      (by linarith only [αb, m])) (Hi (hI aα αb))
    rwa [mul_comm α u, mul_inv_cancel_right₀ (ne_of_gt αp)] at k
  have hp : ∀ m : ℕ, ∀ {u : ℝ}, 1 ≤ u → u ≤ lam ^ m → u ∈ H := by
    intro m; induction m with
    | zero => intro u u1 ul; rw [pow_zero] at ul; exact h1 u1 (le_trans ul (le_of_lt lg))
    | succ m ih =>
      intro u u1 ul; refine if hl : u ≤ lam then h1 u1 hl else ?_
      have lp := lt_trans zero_lt_one lg
      exact div_mul_cancel₀ u (ne_of_gt lp) ▸ Hm (ih ((one_le_div lp).mpr (le_of_not_ge hl))
        ((div_le_iff₀ lp).mpr (pow_succ lam m ▸ ul))) (h1 (le_of_lt lg) le_rfl)
  have ge1 : ∀ {u : ℝ}, 1 ≤ u → u ∈ H := fun {u} u1 => by
    obtain ⟨m, hm⟩ := exists_nat_gt ((u - 1) / (lam - 1))
    have b1 := (div_lt_iff₀ (sub_pos.mpr lg)).mp hm
    have b2 := one_add_mul_le_pow (by linarith only [lg] : -2 ≤ lam - 1) m
    rw [add_sub_cancel, mul_comm] at b2; exact hp m u1 (by linarith only [b1, b2])
  let q := Real.sqrt (Real.sqrt x3); have qp := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr x3p)
  have q4 := (if hq : 1 ≤ q then ge1 hq else
    inv_inv q ▸ Hi (ge1 (by rw [le_inv_comm₀ zero_lt_one qp]; linarith only [hq]))).2
  rw [show q ^ 4 = (q ^ 2) ^ 2 by ring, Real.sq_sqrt (Real.sqrt_nonneg x3),
    Real.sq_sqrt (le_of_lt x3p)] at q4
  exact d34 (hx3.symm.trans q4)
/-- The five-coloring theorem on `S^2`: for every `k >= 5` and every surjective coloring
`c : S^2 -> Fin k`, there exists a round circle of `S^2` on which `c` attains at least four
distinct colors. -/
theorem no_five_coloring_twoSphere (k : ℕ) (hk : 5 ≤ k) (c : Sph 2 → Fin k)
    (hc : Function.Surjective c) :
    ∃ C : Set (EuclideanSpace ℝ (Fin 3)), IsRoundSphere 2 2 C ∧
      ∃ s : Finset (Fin k), 4 ≤ s.card ∧
        ∀ i ∈ s, ∃ x : Sph 2, (x : EuclideanSpace ℝ (Fin 3)) ∈ C ∧ c x = i := by
  let f : s3a_P → Fin k := fun q => c (stereoFrom 2 q)
  have sj : Function.Surjective (s3a_pj ∘ f) := fun ⟨v, hv⟩ => by
    obtain ⟨x, hx⟩ := hc ⟨v, by omega⟩
    refine ⟨stereoTo 2 x, ?_⟩
    simp only [Function.comp_apply, f,
      show stereoFrom 2 (stereoTo 2 x) = x from (stereoEquiv 2).symm_apply_apply x, hx]
    rcases (by omega : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4) with rfl | rfl | rfl | rfl | rfl <;>
      rfl
  by_contra hn
  refine (let ⟨_, _, _, _, _, _, _, _, ax⟩ := s3a_nr sj fun K hK q1 h1 q2 h2 q3 h3 q4 h4
    d12 d13 d23 => ?_; s3a_af ax)
  by_contra h4n
  have ne' : ∀ {p q}, (s3a_pj ∘ f) p ≠ (s3a_pj ∘ f) q → f p ≠ f q :=
    fun hp e => hp (congr_arg s3a_pj e)
  refine hn ⟨_, s3a_cs hK, {f q1, f q2, f q3, f q4}, ?_, fun i hi => ?_⟩
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_singleton] <;> simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    · exact ne' fun e => h4n (Or.inr (Or.inr e.symm))
    · exact ⟨ne' d23, ne' fun e => h4n (Or.inr (Or.inl e.symm))⟩
    · exact ⟨ne' d12, ne' d13, ne' fun e => h4n (Or.inl e.symm)⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · exact ⟨stereoFrom 2 q1, ⟨q1, h1, rfl⟩, rfl⟩
    · exact ⟨stereoFrom 2 q2, ⟨q2, h2, rfl⟩, rfl⟩
    · exact ⟨stereoFrom 2 q3, ⟨q3, h3, rfl⟩, rfl⟩
    · exact ⟨stereoFrom 2 q4, ⟨q4, h4, rfl⟩, rfl⟩

private noncomputable def s2_sf {n : ℕ} (u : Euc n) : Sph n :=
 ⟨stereoFromFun u, stereoFromFun_mem_sph u⟩

private noncomputable def s2_np (n : ℕ) : Sph n := ⟨northPole n, northPole_mem_sph n⟩

private def s2_AI {r m : ℕ} (z : Fin (r + 2) → Euc m) : Prop :=
 ∀ i : Fin (r + 2), AffineIndependent ℝ fun k => z (i.succAbove k)

private noncomputable def s2_in {r : ℕ} (i : Fin (r + 1)) (c : Fin r → ℝ) : Fin (r + 1) → ℝ :=
 i.insertNth 0 c

private lemma s2_ie {r : ℕ} (i : Fin (r + 1)) (c : Fin r → ℝ) : s2_in i c i = 0 :=
 Fin.insertNth_apply_same (α := fun _ => ℝ) i 0 c

private lemma s2_ia {r : ℕ} (i : Fin (r + 1)) (c : Fin r → ℝ) (k : Fin r) :
  s2_in i c (i.succAbove k) = c k := Fin.insertNth_apply_succAbove (α := fun _ => ℝ) i 0 c k

private lemma s2_si {r : ℕ} (i : Fin (r + 1)) (c : Fin r → ℝ) :
  ∑ j, s2_in i c j = ∑ k, c k := by
 rw [Fin.sum_univ_succAbove _ i, s2_ie, zero_add]
 exact Finset.sum_congr rfl fun k _ => s2_ia i c k

private lemma s2_sv {r m : ℕ} (i : Fin (r + 1)) (c : Fin r → ℝ) (z : Fin (r + 1) → Euc m) :
  ∑ j, s2_in i c j • z j = ∑ k, c k • z (i.succAbove k) := by
 rw [Fin.sum_univ_succAbove _ i, s2_ie, zero_smul, zero_add]
 exact Finset.sum_congr rfl fun k _ => by rw [s2_ia]

private def s2_m2 {r : ℕ} (a b : ℝ) (t : Fin r → ℝ) : Fin (r + 2) → ℝ :=
 Fin.cases a (Fin.cases b t)

private lemma s2_ms {r : ℕ} (a b : ℝ) (t : Fin r → ℝ) :
  ∑ j, s2_m2 a b t j = a + b + ∑ k, t k := by
 rw [Fin.sum_univ_succ, Fin.sum_univ_succ, ← add_assoc]; rfl

private lemma s2_mv {r m : ℕ} (a b : ℝ) (t : Fin r → ℝ) (z : Fin (r + 2) → Euc m) :
  ∑ j, s2_m2 a b t j • z j = a • z 0 + b • z 1 + ∑ k, t k • z k.succ.succ := by
 rw [Fin.sum_univ_succ, Fin.sum_univ_succ, ← add_assoc]; rfl

private lemma s2_nd {m : ℕ} {a b : ℝ} {x y : Euc m} (ha : a ≠ 0) (h : a • x + b • y = 0) :
  x = (-(b / a)) • y := by
 rw [div_eq_inv_mul, neg_smul, mul_smul, ← smul_neg, ← eq_neg_of_add_eq_zero_left h,
  inv_smul_smul₀ ha]

private lemma s2_01 {r : ℕ} : (0 : Fin (r + 2)) ≠ 1 := fun h => by
 have := congr_arg Fin.val h; simp only [Fin.val_zero, Fin.val_one] at this; omega

private lemma s2_al {r m : ℕ} (z : Fin (r + 1) → Euc m) :
  AffineIndependent ℝ z ↔ LinearIndependent ℝ fun k : Fin r => z k.succ - z 0 := by
 rw [affineIndependent_iff_linearIndependent_vsub ℝ z 0]
 let e : Fin r ≃ {j : Fin (r + 1) // j ≠ 0} :=
  { toFun := fun k => ⟨k.succ, k.succ_ne_zero⟩, invFun := fun j => j.1.pred j.2,
    left_inv := fun k => k.pred_succ, right_inv := fun j => Subtype.ext (j.1.succ_pred j.2) }
 refine ⟨fun h => h.comp e e.injective, fun h => ?_⟩
 rw [show (fun j : {j // j ≠ 0} => z j.1 -ᵥ z 0) = (fun k : Fin r => z k.succ - z 0) ∘ e.symm by
  ext j t; change (z j.1 - z 0) t = (z (j.1.pred j.2).succ - z 0) t; rw [Fin.succ_pred]]
 exact h.comp e.symm e.symm.injective

private lemma s2_ai {r m : ℕ} (z : Fin (r + 1) → Euc m) : AffineIndependent ℝ z ↔
  ∀ c : Fin (r + 1) → ℝ, ∑ j, c j = 0 → ∑ j, c j • z j = 0 → ∀ j, c j = 0 := by
 rw [s2_al, Fintype.linearIndependent_iff]; refine ⟨fun h c hs hl => ?_, fun h a ha k => ?_⟩
 · have hk := h (fun k => c k.succ) (by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
    rw [Fin.sum_univ_succ] at hs hl
    rw [show ∑ k : Fin r, c k.succ = -c 0 by linarith, neg_smul, sub_neg_eq_add, add_comm]
    exact hl)
   rw [Fin.sum_univ_succ, Finset.sum_eq_zero fun k _ => hk k, add_zero] at hs
   exact Fin.cases hs hk
 · refine h (Fin.cases (-∑ l, a l) a)
    (by rw [Fin.sum_univ_succ]; simp only [Fin.cases_zero, Fin.cases_succ, neg_add_cancel]) ?_
    k.succ
   rw [Fin.sum_univ_succ]; simp only [Fin.cases_zero, Fin.cases_succ]
   simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul] at ha
   rwa [neg_smul, ← sub_eq_neg_add]

private lemma s2_fd {r m : ℕ} (z : Fin (r + 2) → Euc m) (hz : s2_AI z) {c : Fin (r + 2) → ℝ}
  (hs : ∑ j, c j = 0) (hl : ∑ j, c j • z j = 0) (hne : ∃ j, c j ≠ 0) (i : Fin (r + 2)) :
  c i ≠ 0 := fun hci => by
 rcases hne with ⟨j0, hj0⟩
 rw [Fin.sum_univ_succAbove c i, hci, zero_add] at hs
 rw [Fin.sum_univ_succAbove (fun j => c j • z j) i, hci, zero_smul, zero_add] at hl
 obtain ⟨k0, rfl⟩ := Fin.exists_succAbove_eq (show j0 ≠ i from fun h => hj0 (h ▸ hci))
 exact hj0 ((s2_ai _).mp (hz i) _ hs hl k0)

private lemma s2_pr {r m : ℕ} (z : Fin (r + 2) → Euc m) (hz : s2_AI z)
  {σ : Fin (r + 2) → Fin (r + 2)} (hσ : Function.Injective σ) : s2_AI (z ∘ σ) := fun i => by
 choose g hg using fun k => Fin.exists_succAbove_eq
  (show σ (i.succAbove k) ≠ σ i from fun h => i.succAbove_ne k (hσ h))
 change AffineIndependent ℝ fun k => z (σ (i.succAbove k))
 rw [show (fun k => z (σ (i.succAbove k))) = fun k => z ((σ i).succAbove (g k)) from
  funext fun k => congr_arg z (hg k).symm]
 exact (hz (σ i)).comp_embedding ⟨g, fun a b h => Fin.succAbove_right_injective
  (hσ ((hg a).symm.trans ((congr_arg (σ i).succAbove h).trans (hg b))))⟩

private lemma s2_fg {r m : ℕ} {z : Fin (r + 1) → Euc m} (hz : AffineIndependent ℝ z) :
  r ≤ Module.finrank ℝ (vectorSpan ℝ (Set.range z)) := by
 have hfr := finrank_span_eq_card ((s2_al z).mp hz); rw [Fintype.card_fin] at hfr
 have hle : Submodule.span ℝ (Set.range fun k : Fin r => z k.succ - z 0) ≤
   vectorSpan ℝ (Set.range z) := Submodule.span_le.mpr (by
  rintro _ ⟨k, rfl⟩; exact vsub_mem_vectorSpan ℝ ⟨k.succ, rfl⟩ ⟨0, rfl⟩)
 have hm := Submodule.finrank_mono hle
 omega

private lemma s2_fl {r m : ℕ} {z : Fin (r + 2) → Euc m} (hz : ¬ AffineIndependent ℝ z) :
  Module.finrank ℝ (vectorSpan ℝ (Set.range z)) ≤ r := by
 obtain ⟨a, ha, k0, hak⟩ := Fintype.not_linearIndependent_iff.mp (mt (s2_al z).mpr hz)
 classical
 let v : Fin (r + 1) → Euc m := fun k => z k.succ - z 0
 let S := (Finset.univ.erase k0).image v
 have hvm : ∀ k, v k ∈ Submodule.span ℝ (S : Set (Euc m)) := fun k => by
  by_cases hk : k = k0
  · subst hk
    have hs := (Finset.add_sum_erase _ (fun l => a l • v l) (Finset.mem_univ k)).trans ha
    rw [show v k = -(a k)⁻¹ • ∑ l ∈ Finset.univ.erase k, a l • v l by
     rw [neg_smul, ← smul_neg, ← eq_neg_of_add_eq_zero_left hs, inv_smul_smul₀ hak]]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun l hl => Submodule.smul_mem _ _
     (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem v hl))))
  · exact Submodule.subset_span (Finset.mem_coe.mpr
     (Finset.mem_image_of_mem v (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)))
 have hvs : vectorSpan ℝ (Set.range z) ≤ Submodule.span ℝ (S : Set (Euc m)) :=
  Submodule.span_le.mpr (by
   rintro _ ⟨_, ⟨j1, rfl⟩, _, ⟨j2, rfl⟩, rfl⟩
   have hj : ∀ j, z j - z 0 ∈ Submodule.span ℝ (S : Set (Euc m)) :=
    Fin.cases (by rw [sub_self]; exact Submodule.zero_mem _) hvm
   change z j1 - z j2 ∈ _; rw [show z j1 - z j2 = z j1 - z 0 - (z j2 - z 0) by abel]
   exact Submodule.sub_mem _ (hj j1) (hj j2))
 have hc : S.card ≤ r := Finset.card_image_le.trans (by
  rw [Finset.card_erase_of_mem (Finset.mem_univ k0), Finset.card_univ, Fintype.card_fin]; omega)
 exact (Submodule.finrank_mono hvs).trans ((finrank_span_le_card (S : Set (Euc m))).trans
  (by simpa only [Finset.coe_sort_coe, Set.toFinset_card, Fintype.card_coe] using hc))

private lemma s2_cs {m N : ℕ} (hm : 1 ≤ m) (hN : m ≤ N) (q : Fin (m + 2) → Sph N) :
  (¬ ∃ T, IsRoundSphere N m T ∧ ∀ j, (q j : Euc (N + 1)) ∈ T) ↔
   AffineIndependent ℝ fun j => (q j : Euc (N + 1)) := by
 let g : Fin (m + 2) → Euc (N + 1) := fun j => q j
 refine ⟨fun hno => ?_, fun hai ⟨_, ⟨P, hdP, rfl, _⟩, hmem⟩ => ?_⟩
 · by_contra hdep; apply hno
   by_cases hne : ∃ j, g j ≠ g 0
   · rcases hne with ⟨j1, hj1⟩
     obtain ⟨Q, hPQ, hfQ⟩ := exists_affineSubspace_of_le (d := m) (affineSpan ℝ (Set.range g))
      ⟨g 0, subset_affineSpan ℝ _ ⟨0, rfl⟩⟩ (by rw [direction_affineSpan]; exact s2_fl hdep)
      (by omega)
     exact ⟨_, isRoundSphere_of_mem_pair Q hfQ (hPQ (subset_affineSpan ℝ _ ⟨0, rfl⟩))
      (hPQ (subset_affineSpan ℝ _ ⟨j1, rfl⟩)) (q 0).2 (q j1).2 hj1.symm,
      fun j => ⟨hPQ (subset_affineSpan ℝ _ ⟨j, rfl⟩), (q j).2⟩⟩
   · have hg0 : g 0 ≠ 0 := fun h => by
      have : ‖g 0‖ = 1 := sph_norm (q 0); rw [h, norm_zero] at this; norm_num at this
     let L := (Submodule.span ℝ ({g 0} : Set (Euc (N + 1)))).toAffineSubspace
     have h0L : g 0 ∈ L := Submodule.subset_span rfl
     obtain ⟨Q, hLQ, hfQ⟩ := exists_affineSubspace_of_le (d := m) L ⟨g 0, h0L⟩
      (by rw [Submodule.toAffineSubspace_direction, finrank_span_singleton hg0]; exact hm)
      (by omega)
     refine ⟨_, isRoundSphere_of_mem_pair Q hfQ (hLQ h0L) (hLQ (Submodule.neg_mem _ h0L)) (q 0).2
      (by rw [mem_sph_iff, norm_neg, sph_norm]) (sph_neg_ne (q 0).2).symm, fun j => ⟨?_, (q j).2⟩⟩
     rw [show (q j : Euc (N + 1)) = g 0 by by_contra h; exact hne ⟨j, h⟩]; exact hLQ h0L
 · have h1 : m + 1 ≤ Module.finrank ℝ (vectorSpan ℝ (Set.range g)) := s2_fg hai
   have h2 := Submodule.finrank_mono (AffineSubspace.direction_le
    (affineSpan_le.mpr (by rintro _ ⟨j, rfl⟩; exact (hmem j).1) : affineSpan ℝ (Set.range g) ≤ P))
   rw [direction_affineSpan, hdP] at h2; omega

private lemma s2_gi {m N : ℕ} (hm : 1 ≤ m) (hN : m ≤ N) (p : Fin (m + 3) → Sph N) :
  (∀ i, ¬ ∃ T, IsRoundSphere N m T ∧ ∀ j, j ≠ i → (p j : Euc (N + 1)) ∈ T) ↔
   s2_AI fun j => (p j : Euc (N + 1)) :=
 forall_congr' fun i => (not_congr (exists_congr fun _ => and_congr_right fun _ =>
  ⟨fun h k => h _ (i.succAbove_ne k),
   fun h _ hj => by obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj; exact h k⟩)).trans
  (s2_cs hm hN fun k => p (i.succAbove k))

private lemma s2_ij {r N : ℕ} {p : Fin (r + 3) → Sph N}
  (hp : s2_AI fun j => (p j : Euc (N + 1))) : Function.Injective p := fun j1 j2 heq => by
 by_contra hne
 obtain ⟨i, hi1, hi2⟩ : ∃ i : Fin (r + 3), j1.1 ≠ i.1 ∧ j2.1 ≠ i.1 := by
  by_cases h0 : j1.1 ≠ 0 ∧ j2.1 ≠ 0
  · exact ⟨⟨0, by omega⟩, h0⟩
  · by_cases h1 : j1.1 ≠ 1 ∧ j2.1 ≠ 1
    · exact ⟨⟨1, by omega⟩, h1⟩
    · exact ⟨⟨2, by omega⟩, show j1.1 ≠ 2 ∧ j2.1 ≠ 2 by omega⟩
 obtain ⟨k1, rfl⟩ := Fin.exists_succAbove_eq fun h => hi1 (congr_arg Fin.val h)
 obtain ⟨k2, rfl⟩ := Fin.exists_succAbove_eq fun h => hi2 (congr_arg Fin.val h)
 exact hne (congr_arg i.succAbove ((hp i).injective (congr_arg Subtype.val heq)))

private def s2_Gl (n N : ℕ) (f : Sph n → Sph N) : Prop :=
 ∃ S, IsRoundSphere n 3 S ∧ ∃ q : Fin 5 → Sph N, Function.Injective q ∧
  (∀ i, ∃ x : Sph n, (x : Euc (n + 1)) ∈ S ∧ f x = q i) ∧
  ∀ i, ¬ ∃ C', IsRoundSphere N 2 C' ∧ ∀ j, j ≠ i → (q j : Euc (N + 1)) ∈ C'

private lemma s2_wc {n N : ℕ} {f : Sph n → Sph N} (hf : IsWeaklyCirclePreserving n N f)
  {M : Sph n → Sph n} (hM : IsMobius n M) : IsWeaklyCirclePreserving n N (f ∘ M) :=
 fun _ hC => by
  obtain ⟨C', hC', hs⟩ := hf _ (isMobius_maps_roundSphere hM hC)
  exact ⟨C', hC', fun x hx => hs (M x) ⟨x, hx, rfl⟩⟩

private lemma s2_gc {n N : ℕ} {f : Sph n → Sph N} {M : Sph n → Sph n} (hM : IsMobius n M)
  (h : s2_Gl n N (f ∘ M)) : s2_Gl n N f := by
 rcases h with ⟨_, hS, q, hi, hm, hg⟩
 exact ⟨_, isMobius_maps_roundSphere hM hS, q, hi,
  fun i => by rcases hm i with ⟨x, hx, hfx⟩; exact ⟨M x, ⟨x, hx, rfl⟩, hfx⟩, hg⟩

private lemma s2_pm {k n : ℕ} {T : Set (Euc (n + 1))} (hT : IsRoundSphere n (k + 1) T) :
  ∃ g : Sph k → Sph n, (∀ x : Sph n, (x : Euc (n + 1)) ∈ T → ∃ z, g z = x) ∧
   ∀ d C, IsRoundSphere k d C → IsRoundSphere n d (sphImage g C) := by
 obtain ⟨A, M, hM, hTeq⟩ := roundSphere_isometric_param hT
 refine ⟨M ∘ isoEmbedSph A, fun x hx => ?_, fun d C hC => ?_⟩
 · rw [hTeq] at hx; rcases hx with ⟨y, ⟨⟨u, hu⟩, _⟩, hMy⟩
   have huS : u ∈ Sph k := by rw [mem_sph_iff, ← A.norm_map, hu, sph_norm]
   exact ⟨⟨u, huS⟩, Subtype.ext (by
    change (M (isoEmbedSph A ⟨u, huS⟩) : Euc (n + 1)) = x
    rw [show isoEmbedSph A ⟨u, huS⟩ = y from Subtype.ext hu, hMy])⟩
 · rw [sphImage_comp]
   have hs : C ⊆ Sph k := by rcases hC with ⟨_, _, rfl, _⟩; exact Set.inter_subset_right
   rw [show sphImage (isoEmbedSph A) C = A '' C from Set.ext fun _ =>
    ⟨fun ⟨z, hz, hw⟩ => ⟨z, hz, hw⟩, fun ⟨u, hu, hw⟩ => ⟨⟨u, hs hu⟩, hu, hw⟩⟩]
   exact isMobius_maps_roundSphere hM (isoEmbed_roundSphere A hC)

private lemma s2_dc {m N : ℕ} (hm : 1 < m) (hN : m + 1 ≤ N)
  (ih : ∀ f0, IsWeaklyCirclePreserving m N f0 → HasGeneralPositionRange m N f0 → s2_Gl m N f0)
  {f : Sph (m + 1) → Sph N} (hf : IsWeaklyCirclePreserving (m + 1) N f)
  {T : Set (Euc (m + 2))} (hT : IsRoundSphere (m + 1) (m + 1) T) (q : Fin (m + 3) → Sph N)
  (hqm : ∀ j, ∃ x : Sph (m + 1), (x : Euc (m + 2)) ∈ T ∧ f x = q j)
  (hqi : s2_AI fun j => (q j : Euc (N + 1))) : s2_Gl (m + 1) N f := by
 obtain ⟨g, hgs, hgr⟩ := s2_pm hT
 rcases ih (f ∘ g) (fun C hC => by
  obtain ⟨C', hC', hs⟩ := hf _ (hgr 2 C hC); exact ⟨C', hC', fun z hz => hs (g z) ⟨z, hz, rfl⟩⟩)
  ⟨q, s2_ij hqi, fun j => by
   rcases hqm j with ⟨x, hx, hfx⟩; obtain ⟨z, rfl⟩ := hgs x hx; exact ⟨z, hfx⟩,
   (s2_gi (by omega) (by omega) q).mpr hqi⟩ with ⟨S0, hS0, r, hri, hrm, hrg⟩
 exact ⟨_, hgr 3 S0 hS0, r, hri,
  fun i => by rcases hrm i with ⟨z, hz, hfz⟩; exact ⟨g z, ⟨z, hz, rfl⟩, hfz⟩, hrg⟩

private lemma s2_tn {n : ℕ} (x0 : Sph n) :
  ∃ M : Sph n → Sph n, IsMobius n M ∧ M (s2_np n) = x0 := by
 let np := northPole n
 by_cases hx : (x0 : Euc (n + 1)) = np
 · exact ⟨id, isMobius_id n, Subtype.ext hx.symm⟩
 · let v : Euc (n + 1) := x0 - np
   have hv : v ≠ 0 := sub_ne_zero.mpr hx
   refine ⟨linIsoSph (reflVecIso v hv), isMobius_linIso _, Subtype.ext ?_⟩
   change np - (2 * inner ℝ np v / ‖v‖ ^ 2) • v = x0
   have hns : ‖v‖ ^ 2 = 2 - 2 * inner ℝ np x0 := by
    dsimp only [v]; rw [norm_sub_sq_real, sph_norm x0, mem_sph_iff.mp (northPole_mem_sph n),
     one_pow, real_inner_comm np (x0 : Euc (n + 1))]; ring
   rw [show 2 * inner ℝ np v = -‖v‖ ^ 2 by
    dsimp only [v]; rw [inner_sub_right, sph_inner_self (northPole_mem_sph n), hns]; ring,
    neg_div, div_self (ne_of_gt (sq_pos_of_pos (norm_pos_iff.mpr hv))), neg_smul,
    sub_neg_eq_add, one_smul, add_sub_cancel]

private lemma s2_sp {r : ℕ} {c : Fin (r + 3) → ℝ} (hc : ∀ j, c j ≠ 0) :
  ∃ (σ : Equiv.Perm (Fin (r + 3))) (ε : ℝ), ε ≠ 0 ∧ 0 < ε * c (σ 0) ∧ 0 < ε * c (σ 1) := by
 let i2 : Fin (r + 3) := ⟨2, by omega⟩
 obtain ⟨j1, j2, hj, hpr⟩ : ∃ j1 j2, j1 ≠ j2 ∧ 0 < c j1 * c j2 := by
  by_cases h1 : 0 < c 0 * c 1
  · exact ⟨0, 1, s2_01, h1⟩
  · by_cases h2 : 0 < c 0 * c i2
    · exact ⟨0, i2, fun h => by
       have : (0 : Fin (r + 3)).1 = 2 := congr_arg Fin.val h
       simp only [Fin.val_zero] at this; omega, h2⟩
    · refine ⟨1, i2, fun h => ?_, lt_of_le_of_ne ?_ (mul_ne_zero (hc 1) (hc i2)).symm⟩
      · have : (1 : Fin (r + 3)).1 = 2 := congr_arg Fin.val h
        simp only [Fin.val_one] at this; omega
      · have := mul_nonneg_of_nonpos_of_nonpos (le_of_not_gt h1) (le_of_not_gt h2)
        nlinarith [mul_self_pos.mpr (hc 0)]
 let τ := Equiv.swap (0 : Fin (r + 3)) j1
 let σ := (Equiv.swap 1 (τ j2)).trans τ
 have hne : (0 : Fin (r + 3)) ≠ τ j2 := fun h => hj ((Equiv.swap_apply_left 0 j1).symm.trans
  ((congr_arg τ h).trans (Equiv.swap_apply_self 0 j1 j2)))
 have h0 : σ 0 = j1 := by
  change τ (Equiv.swap 1 (τ j2) 0) = j1
  rw [Equiv.swap_apply_of_ne_of_ne s2_01 hne, Equiv.swap_apply_left]
 have h1 : σ 1 = j2 := by
  change τ (Equiv.swap 1 (τ j2) 1) = j2; rw [Equiv.swap_apply_left, Equiv.swap_apply_self]
 exact (lt_or_gt_of_ne (hc j1)).elim
  (fun h => ⟨σ, -1, by norm_num, by rw [h0]; linarith, by rw [h1]; nlinarith⟩)
  fun h => ⟨σ, 1, one_ne_zero, by rwa [h0, one_mul], by rw [h1, one_mul]; nlinarith⟩

private def s2_lp {r : ℕ} (σ : Equiv.Perm (Fin r)) : Fin (r + 1) → Fin (r + 1) :=
 Fin.lastCases (Fin.last r) fun j => (σ j).castSucc

private lemma s2_rd {m : ℕ} (hm : 1 < m) {y : Fin (m + 3) → Euc (m + 1)} (hy : s2_AI y)
  {c : Fin (m + 3) → ℝ} (hc : ∀ j, c j ≠ 0) (hc0 : 0 < c 0) (hc1 : 0 < c 1)
  (hcs : ∑ j, c j = 0) (hcl : ∑ j, c j • y j = 0) (hc01 : c 0 • y 0 + c 1 • y 1 = 0) :
  let u : Fin (m + 1) → Euc (m + 1) := fun i => y i.succ.succ
  let V2 := Submodule.span ℝ ({y 0, u 0} : Set (Euc (m + 1)))
  Module.finrank ℝ (Submodule.span ℝ (Set.range u)) = m ∧ u 0 ≠ 0 ∧ y 0 ≠ 0 ∧
   Module.finrank ℝ V2 = 2 ∧ y 0 ∈ V2 ∧ y 1 ∈ V2 ∧ u 0 ∈ V2 := by
 intro u V2; let H := Submodule.span ℝ (Set.range u)
 rw [Fin.sum_univ_succ, Fin.sum_univ_succ, ← add_assoc] at hcs hcl
 change (c 0 • y 0 + c 1 • y 1) + ∑ i, c i.succ.succ • u i = 0 at hcl
 rw [hc01, zero_add] at hcl
 have hsp : 0 < c 0 + c 1 := add_pos hc0 hc1
 have huli : ∀ i : Fin (m + 1), LinearIndependent ℝ fun k : Fin m => u (i.succAbove k) := by
  intro i; rw [Fintype.linearIndependent_iff]; intro a ha k0; by_contra hak
  let S := ∑ k, a k
  let d := s2_m2 (-S / (c 0 + c 1) * c 0) (-S / (c 0 + c 1) * c 1) (s2_in i a)
  exact s2_fd y hy (c := d)
   (by rw [s2_ms, s2_si, ← mul_add, div_mul_cancel₀ _ (ne_of_gt hsp), neg_add_cancel])
   (by rw [s2_mv, mul_smul, mul_smul, ← smul_add, hc01, smul_zero, zero_add,
    s2_sv i a u, ha])
   ⟨(i.succAbove k0).succ.succ, by simpa only [d, s2_m2, Fin.cases_succ, s2_ia] using hak⟩
   i.succ.succ (s2_ie i a)
 have hHeq : H = Submodule.span ℝ (Set.range fun k : Fin m => u k.succ) :=
  le_antisymm (Submodule.span_le.mpr (by
   rintro _ ⟨i, rfl⟩; refine Fin.cases ?_ (fun k => Submodule.subset_span ⟨k, rfl⟩) i
   have h0 := hcl; rw [Fin.sum_univ_succ] at h0
   let i2 : Fin (m + 3) := (0 : Fin (m + 1)).succ.succ
   rw [show u 0 = -(c i2)⁻¹ • ∑ k : Fin m, c k.succ.succ.succ • u k.succ by
    rw [neg_smul, ← smul_neg, ← eq_neg_of_add_eq_zero_left h0, inv_smul_smul₀ (hc i2)]]
   exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))))
   (Submodule.span_mono fun _ ⟨k, hk⟩ => ⟨k.succ, hk⟩)
 have hli0 : LinearIndependent ℝ fun k : Fin m => u k.succ := huli 0
 have hu0 : u 0 ≠ 0 := by
  have h0 : (⟨1, by omega⟩ : Fin (m + 1)).succAbove ⟨0, by omega⟩ = 0 :=
   Fin.succAbove_of_castSucc_lt _ _ Nat.zero_lt_one
  simpa only [h0] using (huli ⟨1, by omega⟩).ne_zero ⟨0, by omega⟩
 have hy0H : y 0 ∉ H := fun h => by
  rw [hHeq, Submodule.mem_span_range_iff_exists_fun] at h; rcases h with ⟨b, hb⟩
  let bE : Fin (m + 1) → ℝ := Fin.cases 0 b
  let T := ∑ i : Fin (m + 1), c i.succ.succ; let S := -1 + ∑ i, bE i
  have hTn : T ≠ 0 := by change c 0 + c 1 + T = 0 at hcs; linarith
  refine s2_fd y hy (c := s2_m2 (-1) 0 fun i => bE i - S / T * c i.succ.succ)
   (by rw [s2_ms, add_zero, Finset.sum_sub_distrib, ← Finset.mul_sum,
    div_mul_cancel₀ S hTn]; dsimp only [S]; ring) ?_
   ⟨0, by change (-1 : ℝ) ≠ 0; norm_num⟩ 1 rfl
  rw [s2_mv, zero_smul, add_zero]
  simp only [sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum]
  have hbl : ∑ i, bE i • u i = y 0 := by
   rw [Fin.sum_univ_succ]; simpa only [bE, Fin.cases_zero, Fin.cases_succ, zero_smul, zero_add]
  change (-1 : ℝ) • y 0 + (∑ i, bE i • u i - (S / T) • ∑ i, c i.succ.succ • u i) = 0
  rw [hbl, hcl, smul_zero, sub_zero, neg_one_smul, neg_add_cancel]
 have hfrV : Module.finrank ℝ V2 = 2 := by
  have hli : LinearIndependent ℝ ![y 0, u 0] := Fintype.linearIndependent_iff.mpr fun a ha => by
   rw [Fin.sum_univ_two] at ha; change a 0 • y 0 + a 1 • u 0 = 0 at ha
   have ha0 : a 0 = 0 := by
    by_contra h0; apply hy0H; rw [s2_nd h0 ha]
    exact H.smul_mem _ (Submodule.subset_span ⟨0, rfl⟩)
   rw [ha0, zero_smul, zero_add] at ha
   exact Fin.cases ha0 (Fin.cases ((smul_eq_zero.mp ha).resolve_right hu0) fun t => t.elim0)
  have hrg : Set.range ![y 0, u 0] = {y 0, u 0} := Set.ext fun _ => by
   simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  change Module.finrank ℝ (Submodule.span ℝ ({y 0, u 0} : Set (Euc (m + 1)))) = 2
  rw [← hrg, finrank_span_eq_card hli, Fintype.card_fin]
 have hy0V : y 0 ∈ V2 := Submodule.subset_span (Set.mem_insert _ _)
 exact ⟨by change Module.finrank ℝ H = m; rw [hHeq, finrank_span_eq_card hli0, Fintype.card_fin],
  hu0,
  fun h => hy0H (by rw [h]; exact H.zero_mem), hfrV, hy0V,
  by rw [s2_nd (ne_of_gt hc1) ((add_comm _ _).trans hc01)]; exact V2.smul_mem _ hy0V,
  Submodule.subset_span (Set.mem_insert_of_mem _ rfl)⟩

private lemma s2_bq {r m : ℕ} {g : Fin (r + 1) → Euc m} (hg : AffineIndependent ℝ g)
  {w1 w2 : Fin (r + 1) → ℝ} (h₁ : ∑ k, w1 k = 1) (h₂ : ∑ k, w2 k = 1)
  (he : ∑ k, w1 k • g k = ∑ k, w2 k • g k) : w1 = w2 :=
 funext fun k => sub_eq_zero.mp <| (s2_ai g).mp hg (fun l => w1 l - w2 l)
  (by rw [Finset.sum_sub_distrib, h₁, h₂, sub_self])
  (by simp only [sub_smul, Finset.sum_sub_distrib, he, sub_self]) k

private lemma s2_aj {r m : ℕ} {g : Fin (r + 1) → Euc m} (hg : AffineIndependent ℝ g)
  {z : Euc m} (hz : ¬ ∃ w : Fin (r + 1) → ℝ, ∑ k, w k = 1 ∧ ∑ k, w k • g k = z ∧ ∃ k, w k = 0) :
  s2_AI (Fin.cases z g : Fin (r + 2) → Euc m) := by
 refine Fin.cases hg fun k0 => (s2_ai _).mpr fun c hs hl => ?_
 rw [Fin.sum_univ_succ] at hs hl
 simp only [Fin.succ_succAbove_zero, Fin.succ_succAbove_succ, Fin.cases_zero, Fin.cases_succ] at hl
 by_cases hc0 : c 0 = 0
 · rw [hc0, zero_add] at hs; rw [hc0, zero_smul, zero_add] at hl
   have hd := (s2_ai g).mp hg (s2_in k0 fun l => c l.succ)
    (by rwa [s2_si]) (by rwa [s2_sv])
   exact Fin.cases hc0 fun l => by simpa only [s2_ia] using hd (k0.succAbove l)
 · exfalso; refine hz ⟨s2_in k0 fun l => -(c l.succ / c 0), ?_, ?_, k0, s2_ie _ _⟩
   · rw [s2_si, Finset.sum_neg_distrib, ← Finset.sum_div, ← neg_div,
      show -(∑ l : Fin r, c l.succ) = c 0 by linarith, div_self hc0]
   · rw [s2_sv, show ∑ l, (-(c l.succ / c 0)) • g (k0.succAbove l) =
       (c 0)⁻¹ • -(∑ l, c l.succ • g (k0.succAbove l)) by
      rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun l _ => by rw [neg_smul, div_eq_inv_mul, mul_smul],
      ← eq_neg_of_add_eq_zero_left hl, inv_smul_smul₀ hc0]

private lemma s2_ry {l : ℕ} {y0 y1 v o : Euc l} {R c0 c1 : ℝ} (h0 : ‖y0 - o‖ = R)
  (h1 : ‖y1 - o‖ = R) (hc0 : 0 < c0) (hc1 : 0 < c1) (h01 : c0 • y0 + c1 • y1 = 0)
  (hy0 : y0 ≠ 0) (hv : v ≠ 0) : 0 < R ∧ ∃ t : ℝ, t • v ∈ Metric.sphere o R := by
 let k := c0 / c1; have hk : 0 < k := div_pos hc0 hc1
 have hd0 : ‖y0‖ ^ 2 - 2 * inner ℝ y0 o + ‖o‖ ^ 2 = R ^ 2 := by rw [← norm_sub_sq_real, h0]
 have hd1 : k ^ 2 * ‖y0‖ ^ 2 + 2 * k * inner ℝ y0 o + ‖o‖ ^ 2 = R ^ 2 := by
  have hy1 := s2_nd (ne_of_gt hc1) ((add_comm _ _).trans h01)
  have h := norm_sub_sq_real y1 o; rw [h1, hy1, neg_smul] at h
  rw [norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_neg_left, inner_smul_left,
   starRingEnd_apply, star_trivial] at h; dsimp only [k]; linarith
 have ho : ‖o‖ ^ 2 < R ^ 2 := by nlinarith [mul_pos hk (sq_pos_of_pos (norm_pos_iff.mpr hy0))]
 have hRn : 0 ≤ R := h0 ▸ norm_nonneg _
 let a := ‖v‖ ^ 2; let b := inner ℝ v o; let c := ‖o‖ ^ 2 - R ^ 2
 have ha : 0 < a := sq_pos_of_pos (norm_pos_iff.mpr hv)
 let s := Real.sqrt (b ^ 2 - a * c)
 have hs2 : s ^ 2 = b ^ 2 - a * c := Real.sq_sqrt (by dsimp only [c]; nlinarith [sq_nonneg b])
 let t := (b + s) / a
 have hat := mul_div_cancel₀ (b + s) (ne_of_gt ha)
 have hq : a * t ^ 2 - 2 * b * t + c = 0 := by
  have : (a * t - b) ^ 2 = b ^ 2 - a * c := by rw [show a * t - b = s by linarith, hs2]
  nlinarith
 have hsq : ‖t • v - o‖ ^ 2 = R ^ 2 := by
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_left,
   starRingEnd_apply, star_trivial]; dsimp only [a, b, c] at hq; linarith
 exact ⟨by nlinarith [sq_nonneg ‖o‖], t,
  mem_sphere_iff_norm.mpr (by nlinarith [norm_nonneg (t • v - o)])⟩

private def s2_FD {m N : ℕ} (p : Fin (m + 4) → Sph N) (μ : Fin (m + 4) → ℝ) : Prop :=
 (∀ s, μ s ≠ 0) ∧ μ 1 = 1 ∧ ∑ s, μ s = 0 ∧ ∑ s, μ s • (p s : Euc (N + 1)) = 0

private lemma s2_mf {m N : ℕ} {p : Fin (m + 4) → Sph N}
  (hp : s2_AI fun s => (p s : Euc (N + 1))) {d : Fin (m + 4) → ℝ} (hs : ∑ s, d s = 0)
  (hl : ∑ s, d s • (p s : Euc (N + 1)) = 0) (h1 : d 1 ≠ 0) : s2_FD p fun s => d s / d 1 :=
 ⟨fun s => div_ne_zero (s2_fd (fun t => (p t : Euc (N + 1))) hp hs hl ⟨1, h1⟩ s) h1,
  div_self h1, by simp only [← Finset.sum_div, hs, zero_div],
  by simp only [div_eq_inv_mul, mul_smul, ← Finset.smul_sum, hl, smul_zero]⟩

private def s2_T1 {m : ℕ} (w : Fin (m + 2) → ℝ) (i : Fin (m + 1)) : Prop :=
 w i.castSucc = 0 ∧ w (Fin.last (m + 1)) = 0

private def s2_T2 {m N : ℕ} (p : Fin (m + 4) → Sph N) (w : Fin (m + 2) → ℝ)
  (i : Fin (m + 1)) : Prop :=
 ∃ μ β ki, s2_FD p μ ∧ β ≠ 0 ∧ w i.castSucc = β * μ i.castSucc.succ.succ ∧
  w (Fin.last (m + 1)) = β * μ (Fin.last (m + 3)) ∧ w (ki : Fin (m + 1)).castSucc = 0

private lemma s2_z0 {m : ℕ} (i : Fin (m + 1)) : i.succ.succ.succAbove 0 = 0 :=
 Fin.succAbove_of_castSucc_lt _ _
  (by simp only [Fin.lt_def, Fin.val_succ]; exact Nat.zero_lt_succ _)

private lemma s2_z1 {m : ℕ} (i : Fin (m + 1)) : i.succ.succ.succAbove 1 = 1 :=
 Fin.succAbove_of_castSucc_lt _ _
  (by simp only [Fin.lt_def, Fin.val_succ, Fin.val_castSucc, Fin.val_one]; omega)

private def s2_cp {m N : ℕ} (p : Fin (m + 4) → Sph N) (i : Fin (m + 1)) (qi : Sph N) :
  Fin (m + 3) → Sph N := Fin.cases qi fun t => p (i.succ.succ.succAbove t).castSucc

private lemma s2_dh {m N : ℕ} {p : Fin (m + 4) → Sph N}
  (hp : s2_AI fun s => (p s : Euc (N + 1))) (i : Fin (m + 1)) (qi : Sph N)
  {w : Fin (m + 2) → ℝ} (hws : ∑ k, w k = 1)
  (hwe : ∑ k, w k • (p k.succ.succ : Euc (N + 1)) = qi) (hwz : ∃ k, w k = 0)
  (hdep : ¬ s2_AI fun s => (s2_cp p i qi s : Euc (N + 1))) :
  s2_T1 w i ∨ s2_T2 p w i := by
 let pv : Fin (m + 4) → Euc (N + 1) := fun s => p s
 let Qi : Fin (m + 3) → Euc (N + 1) := fun s => s2_cp p i qi s
 obtain ⟨r, c, ⟨l0, hl₀⟩, hcs, hcl⟩ : ∃ (r : Fin (m + 3)) (c : Fin (m + 2) → ℝ),
   (∃ l, c l ≠ 0) ∧ ∑ l, c l = 0 ∧ ∑ l, c l • Qi (r.succAbove l) = 0 := by
  by_contra h; exact hdep fun r => (s2_ai _).mpr fun c hs hl l => by
   by_contra hn; exact h ⟨r, c, ⟨l, hn⟩, hs, hl⟩
 let g := s2_in r c
 have hgs : ∑ s, g s = 0 := (s2_si r c).trans hcs
 have hgl : ∑ s, g s • Qi s = 0 := (s2_sv r c Qi).trans hcl
 have hgn : g (r.succAbove l0) ≠ 0 := by simpa only [g, s2_ia] using hl₀
 have hγ : g 0 ≠ 0 := fun hg0 => by
  rw [Fin.sum_univ_succ, hg0, zero_add] at hgs
  rw [Fin.sum_univ_succ, hg0, zero_smul, zero_add] at hgl
  have hsub : AffineIndependent ℝ fun t : Fin (m + 2) => Qi t.succ := by
   rw [show (fun t : Fin (m + 2) => Qi t.succ) =
     fun t => pv ((Fin.last (m + 3)).succAbove (i.succ.succ.succAbove t)) by
    ext t; simp only [Qi, pv, s2_cp, Fin.cases_succ, Fin.succAbove_last]]
   exact (hp (Fin.last (m + 3))).comp_embedding ⟨_, Fin.succAbove_right_injective⟩
  exact hgn (Fin.cases hg0 ((s2_ai _).mp hsub _ hgs hgl) (r.succAbove l0))
 let i2 : Fin (m + 3) := (1 : Fin (m + 2)).succ
 let η := s2_in i fun l : Fin m => g l.succ.succ.succ
 have hηs : g 0 + g 1 + g i2 + ∑ j, η j = 0 := by
  rw [s2_si]; rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ] at hgs
  change g 0 + (g 1 + (g i2 + ∑ l : Fin m, g l.succ.succ.succ)) = 0 at hgs; linarith
 have hηl : g 0 • (qi : Euc (N + 1)) + g 1 • pv 0 + g i2 • pv 1 +
   ∑ j : Fin (m + 1), η j • pv j.castSucc.succ.succ = 0 := by
  rw [s2_sv i _ fun j => pv j.castSucc.succ.succ]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ] at hgl
  have hq1 : Qi 1 = pv 0 := by
   change pv (i.succ.succ.succAbove 0).castSucc = _; rw [s2_z0, Fin.castSucc_zero]
  have hq2 : Qi i2 = pv 1 := by
   change pv (i.succ.succ.succAbove 1).castSucc = _; rw [s2_z1]; rfl
  have hqr : ∀ l : Fin m, Qi l.succ.succ.succ = pv (i.succAbove l).castSucc.succ.succ := by
   intro l; change pv (i.succ.succ.succAbove l.succ.succ).castSucc = _
   rw [Fin.succ_succAbove_succ, Fin.succ_succAbove_succ, Fin.succ_castSucc, Fin.succ_castSucc]
  change g 0 • (qi : Euc (N + 1)) + (g 1 • Qi 1 + (g i2 • Qi i2 +
   ∑ l : Fin m, g l.succ.succ.succ • Qi l.succ.succ.succ)) = 0 at hgl
  simp only [hq1, hq2, hqr] at hgl; simpa only [add_assoc] using hgl
 let bL := Fin.last (m + 1); let pL := Fin.last (m + 3)
 have hL : bL.succ.succ = pL := by dsimp only [bL, pL]; rw [Fin.succ_last, Fin.succ_last]
 let dT : Fin (m + 2) → ℝ := Fin.lastCases (g 0 * w bL) fun j => g 0 * w j.castSucc + η j
 let d := s2_m2 (g 1) (g i2) dT
 have hds : ∑ s, d s = 0 := by
  rw [s2_ms, Fin.sum_univ_castSucc]
  simp only [dT, Fin.lastCases_last, Fin.lastCases_castSucc, Finset.sum_add_distrib,
   ← Finset.mul_sum]
  have : g 0 * ∑ j : Fin (m + 1), w j.castSucc + g 0 * w bL = g 0 := by
   rw [← mul_add, ← Fin.sum_univ_castSucc, hws, mul_one]
  linarith
 have hdl : ∑ s, d s • pv s = 0 := by
  rw [s2_mv, Fin.sum_univ_castSucc]
  simp only [dT, Fin.lastCases_last, Fin.lastCases_castSucc, add_smul, Finset.sum_add_distrib]
  have hqe : ∑ j : Fin (m + 1), (g 0 * w j.castSucc) • pv j.castSucc.succ.succ +
    (g 0 * w bL) • pv bL.succ.succ = g 0 • (qi : Euc (N + 1)) := by
   rw [← hwe, Fin.sum_univ_castSucc fun k : Fin (m + 2) => w k • pv k.succ.succ,
    smul_add, Finset.smul_sum]; simp only [mul_smul, bL]
  rw [← hηl, ← hqe]; abel
 have hdi : d i.castSucc.succ.succ = g 0 * w i.castSucc := by
  simp only [d, dT, η, s2_m2, Fin.cases_succ, Fin.lastCases_castSucc, s2_ie, add_zero]
 have hdl0 : d pL = g 0 * w bL := by
  rw [← hL]; simp only [d, dT, s2_m2, Fin.cases_succ, bL, Fin.lastCases_last]
 by_cases hg12 : g 1 = 0 ∨ g i2 = 0
 · have hd0 : ∀ s, d s = 0 := fun s => by
    by_contra hn; have hf := s2_fd pv hp hds hdl ⟨s, hn⟩; exact hg12.elim (hf 0) (hf 1)
   exact Or.inl ⟨(mul_eq_zero.mp (hdi.symm.trans (hd0 _))).resolve_left hγ,
    (mul_eq_zero.mp (hdl0.symm.trans (hd0 _))).resolve_left hγ⟩
 · have hg2 : g i2 ≠ 0 := fun h => hg12 (Or.inr h)
   have hμ := s2_mf hp hds hdl hg2; let β := g i2 / g 0; have hβ := div_ne_zero hg2 hγ
   have hll : w bL = β * (d pL / d 1) := by
    change w bL = _ / _ * (_ / g i2); rw [hdl0]; field_simp
   rcases hwz with ⟨k, hk⟩
   exact Or.inr (Fin.lastCases
    (fun hl => False.elim (mul_ne_zero hβ (hμ.1 pL) (hll.symm.trans hl)))
    (fun ki hki => ⟨_, β, ki, hμ, hβ,
     by change _ = _ / _ * (_ / g i2); rw [hdi]; field_simp, hll, hki⟩) k hk)

private lemma s2_tr {N : ℕ} {x y z : Euc (N + 1)} (hx : x ∈ Sph N) (hy : y ∈ Sph N)
  (hz : z ∈ Sph N) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) {a b c : ℝ}
  (hs : a + b + c = 0) (hl : a • x + b • y + c • z = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
 have hc : c = 0 := by
  by_contra hcn
  have hr : ∀ t : ℝ, -c⁻¹ * t = -t / c := fun _ => by ring
  have hz2 : z = x + (-b / c) • (y - x) := by
   rw [← inv_smul_smul₀ hcn z, eq_neg_of_add_eq_zero_right hl, smul_neg, smul_add, neg_add,
    ← neg_smul, ← neg_smul, smul_smul, smul_smul, hr, hr,
    show -a / c = 1 - -b / c by field_simp; linarith, sub_smul, one_smul, smul_sub]; abel
  exact (line_inter_sph_eq hx hy hz hz2).elim hxz.symm hyz.symm
 rw [hc, add_zero] at hs; rw [hc, zero_smul, add_zero] at hl
 have hb : b = -a := by linarith
 rw [hb, neg_smul, ← sub_eq_add_neg, ← smul_sub] at hl
 have ha := (smul_eq_zero.mp hl).resolve_right (sub_ne_zero.mpr hxy)
 exact ⟨ha, by rw [hb, ha, neg_zero], hc⟩

private lemma s2_fv {m N : ℕ} (hN : 2 ≤ N) {p : Fin (m + 4) → Sph N}
  (hp : s2_AI fun s => (p s : Euc (N + 1))) (q : Fin (m + 1) → Sph N)
  (lam : Fin (m + 1) → Fin (m + 2) → ℝ) (hls : ∀ i, ∑ k, lam i k = 1)
  (hle : ∀ i, ∑ k, lam i k • (p k.succ.succ : Euc (N + 1)) = q i)
  (hd : ∀ i, s2_T1 (lam i) i ∨ s2_T2 p (lam i) i) :
  ∃ a b, let r : Fin 5 → Sph N := ![p 0, p 1, p (Fin.last (m + 3)), q a, q b]
   Function.Injective r ∧
    ∀ i, ¬ ∃ C', IsRoundSphere N 2 C' ∧ ∀ j, j ≠ i → (r j : Euc (N + 1)) ∈ C' := by
 let pv : Fin (m + 4) → Euc (N + 1) := fun s => p s
 let bL := Fin.last (m + 1); let pL := Fin.last (m + 3)
 have hL : bL.succ.succ = pL := by dsimp only [bL, pL]; rw [Fin.succ_last, Fin.succ_last]
 let wL : Fin (m + 2) → ℝ := fun k => if k = bL then 1 else 0
 have hwLs : ∑ k, wL k = 1 := by simp only [wL, Finset.sum_ite_eq', Finset.mem_univ, if_true]
 have hwLe : ∑ k, wL k • pv k.succ.succ = pv pL := by
  simp only [wL, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true, hL]
 have hbi : AffineIndependent ℝ fun k : Fin (m + 2) => pv k.succ.succ :=
  (hp 0).comp_embedding ⟨Fin.succ, Fin.succ_injective _⟩
 have hqL : ∀ i, (q i : Euc (N + 1)) ≠ pv pL := fun i heq => by
  have hl := s2_bq hbi (hls i) hwLs ((hle i).trans (heq.trans hwLe.symm))
  rcases hd i with ⟨_, hl0⟩ | ⟨μ, β, _, hμ, hβ, hli, _, _⟩
  · have h1 := congr_fun hl bL; simp only [wL, if_true] at h1; linarith
  · have h1 := congr_fun hl i.castSucc; simp only [wL, bL, if_neg i.castSucc_ne_last] at h1
    exact mul_ne_zero hβ (hμ.1 _) (hli.symm.trans h1)
 have hμu : ∀ {μ₁ μ₂}, s2_FD p μ₁ → s2_FD p μ₂ → μ₁ = μ₂ :=
  fun {μ₁ μ₂} h1 h2 => funext fun s => by
   let e : Fin (m + 4) → ℝ := fun t => μ₁ t - μ₂ t
   have hes : ∑ t, e t = 0 := by
    simp only [e, Finset.sum_sub_distrib, h1.2.2.1, h2.2.2.1, sub_self]
   have hel : ∑ t, e t • pv t = 0 := by
    simp only [e, sub_smul, Finset.sum_sub_distrib]; rw [h1.2.2.2, h2.2.2.2, sub_self]
   have h0 : e 1 = 0 := by simp only [e, h1.2.1, h2.2.1, sub_self]
   exact sub_eq_zero.mp (by by_contra hn; exact s2_fd pv hp hes hel ⟨s, hn⟩ 1 h0)
 obtain ⟨a, b, hqab, hcs⟩ : ∃ a b, (q a : Euc (N + 1)) ≠ q b ∧
   ((s2_T1 (lam a) a ∧ lam a b.castSucc ≠ 0) ∨
    (s2_T2 p (lam a) a ∧ s2_T2 p (lam b) b ∧ lam a b.castSucc = 0)) := by
  by_cases hx : ∃ a, s2_T1 (lam a) a
  · rcases hx with ⟨a, haI⟩
    obtain ⟨b, hlb⟩ : ∃ b : Fin (m + 1), lam a b.castSucc ≠ 0 := by
     by_contra h; have hs := hls a
     rw [Fin.sum_univ_castSucc, haI.2, add_zero,
      Finset.sum_eq_zero fun j _ => by by_contra hj; exact h ⟨j, hj⟩] at hs; norm_num at hs
    refine ⟨a, b, fun heq => ?_, Or.inl ⟨haI, hlb⟩⟩
    have hl := s2_bq hbi (hls a) (hls b) ((hle a).trans (heq.trans (hle b).symm))
    exact (hd b).elim (fun hb => hlb ((congr_fun hl b.castSucc).trans hb.1))
     fun ⟨μ, β, _, hμ, hβ, _, hbl, _⟩ =>
      mul_ne_zero hβ (hμ.1 _) (hbl.symm.trans ((congr_fun hl bL).symm.trans haI.2))
  · have hII : ∀ i, s2_T2 p (lam i) i := fun i => (hd i).resolve_left fun h => hx ⟨i, h⟩
    rcases hII 0 with ⟨μa, βa, ka, hμa, hβa, ha0, hal, haka⟩
    refine ⟨0, ka, fun heq => ?_, Or.inr ⟨⟨μa, βa, ka, hμa, hβa, ha0, hal, haka⟩, hII ka, haka⟩⟩
    have hl := s2_bq hbi (hls 0) (hls ka) ((hle 0).trans (heq.trans (hle ka).symm))
    rcases hII ka with ⟨μb, βb, _, hμb, hβb, hbb, _, _⟩
    exact mul_ne_zero hβb (hμb.1 _) (hbb.symm.trans ((congr_fun hl ka.castSucc).symm.trans haka))
 let r : Fin 5 → Sph N := ![p 0, p 1, p pL, q a, q b]
 have hgp : s2_AI fun j => (r j : Euc (N + 1)) := fun idx => (s2_ai _).mpr fun c hc hl l0 => by
  by_contra hcl₀; let e := s2_in idx c
  have hei : e idx = 0 := s2_ie idx c
  have hen : e (idx.succAbove l0) ≠ 0 := by simpa only [e, s2_ia] using hcl₀
  have hes : e 0 + e 1 + e 2 + e 3 + e 4 = 0 := by
   have hs := (s2_si idx c).trans hc
   rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_two] at hs
   change e 0 + (e 1 + (e 2 + (e 3 + e 4))) = 0 at hs; linarith
  have hel : e 0 • pv 0 + e 1 • pv 1 + e 2 • pv pL +
    e 3 • (q a : Euc (N + 1)) + e 4 • (q b : Euc (N + 1)) = 0 := by
   have h := (s2_sv idx c fun j => (r j : Euc (N + 1))).trans hl
   rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_two] at h
   change e 0 • pv 0 + (e 1 • pv 1 + (e 2 • pv pL +
    (e 3 • (q a : Euc (N + 1)) + e 4 • (q b : Euc (N + 1))))) = 0 at h
   simpa only [add_assoc] using h
  let dT : Fin (m + 2) → ℝ := fun k => e 2 * wL k + e 3 * lam a k + e 4 * lam b k
  let d := s2_m2 (e 0) (e 1) dT
  have hds : ∑ s, d s = 0 := by
   rw [s2_ms]; simp only [dT, Finset.sum_add_distrib, ← Finset.mul_sum, hwLs, hls, mul_one]
   linarith
  have hdl : ∑ s, d s • pv s = 0 := by
   rw [s2_mv]
   simp only [dT, add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, hwLe]
   rw [hle a, hle b]; simpa only [add_assoc] using hel
  have hde : ∃ s, d s ≠ 0 := by
   by_contra hall
   have h0 : e 0 = 0 := by by_contra h; exact hall ⟨0, h⟩
   have h1 : e 1 = 0 := by by_contra h; exact hall ⟨1, h⟩
   rw [h0, h1, zero_add, zero_add] at hes
   rw [h0, h1, zero_smul, zero_smul, zero_add, zero_add] at hel
   obtain ⟨h2, h3, h4⟩ := s2_tr (p pL).2 (q a).2 (q b).2 (hqL a).symm (hqL b).symm hqab hes hel
   have hez : ∀ t : Fin 5, e t = 0 := by
    rintro ⟨_ | _ | _ | _ | _ | _, _⟩; exacts [h0, h1, h2, h3, h4, by omega]
   exact hen (hez _)
  have hdf := s2_fd pv hp hds hdl hde; have he1 : e 1 ≠ 0 := hdf 1
  let μ : Fin (m + 4) → ℝ := fun s => d s / d 1; have hμ := s2_mf hp hds hdl he1
  have hmj : ∀ j : Fin (m + 1),
    e 3 * lam a j.castSucc + e 4 * lam b j.castSucc = e 1 * μ j.castSucc.succ.succ := by
   intro j; change _ = e 1 * (d _ / e 1); rw [mul_div_cancel₀ _ he1]
   simp only [d, s2_m2, Fin.cases_succ, dT, wL, bL, if_neg j.castSucc_ne_last, mul_zero,
    zero_add]
  have hmL : e 2 + e 3 * lam a bL + e 4 * lam b bL = e 1 * μ pL := by
   change _ = e 1 * (d pL / e 1); rw [mul_div_cancel₀ _ he1, ← hL]
   simp only [d, s2_m2, Fin.cases_succ, dT, wL, if_true, mul_one]
  have hzi : ∀ i, ∃ j : Fin (m + 1), lam i j.castSucc = 0 := fun i =>
   (hd i).elim (fun h => ⟨i, h.1⟩) fun ⟨_, _, ki, _, _, _, _, hki⟩ => ⟨ki, hki⟩
  have he3 : e 3 ≠ 0 := fun h0 => by
   obtain ⟨j, hj⟩ := hzi b; have hm := hmj j; rw [h0, hj, zero_mul, mul_zero, add_zero] at hm
   exact mul_ne_zero he1 (hμ.1 _) hm.symm
  have he4 : e 4 ≠ 0 := fun h0 => by
   obtain ⟨j, hj⟩ := hzi a; have hm := hmj j; rw [h0, hj, mul_zero, zero_mul, add_zero] at hm
   exact mul_ne_zero he1 (hμ.1 _) hm.symm
  have he2 : e 2 = 0 := by
   rcases idx with ⟨_ | _ | _ | _ | _ | _, _⟩
   exacts [(hdf 0 hei).elim, (he1 hei).elim, hei, (he3 hei).elim, (he4 hei).elim, by omega]
  rw [he2, zero_add] at hmL
  rcases hcs with ⟨haI, hlab⟩ | ⟨⟨μa, βa, _, hμa, hβa, _, hal, _⟩, hbII, hlab⟩
  · rcases hd b with hbI | ⟨μb, βb, _, hμb, _, hbb, hbl, _⟩
    · rw [haI.2, hbI.2, mul_zero, mul_zero, add_zero] at hmL
      exact mul_ne_zero he1 (hμ.1 _) hmL.symm
    · rw [hμu hμb hμ] at hbb hbl; rw [haI.2, hbl, mul_zero, zero_add, ← mul_assoc] at hmL
      have hmb := hmj b; rw [hbb, ← mul_assoc, mul_right_cancel₀ (hμ.1 _) hmL] at hmb
      exact he3 ((mul_eq_zero.mp (show e 3 * lam a b.castSucc = 0 by linarith)).resolve_right
       hlab)
  · rcases hbII with ⟨μb, βb, _, hμb, _, hbb, hbl, _⟩
    rw [hμu hμa hμ] at hal; rw [hμu hμb hμ] at hbb hbl
    have hmb := hmj b; rw [hlab, hbb, mul_zero, zero_add, ← mul_assoc] at hmb
    rw [hal, hbl, ← mul_assoc, ← mul_assoc, mul_right_cancel₀ (hμ.1 _) hmb] at hmL
    exact he3 ((mul_eq_zero.mp (show e 3 * (βa * μ pL) = 0 by linarith)).resolve_right
     (mul_ne_zero hβa (hμ.1 _)))
 exact ⟨a, b, s2_ij hgp, (s2_gi (by omega) hN r).mpr hgp⟩

private lemma s2_ns {m N : ℕ} (hm : 1 < m) (hN : m + 1 ≤ N)
  (ih : ∀ f0, IsWeaklyCirclePreserving m N f0 → HasGeneralPositionRange m N f0 → s2_Gl m N f0)
  (f : Sph (m + 1) → Sph N) (hf : IsWeaklyCirclePreserving (m + 1) N f)
  (p : Fin (m + 4) → Sph N) (hp : s2_AI fun s => (p s : Euc (N + 1)))
  (y : Fin (m + 3) → Euc (m + 1)) (hy : s2_AI y)
  (hnp : f (s2_np (m + 1)) = p (Fin.last (m + 3))) (hfy : ∀ j, f (s2_sf (y j)) = p j.castSucc)
  (c : Fin (m + 3) → ℝ) (hc : ∀ j, c j ≠ 0) (hc0 : 0 < c 0) (hc1 : 0 < c 1)
  (hcs : ∑ j, c j = 0) (hcl : ∑ j, c j • y j = 0) (hc01 : c 0 • y 0 + c 1 • y 1 = 0) :
  s2_Gl (m + 1) N f := by
 obtain ⟨hfrH, hu0, hy0, hfrV, hy0V, hy1V, hu0V⟩ := s2_rd hm hy hc hc0 hc1 hcs hcl hc01
 let u : Fin (m + 1) → Euc (m + 1) := fun i => y i.succ.succ
 let H := Submodule.span ℝ (Set.range u)
 let V2 := Submodule.span ℝ ({y 0, u 0} : Set (Euc (m + 1)))
 have hsh : ∀ (W : Submodule ℝ (Euc (m + 1))) (k : ℕ), 1 ≤ k → Module.finrank ℝ W = k →
   IsRoundSphere (m + 1) (k + 1) ({northPole (m + 1)} ∪ stereoFromFun '' (W : Set _)) :=
  fun W k hk hW => stereo_hyperplane_roundSphere W.toAffineSubspace hk
   (by rwa [Submodule.toAffineSubspace_direction]) ⟨0, W.zero_mem⟩
 let bP : Fin (m + 2) → Euc (N + 1) := fun k => p k.succ.succ
 by_cases hH : ∀ z : Sph (m + 1),
   (z : Euc (m + 2)) ∈ {northPole (m + 1)} ∪ stereoFromFun '' (H : Set _) →
   ∃ w : Fin (m + 2) → ℝ, ∑ k, w k = 1 ∧ ∑ k, w k • bP k = f z ∧ ∃ k, w k = 0
 · have hci : ∀ i : Fin (m + 1), ∃ o R t, 0 < R ∧
     (∀ l, y (i.succ.succ.succAbove l) ∈ Metric.sphere o R) ∧ t • u 0 ∈ Metric.sphere o R :=
    fun i => by
     let sx : Affine.Simplex ℝ (Euc (m + 1)) (m + 1) := ⟨_, hy i.succ.succ⟩
     have hd : ∀ l, ‖y (i.succ.succ.succAbove l) - sx.circumcenter‖ = sx.circumradius :=
      fun l => by simpa only [sx, dist_eq_norm] using sx.dist_circumcenter_eq_circumradius l
     obtain ⟨hR, t, ht⟩ := s2_ry (by simpa only [s2_z0] using hd 0)
      (by simpa only [s2_z1] using hd 1) hc0 hc1 hc01 hy0 hu0
     exact ⟨_, _, t, hR, fun l => mem_sphere_iff_norm.mpr (hd l), ht⟩
   choose o R t hRp hys hts using hci
   let q : Fin (m + 1) → Sph N := fun i => f (s2_sf (t i • u 0))
   choose lam hls hle hlz using fun i => hH (s2_sf (t i • u 0))
    (Set.mem_union_right _ ⟨_, H.smul_mem (t i) (Submodule.subset_span ⟨0, rfl⟩), rfl⟩)
   by_cases hQd : ∀ i, ¬ s2_AI fun s => (s2_cp p i (q i) s : Euc (N + 1))
   · obtain ⟨a, b, hri, hrg⟩ := s2_fv (by omega) hp q lam hls hle
      fun i => s2_dh hp i (q i) (hls i) (hle i) (hlz i) (hQd i)
     refine ⟨_, hsh V2 2 (by omega) hfrV, ![p 0, p 1, p (Fin.last (m + 3)), q a, q b], hri,
      ?_, hrg⟩
     rintro ⟨_ | _ | _ | _ | _ | _, _⟩
     · exact ⟨s2_sf (y 0), Set.mem_union_right _ ⟨_, hy0V, rfl⟩, hfy 0⟩
     · exact ⟨s2_sf (y 1), Set.mem_union_right _ ⟨_, hy1V, rfl⟩, hfy 1⟩
     · exact ⟨s2_np (m + 1), Set.mem_union_left _ rfl, hnp⟩
     · exact ⟨s2_sf (t a • u 0), Set.mem_union_right _ ⟨_, V2.smul_mem _ hu0V, rfl⟩, rfl⟩
     · exact ⟨s2_sf (t b • u 0), Set.mem_union_right _ ⟨_, V2.smul_mem _ hu0V, rfl⟩, rfl⟩
     · omega
   · obtain ⟨i0, hi0⟩ : ∃ i0, s2_AI fun s => (s2_cp p i0 (q i0) s : Euc (N + 1)) := by
      by_contra h; exact hQd fun i hi => h ⟨i, hi⟩
     exact s2_dc hm hN ih hf (stereo_euclidSphere_roundSphere (by omega) (o i0) (hRp i0))
      (s2_cp p i0 (q i0)) (Fin.cases ⟨s2_sf _, ⟨_, hts i0, rfl⟩, rfl⟩
       fun s => ⟨s2_sf _, ⟨_, hys i0 s, rfl⟩, hfy _⟩) hi0
 · obtain ⟨z, hzT, hzn⟩ : ∃ z : Sph (m + 1),
     (z : Euc (m + 2)) ∈ ({northPole (m + 1)} ∪ stereoFromFun '' (H : Set (Euc (m + 1)))) ∧
     ¬ ∃ w : Fin (m + 2) → ℝ, ∑ k, w k = 1 ∧ ∑ k, w k • bP k = f z ∧ ∃ k, w k = 0 := by
    by_contra h; exact hH fun z hz => by by_contra hw; exact h ⟨z, hz, hw⟩
   let qH : Fin (m + 3) → Sph N := Fin.cases (f z) fun k => p k.succ.succ
   have hqi : s2_AI fun s => (qH s : Euc (N + 1)) := fun r => by
    rw [show (fun l => (qH (r.succAbove l) : Euc (N + 1))) = fun l =>
     (Fin.cases (f z : Euc (N + 1)) bP : Fin (m + 3) → _) (r.succAbove l) from
     funext fun l => Fin.cases rfl (fun _ => rfl) (r.succAbove l)]
    exact s2_aj ((hp 0).comp_embedding ⟨Fin.succ, Fin.succ_injective _⟩) hzn r
   refine s2_dc hm hN ih hf (hsh H m (by omega) hfrH) qH
    (Fin.cases ⟨z, hzT, rfl⟩ (Fin.lastCases ?_ ?_)) hqi
   · refine ⟨s2_np (m + 1), Set.mem_union_left _ rfl, ?_⟩
     dsimp only [qH]; rw [Fin.cases_succ, Fin.succ_last, Fin.succ_last]; exact hnp
   · intro i
     refine ⟨s2_sf (u i), Set.mem_union_right _ ⟨_, Submodule.subset_span ⟨i, rfl⟩, rfl⟩, ?_⟩
     dsimp only [qH]; rw [Fin.cases_succ, Fin.succ_castSucc, Fin.succ_castSucc]; exact hfy _

private lemma s2_st {m N : ℕ} (hm : 1 < m) (hN : m + 1 ≤ N)
  (ih : ∀ f0, IsWeaklyCirclePreserving m N f0 → HasGeneralPositionRange m N f0 → s2_Gl m N f0)
  (f : Sph (m + 1) → Sph N) (hf : IsWeaklyCirclePreserving (m + 1) N f)
  (hgp : HasGeneralPositionRange (m + 1) N f) : s2_Gl (m + 1) N f := by
 rcases hgp with ⟨p0, hp0i, hp0r, hp0g⟩
 have hp0 := (s2_gi (by omega) hN p0).mp hp0g
 choose x0 hx0 using hp0r
 obtain ⟨M0, hM0, hM0n⟩ := s2_tn (x0 (Fin.last (m + 3)))
 obtain ⟨M0v, _, _, hM0r⟩ := isMobius_inv hM0
 let f1 := f ∘ M0; have hf1 := s2_wc hf hM0; refine s2_gc hM0 ?_
 have hnp1 : f1 (s2_np (m + 1)) = p0 (Fin.last (m + 3)) := by change f (M0 _) = _; rw [hM0n, hx0]
 have hyx : ∀ j : Fin (m + 3), ∃ u, f1 (s2_sf u) = p0 j.castSucc := fun j => by
  let z := M0v (x0 j.castSucc)
  have hfz : f1 z = p0 j.castSucc := by change f (M0 (M0v _)) = _; rw [hM0r, hx0]
  have hst : stereoFrom (m + 1) (stereoEquiv (m + 1) z) = z :=
   (stereoEquiv (m + 1)).symm_apply_apply z
  cases hv : stereoEquiv (m + 1) z with
  | none =>
   rw [hv] at hst; exact False.elim (j.castSucc_ne_last (hp0i ((hst ▸ hfz).symm.trans hnp1)))
  | some u => rw [hv] at hst; exact ⟨u, by rw [← hst] at hfz; exact hfz⟩
 choose y0 hy₀ using hyx
 by_cases hya : s2_AI y0
 · obtain ⟨c0, hce, hcs0, hcl0⟩ :
     ∃ c : Fin (m + 3) → ℝ, (∃ j, c j ≠ 0) ∧ ∑ j, c j = 0 ∧ ∑ j, c j • y0 j = 0 := by
    by_contra h
    have := s2_fg ((s2_ai y0).mpr fun c hs hl j => by by_contra hn; exact h ⟨c, ⟨j, hn⟩, hs, hl⟩)
    have := (Submodule.finrank_le (vectorSpan ℝ (Set.range y0))).trans
     (by rw [finrank_euclideanSpace_fin]); omega
   have hcf := s2_fd y0 hya hcs0 hcl0 hce
   obtain ⟨σ, ε, hε, hε0, hε1⟩ := s2_sp hcf
   let c : Fin (m + 3) → ℝ := fun j => ε * c0 (σ j)
   let y1 : Fin (m + 3) → Euc (m + 1) := fun j => y0 (σ j)
   have hcs : ∑ j, c j = 0 := by
    simp only [c, ← Finset.mul_sum]; rw [Equiv.sum_comp σ c0, hcs0, mul_zero]
   have hcl1 : ∑ j, c j • y1 j = 0 := by
    simp only [c, y1, mul_smul, ← Finset.smul_sum]
    rw [Equiv.sum_comp σ fun j => c0 j • y0 j, hcl0, smul_zero]
   let v0 := (c 0 / (c 0 + c 1)) • y1 0 + (c 1 / (c 0 + c 1)) • y1 1
   have hM1 := isMobius_stereo_add v0; refine s2_gc hM1 ?_
   let f2 := f1 ∘ stereoConj (optMap fun w => w + v0)
   let y : Fin (m + 3) → Euc (m + 1) := fun j => y1 j - v0
   let p : Fin (m + 4) → Sph N := fun s => p0 (s2_lp σ s)
   have hnp2 : f2 (s2_np (m + 1)) = p (Fin.last (m + 3)) := by
    have hsf : stereoTo (m + 1) (stereoFrom (m + 1) none) = none :=
     (stereoEquiv (m + 1)).apply_symm_apply none
    change f1 (stereoFrom (m + 1) (optMap _ (stereoTo (m + 1) (stereoFrom (m + 1) none)))) = _
    rw [hsf]; dsimp only [optMap, stereoFrom, p, s2_lp]; rw [Fin.lastCases_last]; exact hnp1
   have hy2 : ∀ j, f2 (s2_sf (y j)) = p j.castSucc := fun j => by
    have hsf : stereoTo (m + 1) (stereoFrom (m + 1) (some (y j))) = some (y j) :=
     (stereoEquiv (m + 1)).apply_symm_apply _
    change f1 (stereoFrom (m + 1) (optMap _ (stereoTo (m + 1) (stereoFrom (m + 1) (some _))))) = _
    rw [hsf]; dsimp only [optMap, stereoFrom, y, p, s2_lp]
    rw [sub_add_cancel, Fin.lastCases_castSucc]; exact hy₀ (σ j)
   have hy_ai : s2_AI y := fun i => (s2_ai _).mpr fun a has hal => by
    simp only [y, y1, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, has, zero_smul,
     sub_zero] at hal
    exact (s2_ai _).mp (s2_pr y0 hya σ.injective i) a has hal
   have hc01 : c 0 • y 0 + c 1 • y 1 = 0 := by
    have hsn := ne_of_gt (add_pos hε0 hε1)
    have hv : (c 0 + c 1) • v0 = c 0 • y1 0 + c 1 • y1 1 := by
     dsimp only [v0]; rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hsn,
      mul_div_cancel₀ _ hsn]
    dsimp only [y]; rw [smul_sub, smul_sub, show c 0 • y1 0 - c 0 • v0 + (c 1 • y1 1 - c 1 • v0) =
     c 0 • y1 0 + c 1 • y1 1 - (c 0 + c 1) • v0 by rw [add_smul]; abel, hv, sub_self]
   have hli : Function.Injective (s2_lp σ) := Function.LeftInverse.injective
    (g := s2_lp σ.symm) <| Fin.lastCases (by simp only [s2_lp, Fin.lastCases_last])
     fun j => by simp only [s2_lp, Fin.lastCases_castSucc, Equiv.symm_apply_apply]
   exact s2_ns hm hN ih f2 (s2_wc hf1 hM1) p
    (s2_pr (fun s => (p0 s : Euc (N + 1))) hp0 hli) y hy_ai hnp2 hy2 c
    (fun j => mul_ne_zero hε (hcf (σ j))) hε0 hε1 hcs
    (by simp only [y, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hcl1, hcs, zero_smul,
     sub_zero]) hc01
 · obtain ⟨i0, hi0⟩ : ∃ i0 : Fin (m + 3), ¬ AffineIndependent ℝ fun k => y0 (i0.succAbove k) := by
    by_contra h; exact hya fun i => by by_contra hi; exact h ⟨i, hi⟩
   let g := fun k => y0 (i0.succAbove k)
   obtain ⟨Q, hPQ, hfQ⟩ := exists_affineSubspace_of_le (d := m) (affineSpan ℝ (Set.range g))
    ⟨g 0, subset_affineSpan ℝ _ ⟨0, rfl⟩⟩ (by rw [direction_affineSpan]; exact s2_fl hi0)
    (by omega)
   refine s2_dc hm hN ih hf1 (stereo_hyperplane_roundSphere Q (by omega) hfQ
    ⟨g 0, hPQ (subset_affineSpan ℝ _ ⟨0, rfl⟩)⟩) (fun k => p0 (i0.castSucc.succAbove k))
    (Fin.lastCases ?_ ?_)
    fun r => (hp0 i0.castSucc).comp_embedding ⟨r.succAbove, Fin.succAbove_right_injective⟩
   · exact ⟨s2_np (m + 1), Set.mem_union_left _ rfl,
      by rw [Fin.succAbove_of_lt_succ _ _ (by rw [Fin.succ_last]; exact i0.castSucc_lt_last),
       Fin.succ_last]; exact hnp1⟩
   · exact fun k => ⟨s2_sf (g k), Set.mem_union_right _ ⟨_, hPQ (subset_affineSpan ℝ _ ⟨k, rfl⟩),
      rfl⟩, by rw [Fin.castSucc_succAbove_castSucc]; exact hy₀ _⟩

/-- Inductive round `2`-sphere selection: for `1 < n <= N`, every weakly circle-preserving map
`f : S^n -> S^N` with general-position range admits a round `2`-sphere `S` in `S^n` whose image
contains five distinct points with no four contained in a single round circle of `S^N`. -/
theorem exists_twoSphere_circularGP (n N : ℕ) (hn : 1 < n) (hN : n ≤ N)
    (f : Sph n → Sph N) (hf : IsWeaklyCirclePreserving n N f)
    (hgp : HasGeneralPositionRange n N f) :
    ∃ S : Set (EuclideanSpace ℝ (Fin (n + 1))), IsRoundSphere n 3 S ∧
      ∃ q : Fin 5 → Sph N, Function.Injective q ∧
        (∀ i : Fin 5, ∃ x : Sph n, (x : EuclideanSpace ℝ (Fin (n + 1))) ∈ S ∧ f x = q i) ∧
        ∀ i : Fin 5, ¬ ∃ C' : Set (EuclideanSpace ℝ (Fin (N + 1))), IsRoundSphere N 2 C' ∧
          ∀ j : Fin 5, j ≠ i → ((q j : Sph N) : EuclideanSpace ℝ (Fin (N + 1))) ∈ C' := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 2 := ⟨n - 2, by omega⟩; clear hn
  induction d generalizing N with
  | zero =>
    rcases hgp with ⟨p, hpi, hpr, hpg⟩; have hnp := northPole_mem_sph 2
    exact ⟨Sph 2, ⟨⊤, by rw [AffineSubspace.direction_top, finrank_top, finrank_euclideanSpace_fin],
      (Set.univ_inter _).symm, ⟨_, hnp, _, by rw [mem_sph_iff, norm_neg, mem_sph_iff.mp hnp],
        (sph_neg_ne hnp).symm⟩⟩, p, hpi,
      fun i => by rcases hpr i with ⟨x, hx⟩; exact ⟨x, x.2, hx⟩, hpg⟩
  | succ d ih => exact s2_st (m := d + 2) (by omega) hN (ih N (by omega)) f hf hgp

private noncomputable def s2_ge (n : ℕ) : Fin (n + 2) → Euc n :=
 Fin.lastCases (WithLp.toLp 2 fun _ => (2 : ℝ))
  (Fin.cases 0 fun j => EuclideanSpace.single j (1 : ℝ))

private noncomputable def s2_gs (n : ℕ) : Fin (n + 3) → Sph n :=
 Fin.lastCases (s2_np n) fun i => s2_sf (s2_ge n i)

private lemma s2_ei {n : ℕ} (hn : 1 < n) : s2_AI (s2_ge n) := fun i =>
 (s2_ai _).mpr fun c hcs hcl => by
  let d := s2_in i c; have hdi : d i = 0 := s2_ie i c
  have hds : ∑ l, d l = 0 := (s2_si i c).trans hcs
  have hdl : ∑ l, d l • s2_ge n l = 0 := (s2_sv i c _).trans hcl
  let a := d (Fin.last (n + 1))
  have hdj : ∀ j : Fin n, d j.succ.castSucc = -2 * a := fun j => by
   have hev : ∑ l, d l * s2_ge n l j = 0 :=
    (map_sum (EuclideanSpace.proj j) (fun l => d l • s2_ge n l) Finset.univ).symm.trans
     (by rw [hdl, map_zero])
   rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ] at hev
   simp only [s2_ge, Fin.lastCases_last, Fin.lastCases_castSucc, Fin.cases_zero, Fin.cases_succ,
    PiLp.zero_apply, PiLp.single_apply, mul_zero, zero_add, mul_ite, mul_one,
    Finset.sum_ite_eq, Finset.mem_univ, if_true] at hev
   change d j.succ.castSucc + a * 2 = 0 at hev; linarith
  have hd0 : d 0 = (2 * (n : ℝ) - 1) * a := by
   rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ, Fin.castSucc_zero] at hds
   simp only [hdj, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hds
   change d 0 + (n : ℝ) * (-2 * a) + a = 0 at hds; linarith
  have ha0 : a = 0 := Fin.lastCases id (Fin.cases (fun h0 => by
   have : (2 : ℝ) ≤ n := by exact_mod_cast hn
   exact (mul_eq_zero.mp (hd0.symm.trans h0)).resolve_left (by linarith))
   fun j hj => by linarith [(hdj j).symm.trans hj]) i hdi
  have hall : ∀ l, d l = 0 := Fin.lastCases ha0 (Fin.cases
   (by rw [Fin.castSucc_zero, hd0, ha0, mul_zero]) fun j => by rw [hdj j, ha0, mul_zero])
  exact fun k => (s2_ia i c k).symm.trans (hall _)

private lemma s2_gg {n : ℕ} (hn : 1 < n) : Function.Injective (s2_gs n) ∧
  ∀ i, ¬ ∃ T, IsRoundSphere n n T ∧ ∀ j, j ≠ i → (s2_gs n j : Euc (n + 1)) ∈ T := by
 have hinj : Function.Injective (@stereoFromFun n) :=
  fun _ _ h => Option.some_injective _ ((stereoEquiv n).symm.injective (Subtype.ext h))
 have hgc : ∀ l, (s2_gs n l.castSucc : Euc (n + 1)) = stereoFromFun (s2_ge n l) :=
  fun l => by simp only [s2_gs, Fin.lastCases_castSucc]; rfl
 have hgL : (s2_gs n (Fin.last (n + 2)) : Euc (n + 1)) = northPole n := by
  simp only [s2_gs, Fin.lastCases_last]; rfl
 have hgp : ∀ i, ¬ ∃ T, IsRoundSphere n n T ∧ ∀ j, j ≠ i → (s2_gs n j : Euc (n + 1)) ∈ T := by
  intro i ⟨T, hT, hm⟩
  rcases stereo_roundHypersphere_cases hT with ⟨Q, hfQ, _, rfl⟩ | ⟨o, r, _, rfl⟩
  · obtain ⟨i0, hi0⟩ : ∃ i0 : Fin (n + 2), ∀ k, (i0.succAbove k).castSucc ≠ i :=
     Fin.lastCases ⟨0, fun _ => Fin.castSucc_ne_last _⟩
      (fun i0 => ⟨i0, fun k h => i0.succAbove_ne k (Fin.castSucc_injective _ h)⟩) i
    let g := fun k => s2_ge n (i0.succAbove k)
    have hle : affineSpan ℝ (Set.range g) ≤ Q := affineSpan_le.mpr (by
     rintro _ ⟨k, rfl⟩; rcases hm _ (hi0 k) with hnp | ⟨w, hwQ, hw⟩
     · exact False.elim (stereoFromFun_ne_northPole _ ((hgc _).symm.trans hnp))
     · rw [hgc] at hw; change s2_ge n (i0.succAbove k) ∈ Q; rwa [← hinj hw])
    have h1 : n ≤ Module.finrank ℝ (vectorSpan ℝ (Set.range g)) := s2_fg (s2_ei hn i0)
    have h2 := Submodule.finrank_mono (AffineSubspace.direction_le hle)
    rw [direction_affineSpan, hfQ] at h2; omega
  · by_cases hi : i = Fin.last (n + 2)
    · subst hi
      have hs : ∀ l, ‖s2_ge n l - o‖ ^ 2 = r ^ 2 := fun l => by
       rcases hm l.castSucc l.castSucc_ne_last with ⟨w, hw, he⟩
       rw [hgc] at he; rw [← hinj he, mem_sphere_iff_norm.mp hw]
      have h0 : ‖o‖ ^ 2 = r ^ 2 := by
       have := hs 0; change ‖s2_ge n (0 : Fin (n + 1)).castSucc - o‖ ^ 2 = r ^ 2 at this
       simpa only [s2_ge, Fin.lastCases_castSucc, Fin.cases_zero, zero_sub, norm_neg] using this
      have hoj : ∀ j, o j = 1 / 2 := fun j => by
       have h := hs j.succ.castSucc
       simp only [s2_ge, Fin.lastCases_castSucc, Fin.cases_succ] at h
       rw [norm_sub_sq_real, PiLp.norm_single, norm_one, one_pow, h0, PiLp.inner_apply] at h
       simp only [PiLp.single_apply, RCLike.inner_apply, conj_trivial, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h; linarith
      have hcs : ∀ (x : Euc n) (v : ℝ), (∀ j, x j = v) → ‖x‖ ^ 2 = n * v ^ 2 := fun x v hx => by
       rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
       simp only [RCLike.inner_apply, conj_trivial, hx, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]; ring
      have ho2 := hcs o (1 / 2) hoj
      have hL2 := (hs (Fin.last (n + 1))).symm.trans (hcs _ (3 / 2) fun j => by
       rw [PiLp.sub_apply, hoj j]; simp only [s2_ge, Fin.lastCases_last]
       change (2 : ℝ) - 1 / 2 = 3 / 2; norm_num)
      have : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      linarith
    · rcases hm (Fin.last (n + 2)) (Ne.symm hi) with ⟨w, _, he⟩
      exact stereoFromFun_ne_northPole w (he.trans hgL)
 exact ⟨s2_ij ((s2_gi (by omega) le_rfl _).mp hgp), hgp⟩

private lemma s2_c3 {n : ℕ} (hn : 1 < n) {c : Sph n → Fin (n + 3)} (hc : Function.Surjective c)
  (hno : ¬ ∃ T, IsRoundSphere n n T ∧ ∃ s : Finset (Fin (n + 3)), n + 2 ≤ s.card ∧
   ∀ a ∈ s, ∃ x : Sph n, (x : Euc (n + 1)) ∈ T ∧ c x = a)
  {C : Set (Euc (n + 1))} (hC : IsRoundSphere n 2 C) :
  ¬ ∃ z : Fin 4 → Sph n, Function.Injective (c ∘ z) ∧ ∀ t, (z t : Euc (n + 1)) ∈ C := by
 rintro ⟨z, hzi, hzC⟩; rcases hC with ⟨P, hdP, rfl, _⟩
 let s0 := Finset.univ.image (c ∘ z)
 have hs0 : s0.card = 4 := by
  rw [Finset.card_image_of_injective _ hzi, Finset.card_univ, Fintype.card_fin]
 obtain ⟨s1, hs1s, hs1⟩ := Finset.exists_subset_card_eq (s := s0ᶜ) (n := n - 2)
  (by rw [Finset.card_compl, Fintype.card_fin, hs0]; omega)
 choose w hw using hc; classical
 let G : Finset (Euc (n + 1)) := s1.image fun a => (w a : Euc (n + 1)) - z 0
 let SG := Submodule.span ℝ (G : Set (Euc (n + 1)))
 let P1 := AffineSubspace.mk' (z 0 : Euc (n + 1)) (P.direction ⊔ SG)
 have hPle : P ≤ P1 := fun _ hx => AffineSubspace.mem_mk'.mpr
  (Submodule.mem_sup_left (AffineSubspace.vsub_mem_direction hx (hzC 0).1))
 have hfr : Module.finrank ℝ P1.direction ≤ n := by
  rw [AffineSubspace.direction_mk']
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq P.direction SG
  have hcG : G.card ≤ n - 2 := Finset.card_image_le.trans hs1.le
  have hG : Module.finrank ℝ SG ≤ n - 2 := (finrank_span_le_card (G : Set (Euc (n + 1)))).trans
   (by simpa only [Finset.coe_sort_coe, Set.toFinset_card, Fintype.card_coe] using hcG)
  exact ((Nat.le_add_right _ _).trans (le_of_eq (by rw [hsup, hdP]))).trans
   ((Nat.add_le_add_left hG 2).trans (by omega))
 obtain ⟨Q, hQ, hfQ⟩ := exists_affineSubspace_of_le P1 ⟨z 0, hPle (hzC 0).1⟩ hfr (by omega)
 refine hno ⟨_, isRoundSphere_of_mem_pair Q hfQ (hQ (hPle (hzC 0).1)) (hQ (hPle (hzC 1).1))
  (z 0).2 (z 1).2 (fun h => s2_01 (hzi (congr_arg c (Subtype.ext h)))), s0 ∪ s1, by
   rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h0 h1 =>
    (Finset.mem_compl.mp (hs1s h1)) h0), hs0, hs1]; omega, fun a ha => ?_⟩
 rcases Finset.mem_union.mp ha with h0 | h1
 · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp h0; exact ⟨z t, ⟨hQ (hPle (hzC t).1), (z t).2⟩, rfl⟩
 · exact ⟨w a, ⟨hQ (AffineSubspace.mem_mk'.mpr (Submodule.mem_sup_right
    (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ h1))))), (w a).2⟩, hw a⟩

/-- Higher-dimensional sphere-coloring theorem: for every `n > 1`, every `k >= n + 3`, and every
surjective coloring `c : S^n -> Fin k`, there exists a round `(n - 1)`-sphere of `S^n` on which
`c` attains at least `n + 2` distinct colors. -/
theorem no_sphere_coloring_without_rich_hypersphere (n k : ℕ) (hn : 1 < n) (hk : n + 3 ≤ k)
    (c : Sph n → Fin k) (hc : Function.Surjective c) :
    ∃ T : Set (EuclideanSpace ℝ (Fin (n + 1))), IsRoundSphere n n T ∧
      ∃ s : Finset (Fin k), n + 2 ≤ s.card ∧
        ∀ i ∈ s, ∃ x : Sph n, (x : EuclideanSpace ℝ (Fin (n + 1))) ∈ T ∧ c x = i := by
  let mg : Fin k → Fin (n + 3) := fun a => ⟨min a.1 (n + 2), by omega⟩
  let c' : Sph n → Fin (n + 3) := mg ∘ c
  have hc' : Function.Surjective c' := fun b => by
    obtain ⟨x, hx⟩ := hc ⟨b.1, by omega⟩
    exact ⟨x, by simp only [c', mg, Function.comp_apply, hx, Fin.ext_iff]; omega⟩
  suffices h : ∃ T, IsRoundSphere n n T ∧ ∃ s' : Finset (Fin (n + 3)), n + 2 ≤ s'.card ∧
      ∀ b ∈ s', ∃ x : Sph n, (x : Euc (n + 1)) ∈ T ∧ c' x = b by
    rcases h with ⟨T, hT, s', hsc, hsm⟩; choose xw hxT hxc using fun b : s' => hsm b.1 b.2
    have hi : Function.Injective fun b : s' => c (xw b) := fun a b e =>
      Subtype.ext ((hxc a).symm.trans ((congr_arg mg e).trans (hxc b)))
    exact ⟨T, hT, Finset.univ.image fun b : s' => c (xw b),
      by rwa [Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_coe],
      fun _ ha => by obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ha; exact ⟨xw b, hxT b, rfl⟩⟩
  by_contra hno; obtain ⟨hpi, hpg⟩ := s2_gg hn; let f := s2_gs n ∘ c'
  have hfw : IsWeaklyCirclePreserving n n f := fun C hC => by
    classical
    let sc : Finset (Fin (n + 3)) :=
      Finset.univ.filter fun t => ∃ x : Sph n, (x : Euc (n + 1)) ∈ C ∧ c' x = t
    have hle : sc.card ≤ 3 := by
      by_contra h
      obtain ⟨s₄, hs₄, hc₄⟩ := Finset.exists_subset_card_eq (s := sc) (n := 4) (by omega)
      let e : Fin 4 ≃ s₄ := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hc₄])).symm
      choose z hzC hzc using fun t => (Finset.mem_filter.mp (hs₄ (e t).2)).2
      exact s2_c3 hn hc' hno hC ⟨z, fun a b eq => e.injective
        (Subtype.ext ((hzc a).symm.trans (eq.trans (hzc b)))), hzC⟩
    let es : sc ≃ Fin sc.card := Fintype.equivFinOfCardEq (Fintype.card_coe sc)
    let sp : Fin 3 → Euc (n + 1) := fun j =>
      s2_gs n (if h : j.1 < sc.card then (es.symm ⟨j.1, h⟩).1 else 0)
    obtain ⟨C', hC', hCs⟩ := exists_roundCircle_superset (n := n) (by omega) (S := sphImage f C)
      (by rintro _ ⟨x, _, rfl⟩; exact (f x).2) ⟨sp 0, sp 1, sp 2, by
        rintro _ ⟨x, hxC, rfl⟩
        let idx := es ⟨c' x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hxC, rfl⟩⟩
        have hsp : ∀ j : Fin 3, j.1 = idx.1 → f x = sp j := fun j hj => by
          dsimp only [sp, f, Function.comp_apply]; have hlt : j.1 < sc.card := hj ▸ idx.2
          rw [dif_pos hlt, show (⟨j.1, hlt⟩ : Fin sc.card) = idx from Fin.ext hj,
            es.symm_apply_apply]
        rcases h : idx.1 with _ | _ | _ | _
        · left; exact hsp 0 h.symm
        · right; left; exact hsp 1 h.symm
        · right; right; exact hsp 2 h.symm
        · omega⟩
    exact ⟨C', hC', fun x hxC => hCs ⟨x, hxC, rfl⟩⟩
  obtain ⟨S, hS, q, hqi, hqm, _⟩ := exists_twoSphere_circularGP n n hn le_rfl f hfw
    ⟨s2_gs n, hpi, fun b => by obtain ⟨x, hx⟩ := hc' b; exact ⟨x, congr_arg (s2_gs n) hx⟩, hpg⟩
  obtain ⟨g, hgs, hgr⟩ := s2_pm (k := 2) hS
  have hz5 : ∀ t, ∃ z, f (g z) = q t := fun t => by
    obtain ⟨x, hxS, hfx⟩ := hqm t; obtain ⟨z, rfl⟩ := hgs x hxS; exact ⟨z, hfx⟩
  choose z₅ hz₅ using hz5
  let col : Fin 5 → Fin (n + 3) := fun t => c' (g (z₅ t))
  have hci : Function.Injective col := fun a b e =>
    hqi ((hz₅ a).symm.trans ((congr_arg (s2_gs n) e).trans (hz₅ b)))
  let cl := Function.invFun col
  obtain ⟨C0, hC0, s2, hs2c, hs2m⟩ := no_five_coloring_twoSphere 5 le_rfl (cl ∘ c' ∘ g)
    fun t => ⟨z₅ t, Function.leftInverse_invFun hci t⟩
  obtain ⟨s₄, hs₄s, hs₄c⟩ := Finset.exists_subset_card_eq hs2c
  let e₄ : Fin 4 ≃ s₄ := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hs₄c])).symm
  choose w2 hwC hwc using fun t => hs2m (e₄ t).1 (hs₄s (e₄ t).2)
  exact s2_c3 hn hc' hno (hgr 2 C0 hC0) ⟨g ∘ w2, fun a b e => e₄.injective
    (Subtype.ext ((hwc a).symm.trans ((congr_arg cl e).trans (hwc b)))),
    fun t => ⟨w2 t, hwC t, rfl⟩⟩

private def s3cIsCline (K : Set (Option ℂ)) : Prop :=
  (∃ a c : ℂ, a ≠ 0 ∧ K = {none} ∪ Option.some '' {z : ℂ | (a * (z - c)).im = 0}) ∨
  (∃ c : ℂ, ∃ r : ℝ, 0 < r ∧ K = Option.some '' Metric.sphere c r)

private def s3cIsSixPtMap (g : Option ℂ → Option ℂ) : Prop :=
  (∀ K : Set (Option ℂ), s3cIsCline K → ∃ K' : Set (Option ℂ), s3cIsCline K' ∧
    ∀ p ∈ K, g p ∈ K') ∧
  (∃ s : Finset (Option ℂ), 6 ≤ s.card ∧ (s : Set (Option ℂ)) ⊆ Set.range g) ∧
  (∀ K' : Set (Option ℂ), s3cIsCline K' →
    ∃ u v : Option ℂ, u ∈ Set.range g ∧ v ∈ Set.range g ∧ u ≠ v ∧ u ∉ K' ∧ v ∉ K')

private def s3c1_i (a b : ℂ) : ℝ := a.re * b.re + a.im * b.im
open Complex in
private lemma s3c1_a (a b : ℂ) : normSq (a + b) = normSq a + 2 * s3c1_i a b + normSq b := by
 simp only [normSq_apply, s3c1_i, add_re, add_im]; ring
open Complex in
private lemma s3c1_m (w z : ℂ) : star w * (w * z) = normSq w * z := by
 rw [← mul_assoc, mul_comm (star w), star_def, mul_conj]
private lemma s3c1_n {a b : ℂ} (h : a ≠ b) : some a ≠ some b := mt Option.some.inj h
private lemma s3c1_j' {g : _ -> _} {x y a b : ℂ} (u : g (some x) = some a)
 (v : g (some y) = some b) (h : a ≠ b) : x ≠ y := fun e =>
 h (Option.some.inj (u.symm.trans (e ▸ v)))
private def s3c1_L (p q : ℂ) : Set ℂ := {z | (star (q - p) * (z - p)).im = 0}
private def s3c1_K (p q : ℂ) : Set (Option ℂ) := {none} ∪ some '' s3c1_L p q
private def s3c1_R : Set (Option ℂ) := {none} ∪ some '' {z | z.im = 0}
private lemma s3c1_R' {z} (h : z.im = 0) : some z ∈ s3c1_R := Or.inr ⟨z, h, rfl⟩
private lemma s3c1_r' {z} (h : some z ∈ s3c1_R) : z.im = 0 := by simpa [s3c1_R] using h
private lemma s3c1_l (p q : ℂ) : p ∈ s3c1_L p q := by simp [s3c1_L]
private lemma s3c1_d (p q : ℂ) : q ∈ s3c1_L p q := by simp [s3c1_L, Complex.mul_im]; ring
private lemma s3c1_g {p q} : some p ∈ s3c1_K p q := Or.inr ⟨p, s3c1_l p q, rfl⟩
private lemma s3c1_h {p q} : some q ∈ s3c1_K p q := Or.inr ⟨q, s3c1_d p q, rfl⟩
open Complex in
private lemma s3c1_c (p q : ℂ) : s3c1_L p q = s3c1_L q p := by
 ext; simp only [s3c1_L, Set.mem_ofPred, mul_im, star_def, conj_re, conj_im, sub_re, sub_im]
 constructor <;> intro <;> linarith
open Complex in
private lemma s3c1_I {p q z} (h : p ≠ q) : z ∈ s3c1_L p q ↔ ∃ t : ℝ, z = p + t * (q - p) := by
 have u := sub_ne_zero.mpr h.symm; refine ⟨fun m => ⟨s3c1_i (q - p) (z - p) / normSq (q - p),
  eq_add_of_sub_eq' (mul_left_cancel₀ (star_ne_zero.mpr u) ?_)⟩, ?_⟩
 · rw [mul_comm _ (q - p), s3c1_m, ofReal_div,
    mul_div_cancel₀ _ (ofReal_ne_zero.mpr (normSq_pos.mpr u).ne')]
   exact Complex.ext (by simp [s3c1_i, mul_re]; ring) m
 · rintro ⟨t, rfl⟩; simp [s3c1_L, mul_im]; ring
private lemma s3c1_e {p q a b} (g : p ≠ q) (h : a ≠ b) (c : a ∈ s3c1_L p q)
 (d : b ∈ s3c1_L p q) : s3c1_L p q = s3c1_L a b := by
 obtain ⟨u, rfl⟩ := (s3c1_I g).mp c; obtain ⟨v, rfl⟩ := (s3c1_I g).mp d
 have : (v : ℂ) - u ≠ 0 := sub_ne_zero.mpr fun e => h (by rw [e])
 ext; rw [s3c1_I g, s3c1_I h]; exact ⟨fun ⟨t, e⟩ => ⟨(t - u) / (v - u),
  by rw [e, Complex.ofReal_div]; push_cast; field_simp; ring⟩,
  fun ⟨s, e⟩ => ⟨u + s * (v - u), by rw [e]; push_cast; ring⟩⟩
private lemma s3c1_v {p q a b z} (h : p ≠ q) (c : a ∈ s3c1_L p q) (d : b ∈ s3c1_L p q)
 (m : z ∈ s3c1_L p q) : z ∈ s3c1_L a b :=
 if e : a = b then by simp [s3c1_L, e] else s3c1_e h e c d ▸ m
private lemma s3c1_2 {p q a b x y z} (g : p ≠ q) (h : a ≠ b) (k : x ≠ y) (c : x ∈ s3c1_L p q)
 (d : y ∈ s3c1_L p q) (m : x ∈ s3c1_L a b) (n : y ∈ s3c1_L a b) (o : z ∈ s3c1_L a b) :
 z ∈ s3c1_L p q := (s3c1_e g k c d).symm ▸ s3c1_v h m n o
private lemma s3c1_w {a b c} (h : c ∉ s3c1_L a b) : b ∉ s3c1_L a c := fun g =>
 h (s3c1_v (fun e : a = c => h (e ▸ s3c1_l a b)) (s3c1_l a c) g (s3c1_d a c))
private lemma s3c1_k {p q} (h : p ≠ q) : s3cIsCline (s3c1_K p q) :=
 Or.inl ⟨star (q - p), p, star_ne_zero.mpr (sub_ne_zero.mpr h.symm), rfl⟩
private lemma s3c1_1 {z : ℂ} : z ∈ s3c1_L 0 1 ↔ z.im = 0 := by simp [s3c1_L]
private lemma s3c1_r {a b c} (h : a ≠ b) (u : a.im = 0) (v : b.im = 0) (m : c ∈ s3c1_L a b) :
 c.im = 0 := s3c1_1.mp (s3c1_2 zero_ne_one h h (s3c1_1.mpr u) (s3c1_1.mpr v)
  (s3c1_l a b) (s3c1_d a b) m)
private lemma s3c1_0 : s3cIsCline s3c1_R := Or.inl ⟨1, 0, one_ne_zero, by simp [s3c1_R]⟩
private lemma s3c1_y {p q z} : some z ∈ s3c1_K p q ↔ z ∈ s3c1_L p q := by simp [s3c1_K]
open Complex Metric in
private lemma s3c1_S {c z} {r : ℝ} (h : 0 ≤ r) : z ∈ sphere c r ↔ normSq (z - c) = r ^ 2 := by
 rw [mem_sphere, dist_eq_norm, normSq_eq_norm_sq]
 exact ⟨(· ▸ rfl), fun _ => by nlinarith [norm_nonneg (z - c)]⟩
private def s3c1_M (f : Option ℂ -> Option ℂ) : Prop := ∀ K, s3cIsCline K -> s3cIsCline (f '' K)
open Function in
private def s3c1_E (f : Option ℂ -> Option ℂ) : Prop :=
 s3c1_M f ∧ ∃ g, s3c1_M g ∧ LeftInverse g f ∧ RightInverse g f
open Function in
private lemma s3c1_b {f} (h : s3c1_E f) : Bijective f :=
 let ⟨_, g, _, l, r⟩ := h; bijective_iff_has_inverse.mpr ⟨g, l, r⟩
open Set in
private lemma s3c1_z {f g} (u : s3c1_E f) (v : s3c1_E g) : s3c1_E (f ∘ g) :=
 let ⟨a, i, b, c, d⟩ := u; let ⟨p, j, q, r, s⟩ := v
 ⟨fun K h => image_comp f g K ▸ a _ (p K h), j ∘ i,
  fun K h => image_comp j i K ▸ q _ (b K h), c.comp r, d.comp s⟩
private lemma s3c1_6 {g f} (u : s3cIsSixPtMap g) (v : s3c1_E f) :
 s3cIsSixPtMap (g ∘ f) := let e := (s3c1_b v).2.range_comp g
 ⟨fun K h => let ⟨L, l, m⟩ := u.1 _ (v.1 K h); ⟨L, l, fun p k => m _ ⟨p, k, rfl⟩⟩,
  e.symm ▸ u.2.1, e.symm ▸ u.2.2⟩
open Set in
private lemma s3c1_7 {g f} (G : s3cIsSixPtMap g) (F : s3c1_E f) : s3cIsSixPtMap (f ∘ g) := by
 classical
 have b := s3c1_b F; let ⟨m, i, q, l, _⟩ := F; let ⟨c, ⟨s, d, e⟩, o⟩ := G
 refine ⟨fun K h => let ⟨L, k, n⟩ := c K h; ⟨_, m L k, fun p w => ⟨_, n p w, rfl⟩⟩,
  ⟨s.image f, by rwa [Finset.card_image_of_injective s b.1],
   by simpa [range_comp] using image_mono (f := f) e⟩, fun K h => ?_⟩
 let ⟨u, v, x, y, n, j, k⟩ := o _ (q K h); rw [range_comp]
 exact ⟨_, _, ⟨u, x, rfl⟩, ⟨v, y, rfl⟩, b.1.ne n, fun w => j ⟨_, w, l u⟩, fun w => k ⟨_, w, l v⟩⟩
open Function in
private lemma s3c1_q' {α : Type*} {f g : α -> α} (l : LeftInverse g f) (r : RightInverse g f)
 (K : Set α) : f '' K = {x | g x ∈ K} :=
 Set.ext fun x => ⟨by rintro ⟨y, h, rfl⟩; simpa [l y], fun h => ⟨g x, h, r x⟩⟩
open Function Option Or Set in
private lemma s3c1_A {u} (U : u ≠ 0) (d : ℂ) : s3c1_E (Option.map (u * · + d)) := by
 have l : ∀ {v : ℂ} (h : v ≠ 0) (b), LeftInverse (Option.map (v⁻¹ * · + -(v⁻¹ * b)))
  (Option.map (v * · + b)) ∧ RightInverse (Option.map (v⁻¹ * · + -(v⁻¹ * b)))
  (Option.map (v * · + b)) := fun h _ =>
  ⟨fun o => by cases o <;> simp [mul_add, inv_mul_cancel_left₀ h],
   fun o => by cases o <;> simp [mul_add, mul_inv_cancel_left₀ h]⟩
 have m : ∀ {v : ℂ}, v ≠ 0 -> ∀ b, s3c1_M (Option.map (v * · + b)) := fun {v} h b _ K => by
  have e : ∀ c z, v⁻¹ * z + -(v⁻¹ * b) - c = v⁻¹ * (z - (v * c + b)) := fun _ _ => by
   field_simp; ring
  have p := norm_pos_iff.mpr h; rw [s3c1_q' (l h b).1 (l h b).2]
  rcases K with ⟨a, c, q, rfl⟩ | ⟨c, s, q, rfl⟩
  · refine inl ⟨a * v⁻¹, v * c + b, mul_ne_zero q (inv_ne_zero h), ?_⟩; ext (_ | z); · simp
    simp only [mem_ofPred, map_some, mem_union, mem_singleton_iff, reduceCtorEq, false_or,
     mem_image, some.injEq, exists_eq_right, e, mul_assoc]
  · exact inr ⟨v * c + b, ‖v‖ * s, mul_pos p q,
     by ext (_ | _) <;> simp [e, inv_mul_eq_iff_eq_mul₀ p.ne']⟩
 exact ⟨m U d, _, m (inv_ne_zero U) _, (l U d).1, (l U d).2⟩
private lemma s3c1_T (d : ℂ) : s3c1_E (Option.map (· + d)) := by simpa using s3c1_A one_ne_zero d
private noncomputable def s3c1_f (z : ℂ) : ℂ := (star z)⁻¹
private lemma s3c1_F (z : ℂ) : s3c1_f (s3c1_f z) = z := by simp [s3c1_f]
private lemma s3c1_J : Function.Injective s3c1_f := Function.LeftInverse.injective s3c1_F
private lemma s3c1_N {z} (h : z ≠ 0) : s3c1_f z ≠ 0 := inv_ne_zero (star_ne_zero.mpr h)
private lemma s3c1_G {f : ℂ -> ℂ} {z} (c : ContinuousAt f z) (h : f z ≠ 0) :
 ContinuousAt (fun w => s3c1_f (f w)) z := c.star.inv₀ (star_ne_zero.mpr h)
open Complex in
private lemma s3c1_i' (b z : ℂ) : s3c1_i b (s3c1_f z) = s3c1_i b z / normSq z := by
 have : s3c1_f z = z / normSq z := by
  by_cases h : z = 0; · simp [h, s3c1_f]
  rw [s3c1_f, eq_div_iff (ofReal_ne_zero.mpr (normSq_pos.mpr h).ne'),
   inv_mul_eq_iff_eq_mul₀ (star_ne_zero.mpr h), mul_comm, star_def, mul_conj]
 simp only [s3c1_i, this, div_ofReal_re, div_ofReal_im]; ring
private noncomputable def s3c1_j : Option ℂ -> Option ℂ
 | none => some 0
 | some z => @ite _ (z = 0) (Classical.propDecidable _) none (some (s3c1_f z))
private lemma s3c1_s {z} (h : z ≠ 0) : s3c1_j (some z) = some (s3c1_f z) := if_neg h
open Complex Option Or Set in
private lemma s3c1_H : s3c1_E s3c1_j := by
 have i : ∀ o, s3c1_j (s3c1_j o) = o := fun
  | none => by simp [s3c1_j]
  | some z => if h : z = 0 then by simp [h, s3c1_j] else by rw [s3c1_s h, s3c1_s (s3c1_N h), s3c1_F]
 have q : ∀ (a c r : ℝ) (b : ℂ), 0 < r -> normSq b - a * c = r ^ 2 ->
  s3cIsCline {o | o.casesOn (a = 0) fun z => a * normSq z + 2 * s3c1_i b z + c = 0} :=
  fun a c r b p d => by
   by_cases h : a = 0
   · rw [h, zero_mul, sub_zero] at d; refine inl ⟨2 * I * star b, -(c / (2 * normSq b) : ℝ) * b,
      by simp [normSq_pos.mp (d ▸ sq_pos_of_pos p)], ?_⟩; ext (_ | z); · simp [h]
     have : b.re ^ 2 + b.im ^ 2 ≠ 0 := by rw [normSq_apply, ← sq, ← sq] at d; nlinarith
     have e : (2 * I * star b * (z - -(c / (2 * normSq b) : ℝ) * b)).im = 2 * s3c1_i b z + c := by
      simp only [s3c1_i, normSq_apply, mul_re, mul_im, sub_re, sub_im, neg_re, neg_im, ofReal_re,
       ofReal_im, I_re, I_im, star_def, conj_re, conj_im, re_ofNat, im_ofNat, ← sq]
      field_simp; ring
     simp only [mem_ofPred, h, zero_mul, zero_add, mem_union, mem_singleton_iff, reduceCtorEq,
      false_or, mem_image, some.injEq, exists_eq_right, e]
   · refine inr ⟨-b / a, r / |a|, div_pos p (abs_pos.mpr h), ?_⟩; ext (_ | z); · simp [h]
     have e : a * (normSq (z - -b / a) - (normSq b - a * c) / a ^ 2) =
      a * normSq z + 2 * s3c1_i b z + c := by
      simp only [normSq_apply, s3c1_i, sub_re, sub_im, neg_re, neg_im, div_ofReal_re, div_ofReal_im]
      field_simp; ring
     simp only [mem_ofPred, mem_image, some.injEq, exists_eq_right,
      s3c1_S (by positivity : 0 ≤ r / |a|), div_pow, sq_abs, ← d, ← sub_eq_zero (b := _ / _), ← e,
      mul_eq_zero, h, false_or]
 have m : s3c1_M s3c1_j := fun _ K => by
  rw [s3c1_q' i i]; rcases K with ⟨u, v, U, rfl⟩ | ⟨v, r, p, rfl⟩
  · convert q (-(u * v).im) 0 (‖u‖ / 2) (I * star u / 2) (half_pos (norm_pos_iff.mpr U))
     (by simp [div_pow, normSq_eq_norm_sq]; ring) using 1
    ext (_ | z); · simp [s3c1_j, mul_im, add_comm]
    by_cases h : z = 0; · simp [h, s3c1_j, s3c1_i]
    have n := (normSq_pos.mpr h).ne'
    have e : (u * (s3c1_f z - v)).im =
     (-(u * v).im * normSq z + 2 * s3c1_i (I * star u / 2) z) / normSq z := by
     rw [mul_sub, sub_im, show (u * s3c1_f z).im = 2 * s3c1_i (I * star u / 2) (s3c1_f z) by
      simp only [s3c1_i, div_ofNat_re, div_ofNat_im, mul_re, mul_im, I_re, I_im, star_def, conj_re,
       conj_im]; ring, s3c1_i']; field_simp; ring
    simp only [mem_ofPred, s3c1_s h, mem_union, mem_singleton_iff, reduceCtorEq, false_or,
     mem_image, some.injEq, exists_eq_right, e, div_eq_zero_iff, n, or_false, add_zero]
  · convert q (normSq v - r ^ 2) 1 r (-v) p (by simp) using 1
    ext (_ | z); · simpa [s3c1_j, sub_eq_zero] using s3c1_S (c := v) (z := 0) p.le
    by_cases h : z = 0; · simp [h, s3c1_j, s3c1_i]
    have := (normSq_pos.mpr h).ne'
    simp only [mem_ofPred, s3c1_s h, mem_image, some.injEq, exists_eq_right, s3c1_S p.le,
     sub_eq_add_neg, add_comm _ (-v), s3c1_a, normSq_neg, s3c1_i',
     show normSq (s3c1_f z) = (normSq z)⁻¹ by simp [s3c1_f]]
    exact ⟨fun e => by field_simp at e; linarith, fun e => by field_simp; linarith⟩
 exact ⟨m, s3c1_j, m, i, i⟩
private noncomputable def s3c1_p (b : ℂ) : Option ℂ -> Option ℂ := Option.map (· + b) ∘ s3c1_j
private lemma s3c1_Q (b : ℂ) : s3c1_E (s3c1_p b) := s3c1_z (s3c1_T b) s3c1_H
private lemma s3c1_V {b z} (h : z ≠ b) : s3c1_p b (some (s3c1_f (z - b))) = some z := by
 simp [s3c1_p, s3c1_s (s3c1_N (sub_ne_zero.mpr h)), s3c1_F]
private lemma s3c1_x (p : Option ℂ) : ∃ f, s3c1_E f ∧ f p = none :=
 p.casesOn ⟨id, ⟨by simp [s3c1_M], id, by simp [s3c1_M], fun _ => rfl, fun _ => rfl⟩, rfl⟩
  fun z => ⟨s3c1_j ∘ Option.map (· + -z), s3c1_z s3c1_H (s3c1_T (-z)), by simp [s3c1_j]⟩
private lemma s3c1_Y {p q} (h : p ≠ q) : ∃ f, s3c1_E f ∧ f p = none ∧ f q = some 0 := by
 let ⟨f, F, a⟩ := s3c1_x p
 let ⟨w, b⟩ := Option.ne_none_iff_exists'.mp fun e => h ((s3c1_b F).1 (a.trans e.symm))
 exact ⟨Option.map (· + -w) ∘ f, s3c1_z (s3c1_T (-w)) F, by simp [a], by simp [b]⟩
private lemma s3c1_Z {p q r} (g : p ≠ q) (h : p ≠ r) (k : q ≠ r) :
 ∃ f, s3c1_E f ∧ f p = none ∧ f q = some 0 ∧ f r = some 1 := by
 let ⟨f, F, a, b⟩ := s3c1_Y g
 let ⟨u, c⟩ := Option.ne_none_iff_exists'.mp fun e => h ((s3c1_b F).1 (a.trans e.symm))
 have U : u ≠ 0 := fun e => k ((s3c1_b F).1 (b.trans (e ▸ c.symm)))
 exact ⟨Option.map (u⁻¹ * · + 0) ∘ f, s3c1_z (s3c1_A (inv_ne_zero U) 0) F,
  by simp [a], by simp [b], by simp [c, U]⟩
open Complex Option Set in
private lemma s3c1_u {K L p q r} (A : s3cIsCline K) (B : s3cIsCline L)
 (c : p ≠ q) (d : p ≠ r) (e : q ≠ r) (g : p ∈ K) (h : q ∈ K) (k : r ∈ K) (l : p ∈ L) (m : q ∈ L)
 (n : r ∈ L) : K = L := by
 have w : ∀ {M}, s3cIsCline M -> none ∈ M -> some 0 ∈ M -> some 1 ∈ M -> M = s3c1_R := by
  rintro _ (⟨a, u, U, rfl⟩ | ⟨_, _, _, rfl⟩) x y o; swap; · simp at x
  simp only [mem_union, mem_singleton_iff, reduceCtorEq, false_or, mem_image, some.injEq,
   exists_eq_right, mem_ofPred, zero_sub] at y o
  have i : a.im = 0 := by rw [show a = a * (1 - u) - a * -u by ring, sub_im, y, o, sub_zero]
  congr 2; ext z; rw [mem_ofPred, show a * (z - u) = a * z + a * -u by ring, add_im, y, add_zero]
  simp [mul_im, i, show a.re ≠ 0 from fun s => U (Complex.ext s i)]
 let ⟨f, F, x, y, o⟩ := s3c1_Z c d e
 exact image_injective.mpr (s3c1_b F).1 ((w (F.1 K A) ⟨p, g, x⟩ ⟨q, h, y⟩ ⟨r, k, o⟩).trans
  (w (F.1 L B) ⟨p, l, x⟩ ⟨q, m, y⟩ ⟨r, n, o⟩).symm)
private lemma s3c1_X {p q r} (d : p ≠ q) (e : p ≠ r) (h : q ≠ r) :
 ∃ K, s3cIsCline K ∧ p ∈ K ∧ q ∈ K ∧ r ∈ K :=
 let ⟨_, ⟨_, g, m, l, _⟩, a, b, c⟩ := s3c1_Z d e h; ⟨g '' s3c1_R, m _ s3c1_0,
  ⟨none, Or.inl rfl, a ▸ l p⟩, ⟨_, s3c1_R' Complex.zero_im, b ▸ l q⟩,
  ⟨_, s3c1_R' Complex.one_im, c ▸ l r⟩⟩
private lemma s3c1_D (c : ℂ) {r : ℝ} (h : 0 < r) : s3cIsCline (some '' Metric.sphere c r) :=
 Or.inr ⟨c, r, h, rfl⟩
open Set in
private lemma s3c1_3 {α : Type*} {A : Set α} (h : A.Infinite) :
 ∃ b : Fin 3 -> α, Function.Injective b ∧ ∀ i, b i ∈ A := by
 let ⟨x, a⟩ := h.nonempty; let ⟨y, b, _⟩ := (h.sdiff (finite_singleton x)).nonempty
 let ⟨z, c, _⟩ := (h.sdiff ((finite_singleton x).insert y)).nonempty
 exact ⟨![x, y, z], fun i j _ => by fin_cases i <;> fin_cases j <;> simp_all,
  fun i => by fin_cases i <;> assumption⟩
private lemma s3c1_4 {K L} (A : s3cIsCline K) (B : s3cIsCline L) (n : K ≠ L) :
 (K ∩ L).Finite := Classical.not_not.mp fun i => let ⟨b, j, m⟩ := s3c1_3 i
  n (s3c1_u A B (j.ne (by omega)) (j.ne (by omega)) (j.ne (by omega))
   (m 0).1 (m 1).1 (m 2).1 (m 0).2 (m 1).2 (m 2).2)
private lemma s3c1_5 {g K L a b c u v w} (G : s3cIsSixPtMap g) (A : s3cIsCline K)
 (B : s3cIsCline L) (p : a ∈ K) (q : b ∈ K) (r : c ∈ K)
 (x : g a = u) (y : g b = v) (z : g c = w) (d : u ≠ v) (e : u ≠ w) (f : v ≠ w) (i : u ∈ L)
 (j : v ∈ L) (k : w ∈ L) : ∀ o ∈ K, g o ∈ L :=
 let ⟨_, h, m⟩ := G.1 K A; s3c1_u h B d e f (x ▸ m a p) (y ▸ m b q) (z ▸ m c r) i j k ▸ m
private lemma s3c1_o {K R : Set (Option ℂ)}
 (h : ∃ u v, u ∈ R ∧ v ∈ R ∧ u ≠ v ∧ u ∉ K ∧ v ∉ K) (a : Option ℂ) : ∃ u ∈ R, u ≠ a ∧ u ∉ K :=
 let ⟨u, v, p, q, n, j, k⟩ := h
 @dite _ (u = a) (Classical.propDecidable _) (fun e => ⟨v, q, e ▸ n.symm, k⟩)
  fun e => ⟨u, p, e, j⟩
private lemma s3c1_O {K R : Set (Option ℂ)} (h : ∃ u v, u ∈ R ∧ v ∈ R ∧ u ≠ v ∧ u ∉ K ∧ v ∉ K)
 (a : Option ℂ) (w : a = none ∨ none ∈ K) : ∃ z, some z ∈ R ∧ some z ≠ a ∧ some z ∉ K := by
 obtain ⟨_ | z, r, n, k⟩ := s3c1_o h a; exacts [(w.elim (n ∘ Eq.symm) k).elim, ⟨z, r, n, k⟩]
private lemma s3c1_8 {g : Option ℂ -> Option ℂ} (n : g none = none) {c : ℂ}
 (h : some c ∈ Set.range g) : ∃ x, g (some x) = some c := by
 rcases h with ⟨_ | x, e⟩; · cases n.symm.trans e
 exact ⟨x, e⟩
private def s3c1_q (a b c d : Option ℂ) : Prop := ∃ K, s3cIsCline K ∧ a ∈ K ∧ b ∈ K ∧ c ∈ K ∧ d ∈ K
private def s3c1_C (p q r : ℂ) : Set ℂ := {z | s3c1_q (some p) (some q) (some r) (some z)}
open Metric Or in
private lemma s3c1_W {p q r} (h : p ≠ q) (l : r ∉ s3c1_L p q) :
 ∃ c, ∃ s > 0, s3c1_C p q r = sphere c s ∧ p ∈ sphere c s ∧ q ∈ sphere c s ∧ r ∈ sphere c s := by
 have u : p ≠ r := fun e => l (e ▸ s3c1_l p q); have v : q ≠ r := fun e => l (e ▸ s3c1_d p q)
 let ⟨K, A, x, y, o⟩ := s3c1_X (s3c1_n h) (s3c1_n u) (s3c1_n v)
 rcases A with ⟨a, c, m, rfl⟩ | ⟨c, s, m, rfl⟩
 · exact (l (s3c1_y.mp ((s3c1_u (inl ⟨a, c, m, rfl⟩) (s3c1_k h) (by simp) (by simp) (s3c1_n h)
    (inl rfl) x y (inl rfl) s3c1_g s3c1_h).subset o))).elim
 · refine ⟨c, s, m, Set.ext fun z => ⟨fun ⟨L, B, a, b, d, w⟩ => ?_,
    fun w => ⟨_, s3c1_D c m, x, y, o, z, w, rfl⟩⟩,
    by simpa using x, by simpa using y, by simpa using o⟩
   simpa using (s3c1_u B (s3c1_D c m) (s3c1_n h) (s3c1_n u) (s3c1_n v) a b d x y o).subset w
private lemma s3c1_9 {g K a b c z p q r} (G : s3cIsSixPtMap g) (A : s3cIsCline K) (h : p ≠ q)
 (l : r ∉ s3c1_L p q)
 (d : a ∈ K) (f : b ∈ K) (i : c ∈ K) (j : z ∈ K) (x : g a = some p) (y : g b = some q)
 (k : g c = some r) : ∃ t ∈ s3c1_C p q r, g z = some t := by
 let ⟨o, s, m, e, u, v, w⟩ := s3c1_W h l
 rcases s3c1_5 G A (s3c1_D o m) d f i x y k (s3c1_n h) (s3c1_n fun n => l (n ▸ s3c1_l p q))
  (s3c1_n fun n => l (n ▸ s3c1_d p q)) ⟨p, u, rfl⟩ ⟨q, v, rfl⟩ ⟨r, w, rfl⟩ z j with ⟨t, n, q⟩
 exact ⟨t, e.symm ▸ n, q.symm⟩
private lemma s3c1_U {P : ℝ -> Prop} (h : IsOpen {t | P t}) (z : P 0) : ∃ t > 0, P t :=
 let ⟨d, p, s⟩ := Metric.isOpen_iff.mp h 0 z
 ⟨d / 2, half_pos p, s (by simpa [abs_of_pos p] using half_lt_self p)⟩
open Complex Filter Metric Or Set in
private lemma s3c1_c0 {g b Y} (G : s3cIsSixPtMap g) (R : (range g).Finite) (p : 0 < Y) (c : _)
 (C : ∀ z ∈ ball b Y, g (some z) = c) : False := by
 classical
 let ⟨X, D, E⟩ := s3c1_x c; set K := X ∘ g ∘ s3c1_p b; have J := s3c1_6 (s3c1_7 G D) (s3c1_Q b)
 have F : K none = none := by simp [K, s3c1_p, s3c1_j, C b (mem_ball_self p), E]
 have I : (range K).Finite := (R.image X).subset fun _ ⟨_, e⟩ => e ▸ ⟨_, ⟨_, rfl⟩, rfl⟩
 let o : ℂ := (2 * Y⁻¹ : ℝ); have M := inv_pos.mpr p
 let Z := {r | 0 < r ∧ ∀ z ∈ ball o r, K (some z) = none}
 have N : Y⁻¹ ∈ Z := ⟨M, fun z h => by
  have m := norm_sub_norm_le o z; rw [mem_ball, dist_eq_norm] at h
  rw [norm_sub_rev, show ‖o‖ = 2 * Y⁻¹ by simp [o, abs_of_pos p]] at m
  have n : Y⁻¹ < ‖z‖ := by linarith
  simp [K, s3c1_p, s3c1_s (norm_pos_iff.mp (M.trans n)), E,
   C (s3c1_f z + b) (by simpa [dist_eq_norm, s3c1_f] using inv_lt_of_inv_lt₀ p n)]⟩
 have B : BddAbove Z := by
  let ⟨_, m, _, _⟩ := s3c1_O (J.2.2 _ s3c1_0) none (inl rfl); let ⟨x, e⟩ := s3c1_8 F m
  exact ⟨dist x o, fun _ h => not_lt.mp fun l => nomatch (h.2 x l).symm.trans e⟩
 set Q := sSup Z; have p1 : 0 < Q := M.trans_le (le_csSup B N)
 have hb : ∀ z ∈ ball o Q, K (some z) = none := fun z h => by
  let ⟨_, m, l⟩ := exists_lt_of_lt_csSup ⟨_, N⟩ h; exact m.2 z l
 choose u P using fun n : ℕ => show ∃ u ∈ ball o (Q + 1 / (n + 1)), K (some u) ≠ none from
  not_not.mp fun h => not_lt_of_ge (le_csSup B ⟨by positivity,
   fun z m => not_not.mp fun e => h ⟨z, m, e⟩⟩) (lt_add_of_pos_right _ (by positivity))
 let ⟨w, _, k, S, T⟩ := (isCompact_closedBall o (Q + 1)).tendsto_subseq fun n : ℕ =>
  ((P n).1.le.trans (add_le_add_right
   (div_le_one_of_le₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity)) Q))
 have hw : w ∈ sphere o Q := le_antisymm (by
   simpa using le_of_tendsto_of_tendsto' (T.dist tendsto_const_nhds) (tendsto_const_nhds.add
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp S.tendsto_atTop)) fun n => (P (k n)).1.le)
  (ge_of_tendsto' (T.dist tendsto_const_nhds) fun n => not_lt.mp fun l => (P _).2 (hb _ l))
 obtain ⟨V, A, U⟩ : ∃ c, (∀ d > 0, ∃ s ∈ ball w d, K (some s) = some c) ∧
  (K (some w) = some c ∨ K (some w) = none) := match e : K (some w) with
  | some c => ⟨c, fun _ d => ⟨w, mem_ball_self d, e⟩, inl rfl⟩
  | none => not_not.mp fun m => by
    let ⟨n, q⟩ := (T.eventually ((eventually_all_finset (p := fun o z => K (some z) ≠ o)
     (I.toFinset.erase none)).mpr fun
     | none, h => by simp at h
     | some c, _ => by
       obtain ⟨d, i, h⟩ : ∃ d > 0, ∀ z ∈ ball w d, K (some z) ≠ some c := not_not.mp fun l =>
        m ⟨c, fun d i => not_not.mp fun j => l ⟨d, i, fun z a b => j ⟨z, a, b⟩⟩, inr rfl⟩
       exact mem_of_superset (ball_mem_nhds w i) h)).exists
    exact q _ (Finset.mem_erase.mpr ⟨(P _).2, I.mem_toFinset.mpr ⟨_, rfl⟩⟩) rfl
 set L := Option.map (· + -V) ∘ K; have H := s3c1_7 J (s3c1_T (-V))
 have O : L none = none := by simp [L, F]
 have W : L (some w) = some 0 ∨ L (some w) = none := by rcases U with h | h <;> simp [L, h]
 have f : ∀ {x a}, L (some x) = some a -> a ≠ 0 -> x ≠ w := fun i j e => by
  rcases W with h | h <;> simp [e ▸ i, j] at h
 let ⟨a, c, d, _⟩ := s3c1_O (H.2.2 _ s3c1_0) (some 0) (inr (inl rfl))
 have k : a ≠ 0 := by simpa using d
 let ⟨b, i, _, j⟩ := s3c1_O (H.2.2 _ (s3c1_k k.symm)) none (inl rfl)
 have N := s3c1_y.not.mp j; have l : b ≠ 0 := fun e => N (e ▸ s3c1_l 0 a)
 let ⟨u, v⟩ := s3c1_8 O c; let ⟨y, z⟩ := s3c1_8 O i
 let ⟨M, C, D, J, F⟩ := s3c1_X (s3c1_n (f v k))
  (s3c1_n (s3c1_j' v z fun e => N (e ▸ s3c1_d 0 a))) (s3c1_n (f z l).symm)
 let ⟨_, q, g⟩ := H.1 M C
 obtain ⟨_ | r, s, t, I⟩ := s3c1_o (H.2.2 _ q) (if L (some w) = none then some 0 else none)
 · rcases W with h | h <;> simp [h] at t; exact I (h ▸ g _ J)
 have hr : r ≠ 0 := fun e => by rcases W with h | h; exacts [I (e ▸ h ▸ g _ J), by simp [h, e] at t]
 let ⟨P, zr⟩ := s3c1_8 O s
 obtain ⟨B, _, x, b, a, i, j, D, E, X, T⟩ : ∃ p q x y, q ≠ 0 ∧ q ∉ s3c1_L 0 p ∧
   r ∉ s3c1_L 0 p ∧ L (some x) = some p ∧ L (some y) = some q ∧ some x ∈ M ∧ some y ∈ M :=
  if m : r ∈ s3c1_L 0 a then ⟨b, a, y, u, k, s3c1_w N, fun h => N
   (s3c1_2 k.symm l.symm hr.symm (s3c1_l 0 a) m (s3c1_l 0 b) h (s3c1_d 0 b)), z, v, F, D⟩
  else ⟨a, b, u, y, l, N, m, v, z, D, F⟩
 have u : B ≠ 0 := fun e => i (by simp [s3c1_L, e])
 have O := f D u; let S z := s3c1_f (z - x); set W := S w
 have G := s3c1_N (sub_ne_zero.mpr O.symm)
 have U : W ≠ S b := fun e => f E a (sub_left_injective (s3c1_J e.symm))
 have K : S P ∉ s3c1_L W (S b) := fun h => I (zr ▸ g _ ((s3c1_u C ((s3c1_Q x).1 _ (s3c1_k U))
  (s3c1_n O) (s3c1_n (s3c1_j' D E fun e => i (e.symm ▸ s3c1_d 0 B))) (s3c1_n (f E a).symm) X J T
  ⟨none, inl rfl, by simp [s3c1_p, s3c1_j]⟩ ⟨_, s3c1_g, s3c1_V O.symm⟩
  ⟨_, s3c1_h, s3c1_V (s3c1_j' E D fun e => i (e ▸ s3c1_d 0 B))⟩).symm.subset
  ⟨_, s3c1_y.mpr h, s3c1_V (s3c1_j' zr D fun e => j (e ▸ s3c1_d 0 B))⟩))
 set z := x - o; let c := normSq z - Q ^ 2
 let F u := c * normSq u + 2 * s3c1_i z u + 1
 have hF : ∀ {u}, u ≠ 0 -> F u = normSq u * (normSq (s3c1_f u + x - o) - Q ^ 2) := fun {u} m => by
  have := (normSq_pos.mpr m).ne'; rw [add_sub_assoc, add_comm, s3c1_a, s3c1_i',
   show normSq (s3c1_f u) = (normSq u)⁻¹ by simp [s3c1_f]]; dsimp only [F, c]; field_simp; ring
 have T : F W = 0 := by rw [hF G, s3c1_F, sub_add_cancel, (s3c1_S p1.le).mp hw]; ring
 let d : ℂ := c * W + z
 have hd : normSq d = Q ^ 2 := by
  dsimp only [d, F, c] at T ⊢; rw [s3c1_a, map_mul, normSq_ofReal]
  simp only [s3c1_i, re_ofReal_mul, im_ofReal_mul] at T ⊢; linear_combination c * T
 obtain ⟨y, q2, yw, gy, ql, hl⟩ :
  ∃ y v, y ≠ w ∧ L (some y) = some v ∧ v ∉ s3c1_L 0 B ∧ s3c1_i d (S y - W) ≠ 0 := by
  by_contra l; refine K (((mul_eq_zero (a := normSq d)).mp ?_).resolve_left
   (hd ▸ (sq_pos_of_pos p1).ne'))
  have I : ∀ u v : ℂ, normSq d * (star u * v).im = s3c1_i d u * (d.re * v.im - d.im * v.re) -
   (d.re * u.im - d.im * u.re) * s3c1_i d v := fun _ _ => by
   simp only [normSq_apply, s3c1_i, mul_im, star_def, conj_re, conj_im]; ring
  change normSq d * im (star _ * _) = 0; rw [I, not_not.mp fun m => l ⟨_, _, f E a, E, i, m⟩,
   not_not.mp fun m => l ⟨_, _, f zr hr, zr, j, m⟩]; ring
 set v := S y - W; set l := s3c1_i d v
 let ⟨q, p, X, Y⟩ := s3c1_U (((isOpen_ne (x := 0)).preimage (show Continuous fun q : ℝ =>
  W + (-l * q : ℝ) * v by fun_prop)).inter (isOpen_lt (show Continuous fun q : ℝ =>
  -2 * l ^ 2 + q * (l ^ 2 * c * normSq v) by fun_prop) (continuous_const (y := 0))))
  ⟨by simpa using G, by dsimp; nlinarith [sq_pos_of_ne_zero hl]⟩
 set t := -l * q; have C : F (W + t * v) < 0 := by
  refine lt_of_eq_of_lt ?_ (mul_neg_of_pos_of_neg p Y); dsimp only [F, t, l, d] at T ⊢
  rw [s3c1_a, map_mul, normSq_ofReal]
  simp only [s3c1_i, add_re, add_im, re_ofReal_mul, im_ofReal_mul] at T ⊢; linarith
 let U s := S s + t * (S y - S s)
 have I : ContinuousAt S w := s3c1_G (by fun_prop) (sub_ne_zero.mpr O.symm)
 have J : ContinuousAt U w := I.add ((continuousAt_const.sub I).const_mul _)
 have M : Continuous F := by simp only [F, s3c1_i, normSq_apply]; fun_prop
 let ⟨e, k, P⟩ := Metric.eventually_nhds_iff.mp (inter_mem (inter_mem (isOpen_ne.mem_nhds O.symm)
  (I.eventually (isOpen_ne.mem_nhds fun m => yw (sub_left_injective (s3c1_J m.symm))))) (inter_mem
  (J.eventually (isOpen_ne.mem_nhds X)) ((M.continuousAt.comp J).eventually (gt_mem_nhds C))))
 let ⟨s, r, j⟩ := A e k; let ⟨⟨i, E⟩, N, V⟩ := P r
 let ⟨_, _, Z⟩ := s3c1_9 (s3c1_6 H (s3c1_Q x)) (s3c1_k E) u.symm ql s3c1_g (inl rfl) s3c1_h
  (s3c1_y.mpr ((s3c1_I E).mpr ⟨t, rfl⟩)) (by change L _ = _; rw [s3c1_V i]; simp [L, j])
  (by change L _ = _; simpa [s3c1_p, s3c1_j] using D)
  (by change L _ = _; rw [s3c1_V (s3c1_j' gy D fun m => ql (m ▸ s3c1_d 0 B)), gy])
 change F (U s) < 0 at V; rw [hF N] at V; set a := s3c1_f (U s) + x - o
 have _ : ‖a‖ < Q := by
  rw [normSq_eq_norm_sq a] at V
  nlinarith [show ‖a‖ ^ 2 < Q ^ 2 by nlinarith [normSq_pos.mpr N], p1]
 change L (s3c1_p x (some (U s))) = _ at Z
 simp [L, s3c1_p, s3c1_s N, hb _ (mem_ball.mpr (by rwa [dist_eq_norm]))] at Z
open Metric in
private lemma s3c1_b' {o b : ℂ} {r : ℝ} (h : 0 < r) : ∃ z ∈ ball o r, z ≠ b :=
 by classical exact if e : o = b then ⟨o + (r / 2 : ℝ),
     by simp [dist_eq_norm, abs_of_pos h, half_lt_self h], by simp [e, h.ne']⟩
    else ⟨o, mem_ball_self h, e⟩
open Metric in
private def s3c1_B (g : Option ℂ -> Option ℂ) (F : Set (Option ℂ)) (o : ℂ) (r : ℝ) : Prop :=
 0 < r ∧ (∀ u ∈ ball o r, g (some u) ∈ F) ∧
  ∀ c ∈ F, ∀ w ∈ ball o r, ∀ d > 0, ∃ u ∈ ball w d, g (some u) = c
open Metric in
private lemma s3c1_p' {g F} {o : ℂ} {r : ℝ}
 (h : s3c1_B g F o r) (b : ℂ) : ∃ w e, s3c1_B (g ∘ s3c1_p b) F w e := by
 let ⟨p, K, D⟩ := h; let ⟨z, Z, i⟩ := s3c1_b' (o := o) (b := b) p
 have n := s3c1_N (sub_ne_zero.mpr i)
 let ⟨e, E, S⟩ := Metric.eventually_nhds_iff.mp (Filter.inter_mem (isOpen_ne.mem_nhds n)
  (((s3c1_G continuousAt_id n).add (continuousAt_const (y := b))).eventually
   (isOpen_ball.mem_nhds (show s3c1_f (s3c1_f (z - b)) + b ∈ ball o r by
    rwa [s3c1_F, sub_add_cancel]))))
 refine ⟨_, e, E, fun u l => by let ⟨k, m⟩ := S l; simpa [s3c1_p, s3c1_s k] using K _ m,
  fun a A w W d P => ?_⟩
 let ⟨k, m⟩ := S W; set y := s3c1_f w; have N := s3c1_N k
 let ⟨q, Q, B⟩ := continuousAt_iff.mp
  (s3c1_G (f := (· - b)) (by fun_prop) (by simpa using N) : ContinuousAt _ (y + b)) d P
 let ⟨v, V, J⟩ := D a A _ m (min q ‖y‖) (lt_min Q (norm_pos_iff.mpr N))
 change dist v (y + b) < _ at V; have L := V.trans_le (min_le_left _ _)
 have M : v ≠ b := fun l => lt_irrefl ‖y‖
  (by simpa [l, dist_eq_norm] using V.trans_le (min_le_right _ _))
 exact ⟨s3c1_f (v - b), by simpa [y, s3c1_F] using B L, by change g _ = a; rw [s3c1_V M, J]⟩
private lemma s3c1_s3 {α : Type*} (f : α -> ℝ) {P : α -> Prop} {a b c : α} (x : P a) (y : P b)
 (z : P c) (d : f a ≠ f b) (e : f a ≠ f c) (g : f b ≠ f c) :
 ∃ p q r, P p ∧ P q ∧ P r ∧ f p < f q ∧ f q < f r := by
 rcases lt_or_gt_of_ne d with u | u <;> rcases lt_or_gt_of_ne e with v | v <;>
  rcases lt_or_gt_of_ne g with w | w
 exacts [⟨a, b, c, x, y, z, u, w⟩, ⟨a, c, b, x, z, y, v, w⟩, by linarith, ⟨c, a, b, z, x, y, v, u⟩,
  ⟨b, a, c, y, x, z, u, v⟩, by linarith, ⟨b, c, a, y, z, x, w, v⟩, ⟨c, b, a, z, y, x, w, u⟩]
open Complex Finset in
private lemma s3c1_kl (F : Finset ℂ) {u v r} (X : u ∈ F) (Y : v ∈ F) (Z : r ∈ F) (D : v ≠ r)
 (N : u ∉ s3c1_L v r) :
 ∃ a ∈ F, ∃ b ∈ F, a ≠ b ∧ ∀ c ∈ F, c ∈ s3c1_L a b -> c = a ∨ c = b := by
 classical
 let E := (F ×ˢ F ×ˢ F).filter fun x => x.2.1 ≠ x.2.2 ∧ x.1 ∉ s3c1_L x.2.1 x.2.2
 let h (x : ℂ × ℂ × ℂ) := |(star (x.2.2 - x.2.1) * (x.1 - x.2.1)).im| / ‖x.2.2 - x.2.1‖
 have M : ∀ {p a b}, p ∈ F -> a ∈ F -> b ∈ F -> a ≠ b -> p ∉ s3c1_L a b -> (p, a, b) ∈ E :=
  fun x y z d l => mem_filter.mpr ⟨mem_product.mpr ⟨x, mem_product.mpr ⟨y, z⟩⟩, d, l⟩
 let ⟨⟨p, a, b⟩, m, O⟩ := exists_min_image E h ⟨_, M X Y Z D N⟩
 let ⟨g, n, L⟩ := mem_filter.mp m; dsimp only at n L
 let ⟨P, A, B⟩ := (mem_product.mp g).imp_right mem_product.mp
 refine ⟨a, A, b, B, n, fun c C l => ?_⟩; by_contra d
 set w := b - a; have W : w ≠ 0 := sub_ne_zero.mpr n.symm; have q := norm_pos_iff.mpr W
 let G z := (z - a) / w; let k := (G p).im; let t z := (G z).re - (G p).re
 have J : ∀ z, (star w * (z - a)).im = ‖w‖ ^ 2 * (G z).im := fun z => by
  rw [show z - a = w * G z from (mul_div_cancel₀ _ W).symm, s3c1_m, im_ofReal_mul,
   normSq_eq_norm_sq]
 have K : 0 < |k| := abs_pos.mpr fun e => L (by change (star w * _).im = 0; rw [J]; simp [k, e])
 let Q z := z ∈ F ∧ z - p = w * (t z - k * I)
 have U : ∀ {z}, z ∈ F -> z ∈ s3c1_L a b -> Q z := fun {z} f s => ⟨f,
  (show z - p = w * (G z - G p) by dsimp only [G]; field_simp; ring).trans (congr_arg (w * ·)
   (Complex.ext (by simp [t])
    (by simp [k, (mul_eq_zero.mp ((J z).symm.trans s)).resolve_left (sq_pos_of_pos q).ne'])))⟩
 have T : ∀ {u v}, Q u -> Q v -> u ≠ v -> t u ≠ t v :=
  fun x y s e => s (sub_left_injective (x.2.trans (e ▸ y.2.symm)))
 have X := U A (s3c1_l a b); have Y := U B (s3c1_d a b); have Z := U C l
 let ⟨x, y, z, f, o, r, i, j⟩ := s3c1_s3 t X Y Z (T X Y n) (T X Z (by tauto)) (T Y Z (by tauto))
 obtain ⟨u, v, S, V, e, _⟩ : ∃ u v, Q u ∧ Q v ∧ t u ≠ t v ∧ (t u - t v) ^ 2 ≤ t v ^ 2 :=
  if _ : 0 ≤ t y then ⟨y, z, o, r, j.ne, by nlinarith⟩ else ⟨y, x, o, f, i.ne', by nlinarith⟩
 let B : ℂ := t v - k * I
 have _ : ‖B‖ ^ 2 = t v ^ 2 + k ^ 2 := by rw [← normSq_eq_norm_sq, normSq_apply]; simp [B, ← sq]
 have H : 0 < ‖B‖ := by nlinarith [sq_pos_of_pos K, sq_abs k, norm_nonneg B]
 have G : (star (v - p) * (u - p)).im = ‖w‖ ^ 2 * (k * (t u - t v)) := by
  rw [V.2, S.2, star_mul, mul_assoc (star B), s3c1_m, ← mul_assoc, mul_comm (star B), mul_assoc,
   im_ofReal_mul, normSq_eq_norm_sq]; congr 1; simp [B]; ring
 have R := O _ (M S.1 P V.1
  (fun s : p = v => (mul_pos q H).ne' (by rw [← norm_mul, ← V.2, s, sub_self, norm_zero])) fun s =>
  mul_ne_zero (sq_pos_of_pos q).ne' (mul_ne_zero (abs_pos.mp K) (sub_ne_zero.mpr e))
   (G.symm.trans s))
 dsimp only [h] at R; rw [J, G, V.2, abs_mul, abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos q),
  norm_mul, sq, mul_assoc, mul_div_cancel_left₀ _ q.ne', mul_assoc, mul_div_mul_left _ _ q.ne',
  le_div_iff₀ H] at R
 have _ := le_of_mul_le_mul_left (R.trans_eq (mul_assoc _ _ _).symm) (mul_pos q K)
 nlinarith [norm_nonneg B, sq_abs (t u - t v), sq_pos_of_pos K, sq_abs k]
private def s3c1_t (K : Set (Option ℂ)) (a b c : Option ℂ) : Prop :=
 s3cIsCline K ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a ∈ K ∧ b ∈ K ∧ c ∈ K
private def s3c1_P (D R : Set (Option ℂ)) : Prop :=
 D ⊆ R ∧ R.Finite ∧ (∃ s : Finset (Option ℂ), 6 ≤ s.card ∧ (s : Set (Option ℂ)) ⊆ R) ∧
  (∀ K, s3cIsCline K -> ∃ u v, u ∈ R ∧ v ∈ R ∧ u ≠ v ∧ u ∉ K ∧ v ∉ K) ∧
  (∀ {K L a p b u w}, s3c1_t K a p b -> s3c1_t L u p w -> a ∈ D -> u ∈ D -> p ∈ R -> b ∈ R ->
   w ∈ R -> b ≠ w -> ∃ y ∈ D, y ∈ K ∧ y ∈ L) ∧
  ∀ {K L a b c u v w}, s3c1_t K a b c -> s3c1_t L u v w -> a ∈ D -> b ∈ D -> c ∈ R -> u ∈ D ->
   v ∈ D -> w ∈ R -> ∃ y ∈ D, y ∈ K ∧ y ∈ L
open Complex Metric Option Or Set in
private lemma s3c1_od {D R} (H : s3c1_P D R) (T : ∃ a ∈ D, ∃ b ∈ D, a ≠ b) :
 (∀ {f}, s3c1_E f -> s3c1_P (f '' D) (f '' R)) ∧ (∃ a ∈ D, ∃ b ∈ D, ∃ c ∈ D, a ≠ b ∧ a ≠ c ∧ b ≠ c)
  ∧ ∀ {K}, s3cIsCline K -> ∃ u ∈ D, u ∉ K := by
 classical
 have M : ∀ {D R f}, s3c1_P D R -> s3c1_E f -> s3c1_P (f '' D) (f '' R) :=
  fun {D R f} ⟨g, r, ⟨s, k, S⟩, O, U, V⟩ F => by
   have j := (s3c1_b F).1; let ⟨_, i, m, l, q⟩ := F
   have B : ∀ {K a b c}, s3c1_t K (f a) (f b) (f c) -> s3c1_t (i '' K) a b c :=
    fun ⟨h, c, d, e, x, y, z⟩ => ⟨m _ h, mt (congr_arg f) c, mt (congr_arg f) d,
     mt (congr_arg f) e, ⟨_, x, l _⟩, ⟨_, y, l _⟩, ⟨_, z, l _⟩⟩
   have W : ∀ {K L}, (∃ y ∈ D, y ∈ i '' K ∧ y ∈ i '' L) -> ∃ y ∈ f '' D, y ∈ K ∧ y ∈ L :=
    fun ⟨y, d, ⟨_, c, p⟩, _, e, o⟩ => ⟨f y, ⟨y, d, rfl⟩, by rwa [← p, q], by rwa [← o, q]⟩
   refine ⟨image_mono g, r.image f, ⟨s.image f, by rwa [Finset.card_image_of_injective s j],
    by simpa using image_mono (f := f) S⟩, fun K h => ?_, ?_, ?_⟩
   · let ⟨u, v, p, o, n, x, y⟩ := O _ (m K h); exact ⟨_, _, ⟨u, p, rfl⟩, ⟨v, o, rfl⟩, j.ne n,
      fun c => x ⟨_, c, l u⟩, fun c => y ⟨_, c, l v⟩⟩
   · rintro _ _ _ _ _ _ _ A C ⟨_, a, rfl⟩ ⟨_, u, rfl⟩ ⟨_, p, rfl⟩ ⟨_, b, rfl⟩ ⟨_, w, rfl⟩ o
     exact W (U (B A) (B C) a u p b w (mt (congr_arg f) o))
   · rintro _ _ _ _ _ _ _ _ A C ⟨_, a, rfl⟩ ⟨_, b, rfl⟩ ⟨_, c, rfl⟩ ⟨_, u, rfl⟩ ⟨_, v, rfl⟩
      ⟨_, w, rfl⟩; exact W (V (B A) (B C) a b c u v w)
 have C : ∀ {D R a b t v}, s3c1_P D R -> none ∈ D -> some a ∈ R ->
  some b ∈ R -> some t ∈ D -> some v ∈ R -> a ≠ b -> t ≠ a -> v ∉ s3c1_L t a -> b ≠ v ->
  ∃ z, some z ∈ D ∧ z ∈ s3c1_L a b ∧ z ∈ s3c1_C t a v :=
  fun {_ _ a b t v} h n p q u w d f l k => by
   let ⟨o, s, m, e, x, y, i⟩ := s3c1_W f l
   obtain ⟨_, g, j, z, r, rfl⟩ := h.2.2.2.2.1 ⟨s3c1_k d, by simp, by simp, s3c1_n d, inl rfl,
    s3c1_g, s3c1_h⟩ ⟨s3c1_D o m, s3c1_n f, s3c1_n fun c : t = v => l (c ▸ s3c1_l t a),
    s3c1_n fun c : a = v => l (c ▸ s3c1_d t a), ⟨_, x, rfl⟩, ⟨_, y, rfl⟩, ⟨_, i, rfl⟩⟩
    n u p q w (s3c1_n k)
   exact ⟨z, g, s3c1_y.mp j, e.symm ▸ r⟩
 have O : ∀ {D R a b c}, s3c1_P D R -> a ≠ b -> c ∉ s3c1_L a b ->
  ∃ q, some q ∈ R ∧ q ∉ s3c1_C a b c ∧ q ≠ a ∧ q ≠ b ∧ q ≠ c := fun {_ _ a b c} h d l => by
  let ⟨o, s, m, e, x, y, z⟩ := s3c1_W d l
  let ⟨q, r, _, k⟩ := s3c1_O (h.2.2.2.1 _ (s3c1_D o m)) none (inl rfl)
  have g : q ∉ s3c1_C a b c := fun i => k ⟨q, e ▸ i, rfl⟩
  exact ⟨q, r, g, fun i => g (e.symm ▸ i ▸ x), fun i => g (e.symm ▸ i ▸ y),
   fun i => g (e.symm ▸ i ▸ z)⟩
 have E : ∃ a ∈ D, ∃ b ∈ D, ∃ c ∈ D, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  let ⟨u, x, v, y, n⟩ := T; let ⟨f, F, p, r⟩ := s3c1_Y n; have P := M H F
  let ⟨a, A, m, _⟩ := s3c1_O (P.2.2.2.1 _ s3c1_0) (some 0) (inr (inl rfl))
  have i : a ≠ 0 := by simpa using m
  let ⟨b, B, _, k⟩ := s3c1_O (P.2.2.2.1 _ (s3c1_k i.symm)) none (inl rfl)
  have l := s3c1_y.not.mp k; have d : a ≠ b := fun e => l (e ▸ s3c1_d 0 a)
  have j : b ≠ 0 := fun e => l (e ▸ s3c1_l 0 a)
  have o : 0 ∉ s3c1_L a b := fun g => l (s3c1_v d g (s3c1_l a b) (s3c1_d a b))
  let ⟨q, Q, _, c, e, s⟩ := O P i.symm l
  obtain ⟨z, ⟨w, W, h⟩, L⟩ : ∃ z, some z ∈ f '' D ∧ z ∈ s3c1_L a b := by
   by_cases g : q ∈ s3c1_L 0 a
   · let ⟨z, Z, L, _⟩ := C P ⟨u, x, p⟩ B A ⟨v, y, r⟩ Q d.symm j.symm
      (fun m => l (s3c1_2 i.symm j.symm c.symm (s3c1_l 0 a) g (s3c1_l 0 b) m (s3c1_d 0 b))) e.symm
     exact ⟨z, Z, s3c1_c b a ▸ L⟩
   · let ⟨z, Z, L, _⟩ := C P ⟨u, x, p⟩ A B ⟨v, y, r⟩ Q d i.symm g s.symm; exact ⟨z, Z, L⟩
  exact ⟨u, x, v, y, w, W, n, fun g => by simp [← g, p] at h,
   fun g => o (some.inj (r.symm.trans (g ▸ h)) ▸ L)⟩
 refine ⟨M H, E, fun {K} G => ?_⟩; by_contra N
 let ⟨u, d, v, j, w, k, c, m, n⟩ := E; let ⟨f, F, p, r, s⟩ := s3c1_Z c m n; have P := M H F
 have S : ∀ o ∈ D, o ∈ K := fun o h => not_not.mp fun g => N ⟨o, h, g⟩
 have e := s3c1_u (F.1 K G) s3c1_0 (by simp) (by simp) (by simp) ⟨_, S u d, p⟩ ⟨_, S v j, r⟩
  ⟨_, S w k, s⟩ (inl rfl) (s3c1_R' zero_im) (s3c1_R' one_im)
 let ⟨a, A, _, B⟩ := s3c1_O (P.2.2.2.1 _ s3c1_0) none (inl rfl)
 have i : a.im ≠ 0 := fun g => B (s3c1_R' g)
 have Y : ∀ {o}, o.im = 0 -> a ≠ o := fun h g => i (g ▸ h)
 have J : ∀ {x t}, x ≠ t -> x.im = 0 -> t.im = 0 -> x ∉ s3c1_L a t := fun {_ t} h g l o =>
  i (s3c1_r h g l (s3c1_v (Y l) o (s3c1_d a t) (s3c1_l a t)))
 let ⟨q, Q, L, x, y, o⟩ := O P zero_ne_one (s3c1_1.not.mpr i)
 have Z : ∀ {b t}, some b ∈ f '' D -> some t ∈ f '' D -> b.im = 0 -> t.im = 0 -> q ∉ s3c1_L b a ->
  t ≠ q -> s3c1_q (some b) (some a) (some t) (some q) := fun {_ _} X U g l I V => by
  let ⟨_, ⟨a, b, c⟩, h, f, i, j, k, m, n⟩ := C P ⟨u, d, p⟩ A (P.1 U) X Q (Y l) (Y g).symm I V
  exact ⟨f, i, j, k, (not_not.mp fun q => J q (s3c1_r' (e.subset ⟨a, S a b, c⟩)) l h) ▸ n, m⟩
 by_cases g : q ∈ s3c1_L 0 a
 · let ⟨f, h, b, c, d, e⟩ := Z ⟨w, k, s⟩ ⟨v, j, r⟩ one_im zero_im (fun h =>
    J one_ne_zero one_im zero_im (s3c1_2 (Y zero_im) (Y one_im) o (s3c1_c a 0 ▸ g)
     (s3c1_l a 0) (s3c1_c a 1 ▸ h) (s3c1_l a 1) (s3c1_d a 1))) x.symm
   exact L ⟨f, h, d, b, c, e⟩
 · let ⟨f, h, d, c, b, e⟩ := Z ⟨v, j, r⟩ ⟨w, k, s⟩ zero_im one_im g y.symm
   exact L ⟨f, h, d, b, c, e⟩
private lemma s3c1_t' {a b c} (u : a ≠ b) (v : a ≠ c) (w : b ≠ c) : ∃ K, s3c1_t K a b c :=
 let ⟨K, h, x, y, z⟩ := s3c1_X u v w; ⟨K, h, u, v, w, x, y, z⟩
open Function Or Set in
private lemma s3c1_k4 {E R L d u v} (H : s3c1_P E R) (Y : ∀ {K}, s3cIsCline K -> ∃ u ∈ E, u ∉ K)
 (x : Fin 3 -> _) (A : s3cIsCline L) (B : Injective x) (Z : ∀ i, x i ∈ E ∧ x i ∈ L ∧ x i ≠ d)
 (C : d ∈ R) (D : d ∈ L) (G : u ∈ E) (Q : v ∈ E) (V : ∀ y ∈ E, y ∈ L ∨ y = u ∨ y = v) : False := by
 classical
 let ⟨T, _, _, O, _, J⟩ := H
 have I : ∀ {M a b w y}, s3cIsCline M -> a ≠ b -> a ∈ L -> b ∈ L -> y ∈ L -> a ∈ M -> b ∈ M ->
  y ∈ M -> w ∈ M -> w ∉ L -> y = a ∨ y = b := fun F n c m e f g h k l =>
  not_not.mp fun q => l ((s3c1_u A F n (by tauto) (by tauto) c m e f g h).symm.subset k)
 have W : ∀ {w z a b c}, w ∉ L -> z ∉ L -> w ≠ z -> a ∈ L -> b ∈ L -> c ∈ L -> a ≠ b -> a ≠ c ->
  b ≠ c -> s3c1_q a b w z -> ¬s3c1_q a c w z := fun {w z a b c} i j k l m n o q r
  ⟨_, K, f, M, p, s⟩ ⟨_, F, U, g, y, t⟩ => r ((I K o l m n f M ((s3c1_u K F
   (fun e : a = w => i (e ▸ l)) (fun e : a = z => j (e ▸ l)) k f p s U y t).symm.subset g)
   p i).resolve_left q.symm).symm
 have S : ∀ (r : Fin 3) {a b}, a ∈ E -> b ∈ R -> a ∉ L -> b ∉ L -> a ≠ b ->
  (∀ j ≠ r, b ∈ E -> ¬s3c1_q d (x j) a b) -> (∀ y ∈ E, y ∈ L ∨ y = a ∨ y = b) -> False :=
  fun r {a b} c f i j k l m => by
   have p : r ≠ r + 1 ∧ r ≠ r + 2 ∧ r + 1 ≠ r + 2 := by fin_cases r <;> omega
   obtain ⟨s, t, n, N, o, q⟩ : ∃ s t, r ≠ s ∧ r ≠ t ∧ s ≠ t ∧ ¬s3c1_q (x r) (x s) b a :=
    if g : s3c1_q (x r) (x (r + 1)) b a then ⟨r + 2, r + 1, p.2.1, p.1, p.2.2.symm,
     W j i k.symm (Z r).2.1 (Z _).2.1 (Z _).2.1 (B.ne p.1) (B.ne p.2.1) (B.ne p.2.2) g⟩
    else ⟨r + 1, r + 2, p.1, p.2.1, p.2.2, g⟩
   let ⟨g, h⟩ := s3c1_t' (B.ne n) (fun e : x r = b => j (e ▸ (Z r).2.1))
    fun e : x s = b => j (e ▸ (Z s).2.1)
   let ⟨X, F⟩ := s3c1_t' (fun e : x t = a => i (e ▸ (Z t).2.1)) (Z t).2.2
    fun e : a = d => i (e.symm ▸ D)
   let ⟨y, K, w, z⟩ := J h F (Z r).1 (Z s).1 f (Z t).1 c C
   let ⟨M, U, _, _, P, E, G⟩ := h; let ⟨Q, _, V, _, O, T, H⟩ := F
   rcases m y K with v | rfl | rfl
   · rcases I M U (Z r).2.1 (Z s).2.1 v P E w G j with rfl | rfl <;>
      rcases I Q V (Z t).2.1 D v O H z T i with e | e
     exacts [N (B e), (Z r).2.2 e, o (B e), (Z s).2.2 e]
   · exact q ⟨g, M, P, E, G, w⟩
   · exact l t N.symm K ⟨X, Q, H, O, T, z⟩
 by_cases h : ∃ w ∈ E, w ∉ L ∧ ∀ y ∈ E, y ∈ L ∨ y = w
 · let ⟨w, c, l, a⟩ := h; let ⟨z, b, n, X⟩ := s3c1_o (O L A) w
   exact S 0 c b l X n.symm (fun _ _ g _ => (a z g).elim X n) fun y k => (a y k).imp_right inl
 have F : ∀ w ∈ E, (∀ y ∈ E, y ∈ L ∨ y = w) -> False := fun w c a =>
  if l : w ∈ L then let ⟨y, b, k⟩ := Y A; k ((a y b).elim id (· ▸ l)) else h ⟨w, c, l, a⟩
 have M : u ∉ L := fun g => F v Q fun y k =>
  (V y k).elim inl fun c => c.elim (fun e => inl (e ▸ g)) inr
 have U : v ∉ L := fun g => F u G fun y k =>
  (V y k).elim inl fun c => c.elim inr fun e => inl (e ▸ g)
 have N : u ≠ v := fun g => F u G fun y k => (V y k).imp_right fun c => c.elim id (g ▸ ·)
 have P : ∀ {i j}, i ≠ j -> s3c1_q d (x i) u v -> ¬s3c1_q d (x j) u v := fun {i j} k =>
  W M U N D (Z i).2.1 (Z j).2.1 (Z i).2.2.symm (Z j).2.2.symm (B.ne k)
 obtain ⟨r, K⟩ : ∃ r, ∀ j ≠ r, ¬s3c1_q d (x j) u v :=
  if g : s3c1_q d (x 0) u v then ⟨0, fun _ k => P k.symm g⟩
  else if c : s3c1_q d (x 1) u v then ⟨1, fun _ k => P k.symm c⟩
  else ⟨2, fun j _ => by fin_cases j <;> simp_all⟩
 exact S r G (T Q) M U N (fun j k _ => K j k) V
open Finset Function Or Set in
private lemma s3c1_fk (D R) (B : s3c1_P D R) (G : ∃ a ∈ D, ∃ b ∈ D, a ≠ b) : False := by
 classical
 let ⟨M, ⟨o, P, Q, S, U, W, a, b, c⟩, I⟩ := s3c1_od B G
 let ⟨f, F, h, j⟩ := s3c1_Y a; have L := (s3c1_b F).1
 set E := f '' D; have H := M F; let ⟨T, V, G, D, _, J⟩ := H
 have Y : ∀ {K}, s3cIsCline K -> ∃ u ∈ E, u ∉ K := fun e => by
  let ⟨_, i, m, l, _⟩ := F; let ⟨u, d, k⟩ := I (m _ e)
  exact ⟨_, ⟨u, d, rfl⟩, fun c => k ⟨_, c, l u⟩⟩
 let ⟨v, l⟩ := Option.ne_none_iff_exists'.mp fun e => b (L (h.trans e.symm))
 have z : (0 : ℂ) ≠ v := fun e => c (L (j.trans (e ▸ l.symm)))
 obtain ⟨_ | u, g, q⟩ := Y (s3c1_k z); · exact q (inl rfl)
 have A : {a | some a ∈ E}.Finite := (V.subset T).preimage (Option.some_injective ℂ).injOn
 have k : ∀ {a}, a ∈ A.toFinset ↔ some a ∈ E := A.mem_toFinset
 let ⟨x, r, y, s, n, O⟩ := s3c1_kl _ (k.mpr g) (k.mpr ⟨Q, S, j⟩) (k.mpr ⟨U, W, l⟩)
  z (s3c1_y.not.mp q)
 let K := s3c1_K x y; let p : Fin 3 -> _ := ![none, some x, some y]
 have N : Injective p := fun i j e => by
  fin_cases i <;> fin_cases j <;> cases e <;> first | rfl | cases n rfl
 have C : ∀ i, p i ∈ E ∧ p i ∈ K := fun i => by
  fin_cases i; exacts [⟨⟨o, P, h⟩, inl rfl⟩, ⟨k.mp r, s3c1_g⟩, ⟨k.mp s, s3c1_h⟩]
 have U : ∀ {y}, y ∈ E -> y ∈ K -> ∃ i, y = p i := fun d k => by
  rcases k with rfl | ⟨w, l, rfl⟩; · exact ⟨0, rfl⟩
  rcases O w (k.mpr d) l with rfl | rfl; exacts [⟨1, rfl⟩, ⟨2, rfl⟩]
 let W := {y | y ∈ E ∧ y ∉ K}; have P : ∀ {x} (i), x ∉ K -> p i ≠ x := fun i h e => h (e ▸ (C i).2)
 have Q : s3c1_t K (p 0) (p 1) (p 2) := ⟨s3c1_k n, nofun, nofun, s3c1_n n,
  (C 0).2, (C 1).2, (C 2).2⟩
 have X : ∀ {L a b c}, s3c1_t L a b c -> a ∈ E -> b ∈ E -> c ∈ f '' R -> ∃ i, p i ∈ L :=
  fun t a b c => by
   let ⟨_, d, k, l⟩ := J Q t (C 0).1 (C 1).1 (T (C 2).1) a b c
   let ⟨i, e⟩ := U d k; exact ⟨i, e ▸ l⟩
 have S : ∀ {L a b c d} (i), s3cIsCline L -> a ∈ E -> b ∈ E -> c ∈ E -> d ∈ f '' R -> a ≠ b ->
  a ≠ c -> b ≠ c -> a ≠ d -> b ≠ d -> c ≠ d -> a ∈ L -> b ∈ L -> c ∈ L -> d ∈ L -> p i ∈ L ->
  (∀ y ∈ W, y ∈ L) -> False := fun {_ x y z _} i h a b c q u v w g j k l m n o s A => s3c1_k4 H Y
  ![x, y, z] h (fun r t e => by fin_cases r <;> fin_cases t <;> first
   | rfl | exact absurd e (by assumption) | exact absurd e.symm (by assumption))
   (fun r => by fin_cases r; exacts [⟨a, l, g⟩, ⟨b, m, j⟩, ⟨c, n, k⟩]) q o
   (C (i + 1)).1 (C (i + 2)).1 fun y d => by
    by_cases r : y ∈ K
    · obtain ⟨t, rfl⟩ := U d r
      rcases (show t = i ∨ t = i + 1 ∨ t = i + 2 by fin_cases i <;> fin_cases t <;>
       first | exact inl rfl | exact inr (inl rfl) | exact inr (inr rfl)) with
       rfl | rfl | rfl; exacts [inl s, inr (inl rfl), inr (inr rfl)]
    · exact inl (A y ⟨d, r⟩)
 by_cases Z : ∃ u ∈ W, ∃ v ∈ W, ∃ w ∈ W, u ≠ v ∧ u ≠ w ∧ v ≠ w
 · let ⟨u, a, v, b, w, j, k, p, q⟩ := Z; let ⟨L, l⟩ := s3c1_t' k p q
   let ⟨_, _, _, _, c, r, t⟩ := l; let ⟨i, s⟩ := X l a.1 b.1 (T j.1)
   refine S i l.1 a.1 b.1 j.1 (T (C i).1) k p q (P i a.2).symm (P i b.2).symm (P i j.2).symm
    c r t s s fun x D => ?_; by_contra G
   let z : Fin 4 -> _ := ![u, v, w, x]; have _ : u ≠ x := fun e => G (e ▸ c)
   have _ : v ≠ x := fun e => G (e ▸ r); have _ : w ≠ x := fun e => G (e ▸ t)
   have m : Injective z := fun d e h => by fin_cases d <;> fin_cases e <;> first
    | rfl | exact absurd h (by assumption) | exact absurd h.symm (by assumption)
   have B : ∀ d, z d ∈ W := fun d => by fin_cases d; exacts [a, b, j, D]
   have E : ∀ d : Fin 4, d + 1 ≠ d + 2 ∧ d + 1 ≠ d + 3 ∧ d + 2 ≠ d + 3 := fun d => by
    fin_cases d <;> exact ⟨by rintro ⟨⟩, by rintro ⟨⟩, by rintro ⟨⟩⟩
   choose M I using fun d => s3c1_t' (m.ne (E d).1) (m.ne (E d).2.1) (m.ne (E d).2.2)
   have f : ∀ d e : Fin 4, e ≠ d -> z e ∈ M d := fun d e k => by
    let ⟨_, _, _, g, h, n⟩ := (I d).2; fin_cases d <;> fin_cases e <;>
     first | cases k rfl | exact g | exact h | exact n
   choose g O using fun d => X (I d) (B _).1 (B _).1 (T (B _).1)
   let ⟨d, h, n, A⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simp)
   let ⟨v, J, w, R, y⟩ := one_lt_card.mp (show 1 < ((univ.erase d).erase h).card by
    rw [card_erase_of_mem (by simp [n.symm]), card_erase_of_mem (by simp)]; simp)
   simp only [mem_erase] at J R
   have V := s3c1_u (I d).1 (I h).1 (m.ne y) (P _ (B v).2).symm (P _ (B w).2).symm
    (f d v J.2.1) (f d w R.2.1) (O d) (f h v J.1) (f h w R.1) (A ▸ O h)
   have o : ∀ e, z e ∈ M d := fun e => if R : e = d then R ▸ V.symm.subset (f h d n) else f d e R
   exact G ((s3c1_u l.1 (I d).1 k p q c r t (o 0) (o 1) (o 2)).symm.subset (o 3))
 · by_cases h : ∃ u ∈ W, ∃ v ∈ W, u ≠ v
   · let ⟨u, g, v, o, n⟩ := h; let ⟨s, j, b⟩ := G; let B : Fin 5 -> _ := ![u, v, p 0, p 1, p 2]
     let ⟨q, c, l⟩ := exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt
      ((card_image_le (s := univ) (f := B)).trans (by simp)) j)
     have a : ∀ k, B k ≠ q := fun k e => l (mem_image.mpr ⟨k, by simp, e⟩)
     have A : ∀ y ∈ W, y = u ∨ y = v := fun y d =>
      not_not.mp fun r => Z ⟨u, g, v, o, y, d, n, by tauto, by tauto⟩
     by_cases k : q ∈ K
     · exact s3c1_k4 H Y p Q.1 N
        (fun i => ⟨(C i).1, (C i).2, by fin_cases i; exacts [a 2, a 3, a 4]⟩) (b c) k g.1 o.1
        fun y d => if r : y ∈ K then inl r else inr (A y ⟨d, r⟩)
     · let ⟨L, t⟩ := s3c1_t' n (a 0) (a 1); let ⟨i, r⟩ := X t g.1 o.1 (b c)
       let ⟨_, _, _, _, w, x, z⟩ := t
       exact S i t.1 g.1 o.1 (C i).1 (b c) n (P i g.2).symm (P i o.2).symm (a 0) (a 1) (P i k)
        w x r z r fun y d => (A y d).elim (· ▸ w) (· ▸ x)
   · let ⟨u, g, b⟩ := Y Q.1; let ⟨q, R, c, a⟩ := s3c1_o (D K Q.1) u
     have A : ∀ y ∈ W, y = u := fun y d => not_not.mp fun n => h ⟨y, d, u, ⟨g, b⟩, n⟩
     by_cases l : ∃ i j, i ≠ j ∧ s3c1_q (p i) (p j) u q
     · let ⟨i, j, o, L, k, f, s, w, z⟩ := l
       exact S i k (C i).1 (C j).1 g R (N.ne o) (P i b) (P j b) (P i a) (P j a) c.symm
        f s w z f fun y d => A y d ▸ w
     · let ⟨M, I⟩ := s3c1_t' Q.2.1 (P 0 a) (P 1 a); let ⟨B, V⟩ := s3c1_t' (P 2 b) (P 2 a) c.symm
       let ⟨y, d, w, z⟩ := J I V (C 0).1 (C 1).1 R (C 2).1 g R
       let ⟨_, _, _, _, f, s, m⟩ := I; let ⟨_, _, _, _, o, e, g⟩ := V; by_cases k : y ∈ K
       · obtain ⟨r, rfl⟩ := U d k; fin_cases r
         exacts [l ⟨0, 2, by rintro ⟨⟩, B, V.1, z, o, e, g⟩,
          l ⟨1, 2, by rintro ⟨⟩, B, V.1, z, o, e, g⟩,
          a ((s3c1_u Q.1 I.1 Q.2.1 Q.2.2.1 Q.2.2.2.1 (C 0).2 (C 1).2 (C 2).2 f s w).symm.subset m)]
       · exact l ⟨0, 1, by rintro ⟨⟩, M, I.1, f, s, A y ⟨d, k⟩ ▸ w, m⟩
open Complex Filter Metric Option Or Set in
private lemma s3c1_if {g} (G : s3cIsSixPtMap g) : (range g).Infinite := by
 classical
 by_contra N; have F : (range g).Finite := not_infinite.mp N
 let S (o : ℂ) (r : ℝ) := {c | ∃ z ∈ ball o r, g (some z) = c}
 have A : ∀ n, (∃ o, ∃ r > 0, (F.toFinset.filter (· ∈ S o r)).card = n) ->
  ∃ o r, s3c1_B g (S o r) o r := fun n => Nat.strongRecOn n fun _ H ⟨o, r, p, E⟩ =>
  if d : ∀ c ∈ S o r, ∀ w ∈ ball o r, ∀ d > 0, ∃ u ∈ ball w d, g (some u) = c
  then ⟨o, r, p, fun u h => ⟨u, h, rfl⟩, d⟩ else by
   obtain ⟨_, ⟨z, b, rfl⟩, w, c, q, t, v⟩ :
    ∃ c ∈ S o r, ∃ w ∈ ball o r, ∃ d > 0, ∀ u ∈ ball w d, g (some u) ≠ c := not_not.mp fun l =>
    d fun c m w a q b => not_not.mp fun k => l ⟨c, m, w, a, q, b, fun u i e => k ⟨u, i, e⟩⟩
   let ⟨e, s, f⟩ := isOpen_iff.mp (isOpen_ball.inter isOpen_ball) w ⟨mem_ball_self t, c⟩
   refine H _ (E ▸ Finset.card_lt_card (Finset.ssubset_def.mpr ⟨fun _ h => ?_, fun h => ?_⟩))
    ⟨w, e, s, rfl⟩
   · let ⟨m, u, i, j⟩ := Finset.mem_filter.mp h; exact Finset.mem_filter.mpr ⟨m, u, (f i).2, j⟩
   · let ⟨_, u, i, j⟩ := Finset.mem_filter.mp
      (h (Finset.mem_filter.mpr ⟨F.mem_toFinset.mpr ⟨_, rfl⟩, z, b, rfl⟩)); exact v u (f i).1 j
 let ⟨o, r, B⟩ := A _ ⟨0, 1, one_pos, rfl⟩; set D := S o r
 have M : ∀ {p}, p ∈ range g ->
  ∃ Z X Y, s3cIsSixPtMap Z ∧ range Z = range g ∧ Z none = p ∧ s3c1_B Z D X Y := fun
  | ⟨none, e⟩ => ⟨g, o, r, G, rfl, e, B⟩
  | ⟨some b, e⟩ => let ⟨w, d, C⟩ := s3c1_p' B b; ⟨_, w, d, s3c1_6 G (s3c1_Q b),
     (s3c1_b (s3c1_Q b)).2.range_comp g, by simpa [s3c1_p, s3c1_j] using e, C⟩
 obtain ⟨z, E, Q⟩ : ∃ z ∈ ball o r, g (some z) ≠ g (some o) :=
  not_not.mp fun l => s3c1_c0 G F B.1 _ fun z h => not_not.mp fun n => l ⟨z, h, n⟩
 refine s3c1_fk D (range g) ⟨fun _ ⟨u, _, e⟩ => ⟨some u, e⟩, F, G.2.1, G.2.2,
  fun {_ _ c0 p _ c1 _} ⟨U, a1, a2, a3, k0, k1, k2⟩ ⟨V, E, b2, b3, l0, l1, l2⟩ K L r x z h => ?_,
  fun {_ _ _ _ _ _ _ _} ⟨U, a1, a2, a3, k0, k1, k2⟩ ⟨V, E, b2, b3, l0, l1, l2⟩
   p z r u v h => ?_⟩ ⟨_, ⟨o, mem_ball_self B.1, rfl⟩, _, ⟨z, E, rfl⟩, Q.symm⟩
 · let ⟨Z, X, Y, H, T, N, R, O, Q⟩ := M r
   have i : ∀ {q}, q ∈ range g -> p ≠ q -> ∃ x, Z (some x) = q := fun h n => by
    rcases T.symm ▸ h with ⟨_ | x, e⟩; exacts [(n (N.symm.trans e)).elim, ⟨x, e⟩]
   let ⟨y, m⟩ := i x a3; let ⟨A, f⟩ := i z b3; set t := A - y
   have F : t ≠ 0 := sub_ne_zero.mpr fun e => h (m.symm.trans (e ▸ f))
   let ⟨s, a, o⟩ := s3c1_U (isOpen_ball.preimage (show Continuous fun s : ℝ =>
    X + s * (I * t) by fun_prop)) (show X + (0 : ℝ) * (I * t) ∈ ball X Y by simp [R])
   have j : ∀ z, (star (A - z) * (z - y)).im = (star t * (z - y)).im := fun _ => by
    simp only [t, sub_re, sub_im, mul_im, star_def, conj_re, conj_im]; ring
   obtain ⟨w, b, C⟩ : ∃ w ∈ ball X Y, (star (A - w) * (w - y)).im ≠ 0 :=
    if h : (star t * (X - y)).im = 0 then ⟨X + s * (I * t), o, by
     rw [j, add_sub_right_comm, mul_add, add_im, h, zero_add, mul_left_comm, mul_left_comm _ I,
      star_def, mul_comm _ t, mul_conj]; simp [a.ne', (normSq_pos.mpr F).ne']⟩
    else ⟨X, mem_ball_self R, (j X).symm ▸ h⟩
   let J (a : ℂ × ℂ) := (star (A - a.2) * (a.1 - y)).im
   let S (a : ℂ × ℂ) := y + (J (a.2, a.2) / J a : ℝ) * (a.1 - y)
   have c : Continuous J := by
    simp only [J, mul_im, sub_re, sub_im, star_def, conj_re, conj_im]; fun_prop
   have k : (w, w).1 ≠ y ∧ (w, w).2 ≠ A :=
    ⟨fun e : w = y => C (by simp [e]), fun e : w = A => C (by simp [e])⟩
   let ⟨d, l, P⟩ := Metric.eventually_nhds_iff.mp (inter_mem (inter_mem
    ((isOpen_ne.preimage continuous_fst).mem_nhds k.1)
    ((isOpen_ne.preimage continuous_snd).mem_nhds k.2)) (inter_mem
    ((isOpen_ne.preimage c).mem_nhds C) (((continuousAt_const (y := y)).add
     ((continuous_ofReal.continuousAt.comp (((c.comp (continuous_snd.prodMk
      continuous_snd)).continuousAt).div c.continuousAt C)).mul
      (continuousAt_fst.sub (continuousAt_const (y := y))))).eventually
     (isOpen_ball.mem_nhds (show S (w, w) ∈ ball X Y by
      dsimp only [S]; rw [div_self C]; simpa using b)))))
   let ⟨u, r, G⟩ := Q c0 K w b d l; let ⟨v, D, B⟩ := Q c1 L w b d l
   let ⟨⟨i, j⟩, n, q⟩ := @P (u, v) (max_lt r D)
   exact ⟨_, O _ q, s3c1_5 H (s3c1_k i.symm) U s3c1_h (inl rfl) s3c1_g G N m a1 a2 a3 k0 k1 k2
    _ (s3c1_y.mpr ((s3c1_I i.symm).mpr ⟨_, rfl⟩)), s3c1_5 H (s3c1_k j) V s3c1_g (inl rfl) s3c1_h
    B N f E b2 b3 l0 l1 l2 _ (s3c1_y.mpr (by
     change (star (A - v) * (S (u, v) - v)).im = 0
     rw [show S (u, v) - v = (J (v, v) / J (u, v) : ℝ) * (u - y) - (v - y)
      by dsimp only [S]; ring, mul_sub, sub_im, mul_left_comm, im_ofReal_mul]
     exact sub_eq_zero.mpr (div_mul_cancel₀ _ n)))⟩
 · let ⟨Z, X, Y, H, T, A, R, O, Q⟩ := M r
   have N : ∀ {p : ℂ -> Prop} {c}, IsOpen {z | p z} -> (∃ w ∈ ball X Y, p w) -> c ∈ D ->
    ∃ u ∈ ball X Y, p u ∧ Z (some u) = c := fun {_ c} h ⟨w, m, q⟩ d =>
    let ⟨e, i, s⟩ := isOpen_iff.mp (isOpen_ball.inter h) w ⟨m, q⟩
    let ⟨u, j, k⟩ := Q c d w m e i; ⟨u, (s j).1, (s j).2, k⟩
   let ⟨_, r⟩ := T.symm ▸ h; let ⟨W, _, _, y⟩ := N isOpen_univ ⟨X, mem_ball_self R, trivial⟩ u
   let ⟨_, _, L, C⟩ := N (isOpen_ne (x := W)) (s3c1_b' R) v
   let ⟨K, G, v, m, P⟩ := s3c1_X (s3c1_n (Ne.symm L))
    (fun e => b2 (y ▸ e ▸ r)) (fun e => b3 (C ▸ e ▸ r))
   obtain ⟨f, x, B, d, q⟩ : ∃ (f : ℂ -> ℝ) (x : ℂ), Continuous f ∧ (∀ z, f z = 0 -> some z ∈ K)
    ∧ ∀ t : ℝ, |t| < 1 -> (t < 0 -> f (W + t * x) < 0) ∧ (0 < t -> 0 < f (W + t * x)) := by
    rcases G with ⟨a, c, j, rfl⟩ | ⟨c, s, j, rfl⟩
    · have p : (a * (W - c)).im = 0 := by simpa using v
      have b : ∀ t : ℝ, (a * (W + t * (I * star a) - c)).im = t * normSq a := fun _ => by
       rw [add_sub_right_comm, mul_add, add_im, p, zero_add, mul_left_comm, mul_comm a, mul_assoc,
        mul_comm _ a, star_def, mul_conj]; simp
      have := normSq_pos.mpr j; exact ⟨fun z => (a * (z - c)).im, I * star a, by fun_prop,
       fun z h => inr ⟨z, h, rfl⟩, fun t _ => ⟨fun _ => by dsimp only; rw [b]; nlinarith,
        fun _ => by dsimp only; rw [b]; positivity⟩⟩
    · have p : normSq (W - c) = s ^ 2 := (s3c1_S j.le).mp (by simpa using v)
      have b : ∀ t : ℝ, normSq (W + t * (W - c) - c) - s ^ 2 = t * (2 + t) * s ^ 2 := fun t => by
       rw [show W + (t : ℂ) * (W - c) - c = ((1 + t : ℝ) : ℂ) * (W - c) by push_cast; ring,
        map_mul, normSq_ofReal, p]; ring
      have i := sq_pos_of_pos j; refine ⟨fun z => normSq (z - c) - s ^ 2, W - c,
       by simp only [normSq_apply, sub_re, sub_im]; fun_prop,
       fun z h => ⟨z, (s3c1_S j.le).mpr (sub_eq_zero.mp h), rfl⟩, fun t h => ?_⟩
      dsimp only; rw [b]; have k : 0 < 2 + t := by linarith [(abs_lt.mp h).1]
      exact ⟨fun l => mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos l k) i,
       fun l => mul_pos (mul_pos l k) i⟩
   let M s : ℂ := W + (s : ℝ) * x; have c : Continuous M := by fun_prop
   let ⟨k, g, _, a, b⟩ := s3c1_U ((isOpen_gt' (1 : ℝ)).inter (((c.comp
    continuous_neg).isOpen_preimage (ball X Y) isOpen_ball).inter
    (c.isOpen_preimage (ball X Y) isOpen_ball)))
    ⟨(zero_lt_one : (0 : ℝ) < 1), by simpa [M], by simpa [M]⟩
   let ⟨o, S, i, c⟩ := N (isOpen_lt B (continuous_const (y := 0)))
    ⟨_, a, (q (-k) (by rwa [abs_neg, abs_of_pos g])).1 (neg_lt_zero.mpr g)⟩ p
   let ⟨J, s, F, w⟩ := N (isOpen_lt (continuous_const (y := 0)) B)
    ⟨_, b, (q k (by rwa [abs_of_pos g])).2 g⟩ z
   have n : o ≠ J := fun e => not_lt_of_gt F (e ▸ i)
   let ⟨t, l, e⟩ := intermediate_value_Icc zero_le_one
    (show Continuous fun t : ℝ => f (o + t * (J - o)) by fun_prop).continuousOn
    ⟨show _ ≤ (0 : ℝ) by simpa using i.le, by simpa using F.le⟩
   exact ⟨_, O _ (by simpa [real_smul] using (convex_ball X Y).add_smul_sub_mem S s l), s3c1_5 H
    (s3c1_k n) U s3c1_g s3c1_h (inl rfl) c w A a1 a2 a3 k0 k1 k2 _ (s3c1_y.mpr ((s3c1_I n).mpr
     ⟨t, rfl⟩)), s3c1_5 H G V v m P y C r E b2 b3 l0 l1 l2 _ (d _ e)⟩
open Complex Metric Option Or Set in
private lemma s3c1_pn {g F O X} (G : s3cIsSixPtMap g) (N : g none = none) (Z : some F ∈ range g)
 (e : some O ∈ range g) (z : some X ∈ range g)
 (u : F.im = 0) (v : O.im = 0) (D : F ≠ O) {b : Fin 3 -> ℂ} (B : ∀ i, some (b i) ∈ range g)
 (J : ∀ i, (b i).im ≠ 0) (A : ∀ i, X ≠ b i) : ∃ i j, i ≠ j ∧ (b j ∈ s3c1_C F O (b i) ∨
  ∃ w, some w ∈ range g ∧ w ∈ s3c1_C F O (b i) ∧ w ∈ s3c1_L X (b j)) := by
 let ⟨a, c⟩ := s3c1_8 N Z; let ⟨d, l⟩ := s3c1_8 N e
 have S := s3c1_A (div_ne_zero (sub_ne_zero.mpr (s3c1_j' l c D.symm)) two_ne_zero) ((a + d) / 2)
 set f := g ∘ Option.map ((d - a) / 2 * · + (a + d) / 2)
 have H := s3c1_6 G S; have R := (s3c1_b S).2.range_comp g
 have m : f (some (-1)) = some F := by dsimp [f]; rw [← c]; congr 2; ring
 have q : f (some 1) = some O := by dsimp [f]; rw [← l]; congr 2; ring
 let ⟨x, k⟩ := s3c1_8 (g := f) N (R.symm ▸ z)
 choose y C using fun i => s3c1_8 (g := f) N (R.symm ▸ B i)
 have Y : ∀ i, (y i).im ≠ 0 := fun i h => J i (by
  have e := s3c1_5 H s3c1_0 s3c1_0 (inl rfl) (s3c1_R' (by simp)) (s3c1_R' one_im) N m q
   (by simp) (by simp) (s3c1_n D) (inl rfl) (s3c1_R' u) (s3c1_R' v) _ (s3c1_R' h)
  change f _ ∈ _ at e; exact s3c1_r' (C i ▸ e))
 let p i := (normSq (y i) - 1) / (2 * (y i).im)
 let o i : ℂ := p i * I; let r i := ‖1 - o i‖
 have P : ∀ i, 0 < r i := fun i => norm_pos_iff.mpr fun e => by simpa [o] using congr_arg re e
 have E : ∀ i z, normSq (z - o i) - r i ^ 2 = normSq z - 1 - 2 * p i * z.im := fun i z => by
  simp only [r, o, ← normSq_eq_norm_sq, normSq_apply, sub_re, sub_im, one_re, one_im, re_ofReal_mul,
   im_ofReal_mul, I_re, I_im]; ring
 have Q : ∀ i, 2 * p i * (y i).im = normSq (y i) - 1 := fun i => by
  have := Y i; dsimp [p]; field_simp
 have M : ∀ i, (-1 : ℂ) ∈ sphere (o i) (r i) ∧ (1 : ℂ) ∈ sphere (o i) (r i) ∧
  y i ∈ sphere (o i) (r i) := fun i =>
  ⟨(s3c1_S (P i).le).mpr (by have := E i (-1); simp at this; linarith),
   by simp [r], (s3c1_S (P i).le).mpr (by linarith [E i (y i), Q i])⟩
 have K : ∀ i {z}, z ∈ sphere (o i) (r i) -> ∃ w ∈ s3c1_C F O (b i), f (some z) = some w :=
  fun i {z} h => s3c1_9 H (s3c1_D _ (P i)) D (fun l => J i (s3c1_r D u v l))
   ⟨-1, (M i).1, rfl⟩ ⟨1, (M i).2.1, rfl⟩ ⟨y i, (M i).2.2, rfl⟩ ⟨z, h, rfl⟩ m q (C i)
 by_cases s : ∃ i j, i ≠ j ∧ p i = p j
 · let ⟨i, j, n, e⟩ := s; let ⟨w, c, d⟩ := K i (z := y j) (by simpa [o, r, e] using (M j).2.2)
   exact ⟨i, j, n, inl (some.inj ((C j).symm.trans d) ▸ c)⟩
 let ⟨u, v, w, _, _, _, g, h⟩ := s3c1_s3 p (P := fun _ => True) (a := 0) (b := 1) (c := 2)
  trivial trivial trivial (fun e => s ⟨_, _, by omega, e⟩) (fun e => s ⟨_, _, by omega, e⟩)
  (fun e => s ⟨_, _, by omega, e⟩)
 obtain ⟨i, j, n, L⟩ : ∃ i j, i ≠ j ∧ (p j - p i) * (y j).im < 0 := by
  rcases lt_or_gt_of_ne (Y u) with c | c
  · rcases lt_or_gt_of_ne (Y w) with d | d; · exact ⟨v, w, fun e => (e ▸ h).false, by nlinarith⟩
    rcases lt_or_gt_of_ne (Y v) with q | q
    exacts [⟨u, v, fun e => (e ▸ g).false, by nlinarith⟩,
     ⟨w, v, fun e => (e ▸ h).false, by nlinarith⟩]
  · exact ⟨v, u, fun e => (e ▸ g).false, by nlinarith⟩
 have U := s3c1_j' (C j) k (A j).symm; have V := norm_pos_iff.mpr (sub_ne_zero.mpr U.symm)
 have _ : ‖y j - o i‖ ^ 2 < r i ^ 2 := by rw [← normSq_eq_norm_sq]; linarith [E i (y j), Q j]
 let T := (r i + ‖y j - o i‖) / ‖x - y j‖; have W : 0 ≤ T := by positivity
 let ⟨t, _, Z⟩ := intermediate_value_Icc W
  (show Continuous fun t : ℝ => ‖y j + t * (x - y j) - o i‖ by fun_prop).continuousOn
  ⟨show _ ≤ r i by simp; nlinarith [norm_nonneg (y j - o i), P i], by
   have h := norm_sub_norm_le ((T : ℂ) * (x - y j)) (o i - y j)
   rw [show (T : ℂ) * (x - y j) - (o i - y j) = y j + T * (x - y j) - o i by ring, norm_sub_rev,
    norm_mul, norm_real, Real.norm_of_nonneg W, div_mul_cancel₀ _ V.ne'] at h; linarith⟩
 let ⟨w, c, d⟩ := K i (z := y j + t * (x - y j)) (by rwa [mem_sphere, dist_eq_norm])
 exact ⟨i, j, n, inr ⟨w, R ▸ ⟨_, d⟩, c, s3c1_y.mp (d ▸ s3c1_5 H (s3c1_k U.symm) (s3c1_k (A j))
  (inl rfl) s3c1_g s3c1_h N k (C j) (by simp) (by simp) (s3c1_n (A j)) (inl rfl) s3c1_g s3c1_h _
  (s3c1_y.mpr (s3c1_c x (y j) ▸ (s3c1_I U).mpr ⟨t, rfl⟩)))⟩⟩
open Set in
private lemma s3c1_nm {g a b c} (G : s3cIsSixPtMap g) (h : a ∈ range g) (u : a ≠ b) (v : a ≠ c)
 (w : b ≠ c) : ∃ f q, s3c1_E f ∧ s3cIsSixPtMap q ∧ q none = none ∧ range q = f '' range g ∧
  f a = none ∧ f b = some 0 ∧ f c = some 1 := by
 let ⟨p, k⟩ := h; let ⟨f, F, x, y, z⟩ := s3c1_Z u v w; let ⟨r, ⟨n, s, d, l, o⟩, e⟩ := s3c1_x p
 have S : s3c1_E s := ⟨d, r, n, o, l⟩
 exact ⟨f, (f ∘ g) ∘ s, F, s3c1_6 (s3c1_7 G F) S, by simp [show s none = p from e ▸ l p, k, x],
  by rw [(s3c1_b S).2.range_comp, range_comp], x, y, z⟩
open Complex Metric Option Or Set in
private lemma s3c1_m2 {g} {K L : Set _} (G : s3cIsSixPtMap g) (T : K.Finite)
 (U : range g ⊆ K ∪ L) (C : s3cIsCline L) (X : (range g ∩ L).Infinite) : False := by
 classical
 let ⟨_, b, c, d, n, u, V⟩ := G.2.2 _ C; let ⟨S, g, r⟩ := X.nonempty
 let ⟨f, p, F, H, N, R, i, j, l⟩ := s3c1_nm G c n (fun e => u (e ▸ r)) fun e => V (e ▸ r)
 have M := (s3c1_b F).1; have P := some_injective ℂ
 rcases F.1 _ C with ⟨_, _, _, E⟩ | ⟨v, s, I, E⟩
 · let ⟨q, h, e⟩ := E.symm.subset (inl rfl); exact u (M (e.trans i.symm) ▸ h)
 have Z : (0 : ℂ) ∉ sphere v s := fun h => by
  let ⟨q, a, e⟩ := E.symm.subset ⟨0, h, rfl⟩; exact V (M (e.trans j.symm) ▸ a)
 have O : (1 : ℂ) ∈ sphere v s := by simpa using E.subset ⟨S, r, l⟩
 have y : ∀ {a b}, a ≠ b -> (s3c1_L a b ∩ sphere v s).Finite := fun h =>
  ((s3c1_4 (s3c1_k h) (s3c1_D v I) fun e => by
   simpa using e.subset (inl rfl)).preimage P.injOn).subset fun z k => ⟨s3c1_y.mpr k.1, z, k.2, rfl⟩
 have A : {z | some z ∈ range p ∧ z ∈ sphere v s ∧ z.im ≠ 0}.Infinite := fun k =>
  (R ▸ E ▸ ((image_inter M).symm ▸ X.image M.injOn).sdiff ((y zero_ne_one).image some))
   ((k.image some).subset fun _ ⟨⟨a, z, d, e⟩, l⟩ =>
    ⟨z, ⟨e ▸ a, d, fun h => l ⟨z, ⟨s3c1_1.mpr h, d⟩, e⟩⟩, e⟩)
 let ⟨c, J, q⟩ := s3c1_3 A
 have Q : ∀ {i z}, z ∈ s3c1_C 0 1 (c i) -> z ∈ sphere v s -> z = 1 ∨ z = c i :=
  fun {i z} ⟨_, D, a, l, d, t⟩ k => not_not.mp fun h => Z (by
   simpa using (s3c1_u D (s3c1_D v I) (s3c1_n fun e => (q i).2.2 (by simp [← e]))
    (s3c1_n (by tauto)) (s3c1_n (by tauto)) l d t ⟨1, O, rfl⟩ ⟨_, (q i).2.1, rfl⟩
    ⟨z, k, rfl⟩).subset a)
 let ⟨t, ⟨a, D, W⟩, B⟩ := (A.sdiff ((finite_range c).union (finite_iUnion fun j =>
  (((T.image f).preimage P.injOn).sdiff : Set.Finite (_ \ {c j})).biUnion
   fun _ ⟨_, l⟩ => y (Ne.symm l)))).nonempty
 have m : ∀ i, t ≠ c i := fun i e => B (inl ⟨i, e.symm⟩)
 let ⟨i, j, o, Y⟩ := s3c1_pn H N (R.symm.subset ⟨b, d, j⟩) (R.symm.subset ⟨S, g, l⟩) a
  zero_im one_im zero_ne_one (fun k => (q k).1) (fun k => (q k).2.2) m
 refine Y.elim (fun h => (Q h (q j).2.1).elim (fun e => (q j).2.2 (by simp [e]))
  fun e => o (J e.symm)) fun ⟨w, z, f, l⟩ => ?_
 have x : w ∉ sphere v s := fun h => by
  have k : w ≠ t ∧ w ≠ c j := (Q f h).elim (fun e => ⟨fun d => W (by simp [d ▸ e]),
   fun d => (q j).2.2 (by simp [d ▸ e])⟩) fun e => ⟨e ▸ (m i).symm, e ▸ J.ne o⟩
  exact absurd ((s3c1_u (s3c1_k (m j)) (s3c1_D v I) (s3c1_n (m j)) (s3c1_n k.1.symm)
   (s3c1_n k.2.symm) s3c1_g s3c1_h (s3c1_y.mpr l) ⟨_, D, rfl⟩ ⟨_, (q j).2.1, rfl⟩
   ⟨w, h, rfl⟩).subset (inl rfl)) (by simp)
 let ⟨u, d, e⟩ := R.subset z; exact B (inr (mem_iUnion.mpr ⟨j, mem_biUnion
  ⟨(U d).elim (⟨u, ·, e⟩) fun k => (x (by simpa using E.subset ⟨u, k, e⟩)).elim,
   fun k => x (k ▸ (q j).2.1)⟩ ⟨s3c1_v (m j) (s3c1_d _ _) l (s3c1_l _ _), D⟩⟩))
open Complex Finset Option Or Set in
private lemma s3c1_m1 {g m} {K : Fin m -> _} {I : Finset _} {R : Set _} {O r}
 (G : s3cIsSixPtMap g) (C : ∀ l, s3cIsCline (K l)) (T : R.Finite) (U : range g ⊆ R ∪ ⋃ l ∈ I, K l)
 (Z : ∀ l ∈ I, (range g ∩ K l).Infinite) (X : O ∈ I) (l : r ∈ I) (o : K r ≠ K O) : False := by
 classical
 have W : ∀ {f l}, s3c1_E f -> l ∈ I -> (f '' range g ∩ f '' K l).Infinite := fun F h =>
  (image_inter (s3c1_b F).1).symm ▸ (Z _ h).image (s3c1_b F).1.injOn
 have P := some_injective ℂ; let ⟨u, E, q⟩ := s3c1_3 (Z _ X)
 let ⟨f, p, F, H, N, R, a, c, d⟩ := s3c1_nm (b := u 1) (c := u 2) G (q 0).1 (E.ne (by omega))
  (E.ne (by omega)) (E.ne (by omega))
 have Q := s3c1_u (F.1 _ (C O)) s3c1_0 (by simp) (by simp) (by simp) ⟨_, (q 0).2, a⟩
  ⟨_, (q 1).2, c⟩ ⟨_, (q 2).2, d⟩ (inl rfl) (s3c1_R' zero_im) (s3c1_R' one_im)
 have V : ∀ {M}, s3cIsCline M -> M ≠ s3c1_R -> {x | some x ∈ M ∧ x.im = 0}.Finite := fun A n =>
  ((s3c1_4 A s3c1_0 n).preimage P.injOn).subset fun _ h => ⟨h.1, s3c1_R' h.2⟩
 have E : {x | some x ∈ range p ∧ x.im = 0}.Infinite := fun k =>
  (R ▸ Q ▸ (W F X).sdiff (finite_singleton none)) ((k.image some).subset
   fun _ ⟨⟨a, b⟩, n⟩ => b.elim (absurd · n) fun ⟨x, h, e⟩ => ⟨x, ⟨e ▸ a, h⟩, e⟩)
 have s : {z | some z ∈ range p ∧ z.im ≠ 0}.Infinite := fun k =>
  (R ▸ (W F l).sdiff (s3c1_4 (F.1 _ (C r)) s3c1_0 fun e => o (image_injective.mpr (s3c1_b F).1
   (e.trans Q.symm)))) ((k.image some).subset fun
    | none, ⟨⟨_, b⟩, n⟩ => (n ⟨b, inl rfl⟩).elim
    | some z, ⟨⟨a, b⟩, n⟩ => ⟨z, ⟨a, fun h => n ⟨b, s3c1_R' h⟩⟩, rfl⟩)
 let ⟨b, d, B⟩ := s3c1_3 s; let J := I.filter fun a => f '' K a ≠ s3c1_R
 let ⟨x, ⟨p1, e⟩, G⟩ := (E.sdiff (J.finite_toSet.biUnion fun a h =>
  V (F.1 _ (C a)) (mem_filter.mp h).2)).nonempty
 have g : ∀ i, some x ≠ some (b i) := fun i => s3c1_n fun h => (B i).2 (h ▸ e)
 let ⟨y, ⟨p2, k⟩, M⟩ := (E.sdiff ((finite_singleton x).union
  (finite_iUnion fun i => (finite_toSet (univ.erase i)).biUnion
   (t := fun j => {a | a ∈ s3c1_C x (b i) (b j) ∧ a.im = 0}) fun j h => by
    have n := s3c1_n (d.ne (ne_of_mem_erase h).symm); let ⟨M, A, a, c, l⟩ := s3c1_X (g i) (g j) n
    exact (V A fun e => (B i).2 (s3c1_r' (e.subset c))).subset fun _ ⟨⟨_, D, o, v, s, t⟩, k⟩ =>
     ⟨s3c1_u D A (g i) (g j) n o v s a c l ▸ t, k⟩))).nonempty
 have D : x ≠ y := fun e => M (inl e.symm)
 have S : ∀ {i j}, i ≠ j -> b j ∉ s3c1_C x y (b i) := fun {i j} n ⟨_, A, a, c, l, t⟩ =>
  M (inr (mem_iUnion.mpr ⟨i, Set.mem_biUnion (x := j) (by simp [n.symm]) ⟨⟨_, A, a, l, t, c⟩, k⟩⟩))
 have A : (⋃ i, {w | some w ∈ range p ∧ w ∈ s3c1_C x y (b i)}).Finite := finite_iUnion fun i => by
   let ⟨c, _, v, O, q, _, _⟩ := s3c1_W D fun h => (B i).2 (s3c1_r D e k h)
   refine (((T.image f).union (I.finite_toSet.biUnion fun a h =>
    s3c1_4 (F.1 _ (C a)) (s3c1_D c v) fun u =>
     if r : f '' K a = s3c1_R then absurd ((u.symm.trans r).symm.subset (inl rfl)) (by simp)
     else G (mem_biUnion (mem_filter.mpr ⟨h, r⟩) ⟨u.symm.subset ⟨x, q, rfl⟩, e⟩))).preimage
    P.injOn).subset fun w ⟨a, j⟩ => ?_
   let ⟨u, n, t⟩ := R.subset a; refine (U n).imp (⟨u, ·, t⟩) fun q => ?_
   let ⟨a, h, z⟩ := mem_iUnion₂.mp q; exact mem_biUnion h ⟨⟨u, z, t⟩, w, O ▸ j, rfl⟩
 let ⟨z, ⟨c, q⟩, Y⟩ := (E.sdiff (finite_iUnion fun j => A.sdiff.biUnion
  (t := fun w => {a | a ∈ s3c1_L (b j) w ∧ a.im = 0}) fun w ⟨_, n⟩ =>
   (V (s3c1_k (Ne.symm n)) fun e => (B j).2 (s3c1_r' (e.subset (s3c1_g (q := w))))).subset
    fun _ h => ⟨s3c1_y.mpr h.1, h.2⟩)).nonempty
 have L : ∀ i, z ≠ b i := fun i h => (B i).2 (h ▸ q)
 let ⟨i, j, o, t⟩ := s3c1_pn H N p1 p2 c e k D (fun h => (B h).1) (fun h => (B h).2) L
 exact t.elim (S o) fun ⟨w, a, c, l⟩ => Y (mem_iUnion.mpr ⟨j, mem_biUnion
  ⟨mem_iUnion.mpr ⟨i, a, c⟩, fun e => S o (e ▸ c)⟩
  ⟨s3c1_v (L j) (s3c1_d _ _) l (s3c1_l _ _), q⟩⟩)
private theorem s3c_not_subset_finite_clines {g : Option ℂ → Option ℂ}
    (hg : s3cIsSixPtMap g) (m : ℕ) (Γ : Fin m → Set (Option ℂ))
    (hΓ : ∀ l : Fin m, s3cIsCline (Γ l)) :
    ∃ p : Option ℂ, g p ∉ ⋃ l : Fin m, Γ l := by
 classical
 by_contra a; set S := Set.range g; let I := Finset.univ.filter fun l => (S ∩ Γ l).Infinite
 let R := ⋃ l ∈ Finset.univ \ I, S ∩ Γ l
 have T : R.Finite := (Finset.finite_toSet _).biUnion fun _ h =>
  Set.not_infinite.mp fun i => (Finset.mem_sdiff.mp h).2 (Finset.mem_filter.mpr ⟨by simp, i⟩)
 have U : S ⊆ R ∪ ⋃ l ∈ I, Γ l := by
  rintro _ ⟨p, rfl⟩; let ⟨l, h⟩ := Set.mem_iUnion.mp (not_not.mp fun n => a ⟨p, n⟩)
  exact if i : l ∈ I then .inr (Set.mem_biUnion i h)
  else .inl (Set.mem_biUnion (by simp [i]) ⟨⟨p, rfl⟩, h⟩)
 let ⟨O, X⟩ : I.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun e =>
  s3c1_if hg (T.subset fun _ h => (U h).resolve_right (by simp [e]))
 exact if h : ∃ l ∈ I, Γ l ≠ Γ O then
  let ⟨l, M, n⟩ := h; s3c1_m1 hg hΓ T U (fun _ k => (Finset.mem_filter.mp k).2) X M n
 else s3c1_m2 hg T (fun _ k => (U k).imp_right fun r => by
  let ⟨l, i, o⟩ := Set.mem_iUnion₂.mp r; exact (not_not.mp fun n => h ⟨l, i, n⟩ : Γ l = Γ O) ▸ o)
  (hΓ O) (Finset.mem_filter.mp X).2

private abbrev s3c2_r := s3cIsCline
private abbrev s3c2_5 := s3cIsSixPtMap
private abbrev s3c2_O := Option ℂ
private lemma s3c2_n (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
 rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
private noncomputable def s3c2_e : ℂ ≃ₗᵢ[ℝ] Euc 2 :=
 ((stdOrthonormalBasis ℝ ℂ).reindex
  (finCongr ((Module.finrank_eq_card_basis Complex.basisOneI).trans (Fintype.card_fin 2)))).repr
private noncomputable def s3c2_q : Sph 2 ≃ s3c2_O :=
 (stereoEquiv 2).trans s3c2_e.symm.toEquiv.optionCongr
private noncomputable def s3c2_u (p : s3c2_O) : Euc 3 := s3c2_q.symm p
private lemma s3c2_i : Function.Injective s3c2_u := Subtype.val_injective.comp s3c2_q.symm.injective
open Complex in
private lemma s3c2_s {a w : ℂ} (h : a ≠ 0) : (a * w).im = 0 ↔ ∃ t : ℝ, t * star a = w :=
 ⟨fun k => ⟨(a * w).re / ‖a‖ ^ 2, by
   rw [ofReal_div, show ↑(a * w).re = a * w from ext rfl (by simp [k]), div_mul_eq_mul_div,
    mul_right_comm, star_def, mul_conj, normSq_eq_norm_sq, mul_div_cancel_left₀ _ (by simp [h])]⟩,
  fun ⟨t, k⟩ => by rw [← k, mul_left_comm, star_def, mul_conj, ← real_smul]; simp⟩
open Set Metric Submodule AffineSubspace in
private lemma s3c2_k (K : Set s3c2_O) : s3c2_r K ↔ IsRoundSphere 2 2 (s3c2_u '' K) := by
 have im (S) : s3c2_u '' (some '' S) = stereoFromFun '' {u | s3c2_e.symm u ∈ S} := by
  rw [← image_comp, show s3c2_u ∘ some = stereoFromFun ∘ s3c2_e from rfl, image_comp]; congr 1
  exact ext fun u => ⟨by rintro ⟨_, h, rfl⟩; simpa, fun h => ⟨_, h, s3c2_e.apply_symm_apply u⟩⟩
 have P (c r) : s3c2_u '' (some '' sphere c r) = stereoFromFun '' sphere (s3c2_e c) r := by
  rw [im]; congr 1; ext; simp [← s3c2_e.norm_map, map_sub]
 have L {a} (c) (h : a ≠ 0) : s3c2_u '' ({none} ∪ some '' {z | (a * (z - c)).im = 0}) =
   {s3c2_u none} ∪ stereoFromFun '' (mk' (s3c2_e c) (span ℝ {s3c2_e (star a)}) : Set _) := by
  rw [image_union, image_singleton, im]; congr 2; ext u
  change (a * (s3c2_e.symm u - c)).im = 0 ↔ u - s3c2_e c ∈ span ℝ _
  simp only [s3c2_s h, ← Complex.real_smul, mem_span_singleton, ← map_smul]
  exact exists_congr fun _ => ⟨fun k => by simpa [map_sub] using congrArg s3c2_e k,
   fun k => by simpa [map_sub] using congrArg s3c2_e.symm k⟩
 refine ⟨fun h => ?_, fun h => ?_⟩
 · rcases h with ⟨a, c, h, rfl⟩ | ⟨c, r, h, rfl⟩
   · rw [L c h]; exact stereo_hyperplane_roundSphere _ le_rfl
      (by rw [direction_mk', finrank_span_singleton]; simp [h]) ⟨_, self_mem_mk' _ _⟩
   · rw [P]; exact stereo_euclidSphere_roundSphere (by omega) _ h
 · rcases stereo_roundHypersphere_cases h with ⟨Q, O, ⟨q, H⟩, e⟩ | ⟨_, r, h, e⟩
   · rcases finrank_eq_one_iff'.1 O with ⟨v, V, W⟩
     have a : star (s3c2_e.symm v) ≠ 0 := by simp [V]
     refine Or.inl ⟨_, s3c2_e.symm q, a, image_injective.2 s3c2_i (e.trans ?_)⟩; rw [L _ a]
     simp only [star_star, s3c2_e.apply_symm_apply, ← show Q.direction = span ℝ {v.1} from
      le_antisymm (fun w m => let ⟨t, k⟩ := W ⟨w, m⟩; mem_span_singleton.2 ⟨t, congrArg (·.1) k⟩)
       ((span_singleton_le_iff_mem _ _).2 v.2), mk'_eq H]; rfl
   · exact Or.inr ⟨_, r, h, image_injective.2 s3c2_i
      (e.trans (by rw [P, s3c2_e.apply_symm_apply]))⟩
private lemma s3c2_U {K L} (c : s3c2_r K) (d : s3c2_r L) {p q r} (e : p ≠ q) (f : p ≠ r)
 (g : q ≠ r) (h : p ∈ K) (i : q ∈ K) (j : r ∈ K) (k : p ∈ L) (l : q ∈ L) (m : r ∈ L) :
 K = L := Set.image_injective.2 s3c2_i (unique_roundCircle_of_three ((s3c2_k K).1 c)
  ((s3c2_k L).1 d) (s3c2_i.ne e) (s3c2_i.ne f) (s3c2_i.ne g) ⟨p, h, rfl⟩ ⟨q, i, rfl⟩
  ⟨r, j, rfl⟩ ⟨p, k, rfl⟩ ⟨q, l, rfl⟩ ⟨r, m, rfl⟩)
private lemma s3c2_3 {K L} (a : s3c2_r K) (b : s3c2_r L) (n : K ≠ L) {p q} (r : p ≠ q)
 (u : p ∈ K ∩ L) (v : q ∈ K ∩ L) : K ∩ L = {p, q} := Set.Subset.antisymm (fun _ w => by
  by_contra h; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
  exact n (s3c2_U a b h.1 h.2 r w.1 u.1 v.1 w.2 u.2 v.2))
 (by rintro _ (rfl | rfl); exacts [u, v])
private noncomputable def s3c2_j (t : s3c2_O → s3c2_O) (x : Sph 2) : Sph 2 :=
 s3c2_q.symm (t (s3c2_q x))
private def s3c2_M (t : s3c2_O → s3c2_O) := IsMobius 2 (s3c2_j t)
private lemma s3c2_c {t s} (a : s3c2_M t) (b : s3c2_M s) : s3c2_M (t ∘ s) :=
 isMobius_congr (isMobius_comp a b) fun _ => by simp [s3c2_j]
open Function in
private lemma s3c2_v {t} (h : s3c2_M t) : ∃ s, s3c2_M s ∧ LeftInverse s t ∧ RightInverse s t :=
 let ⟨G, g, l, r⟩ := isMobius_inv h; ⟨fun p => s3c2_q (G (s3c2_q.symm p)),
  isMobius_congr g fun _ => by simp [s3c2_j],
  fun p => by simpa [s3c2_j] using congrArg s3c2_q (l (s3c2_q.symm p)),
  fun p => by simpa [s3c2_j] using congrArg s3c2_q (r (s3c2_q.symm p))⟩
private lemma s3c2_m {t} (h : s3c2_M t) {K} (c : s3c2_r K) : s3c2_r (t '' K) :=
 (s3c2_k _).2 ((Set.ext fun _ => ⟨by rintro ⟨_, ⟨p, m, e⟩, rfl⟩; exact ⟨_, ⟨p, m, rfl⟩,
   by rw [← Subtype.ext e]; simp [s3c2_j, s3c2_u]⟩,
  by rintro ⟨_, ⟨p, m, rfl⟩, rfl⟩; exact ⟨_, ⟨p, m, rfl⟩, by simp [s3c2_j, s3c2_u]⟩⟩ :
  sphImage (s3c2_j t) (s3c2_u '' K) = s3c2_u '' (t '' K)) ▸
  isMobius_maps_roundSphere h ((s3c2_k K).1 c))
open Set in
private lemma s3c2_6 {g t s} (T : s3c2_M t) (S : s3c2_M s) (G : s3c2_5 g) :
 s3c2_5 (t ∘ g ∘ s) := by
 classical
 rcases s3c2_v T with ⟨_, i, l, _⟩; rcases s3c2_v S with ⟨_, _, _, k⟩
 have R : range (g ∘ s) = range g := by rw [range_comp, k.surjective.range_eq, image_univ]
 exact ⟨fun _ c => let ⟨_, d, h⟩ := G.1 _ (s3c2_m S c)
   ⟨_, s3c2_m T d, fun p m => ⟨_, h _ ⟨p, m, rfl⟩, rfl⟩⟩,
  let ⟨u, o, r⟩ := G.2.1; ⟨u.image t, by rwa [Finset.card_image_of_injective u l.injective],
   by rw [Finset.coe_image, range_comp, R]; exact image_mono r⟩,
  fun _ c => let ⟨_, _, ⟨x, a⟩, ⟨y, b⟩, n, p, q⟩ := R ▸ G.2.2 _ (s3c2_m i c)
   ⟨_, _, ⟨x, rfl⟩, ⟨y, rfl⟩, l.injective.ne (a.symm ▸ b.symm ▸ n),
    fun h => p (a ▸ ⟨_, h, l _⟩), fun h => q (b ▸ ⟨_, h, l _⟩)⟩⟩
private lemma s3c2_t (h : ℂ → ℂ) :
 s3c2_j (Option.map h) = stereoConj (optMap fun u => s3c2_e (h (s3c2_e.symm u))) := by
 funext x; dsimp only [s3c2_j, stereoConj, s3c2_q, Equiv.trans_apply]
 rw [show stereoEquiv 2 x = stereoTo 2 x from rfl]; cases stereoTo 2 x <;> rfl
private def s3c2_a (a b : ℂ) : s3c2_O → s3c2_O := Option.map (a * · + b)
open Complex in
private lemma s3c2_A {a : ℂ} (h : a ≠ 0) (b : ℂ) : s3c2_M (s3c2_a a b) := by
 have p := norm_pos_iff.2 h; let u := ‖a‖⁻¹ • a; have n : ‖u‖ = 1 := by simp [u, p.ne']
 let L : ℂ ≃ₗᵢ[ℝ] ℂ := .ofSurjective ⟨LinearMap.mulLeft ℝ u, by simp [n]⟩ fun w => ⟨star u * w,
  by change u * _ = w; simp [← mul_assoc, mul_conj, normSq_eq_norm_sq, n]⟩
 rw [s3c2_M, s3c2_a, s3c2_t]; convert stereoConj_comp (isMobius_stereo_add (s3c2_e b))
  (stereoConj_comp (isMobius_stereo_smul p)
   (isMobius_stereo_linIso (s3c2_e.symm.trans (L.trans s3c2_e)))) using 2
 funext x; cases x <;> simp [optMap, L, u, p.ne', ← map_smul]
private lemma s3c2_T {p q r : s3c2_O} (i : p ≠ q) (j : p ≠ r) (k : q ≠ r) :
 ∃ t, s3c2_M t ∧ t p = none ∧ t q = some 0 ∧ t r = some 1 := by
 have J {t a b} (h : s3c2_M t) (e : t a = t b) := let ⟨_, _, l, _⟩ := s3c2_v h; l.injective e
 rcases (match p with
  | none => ⟨id, isMobius_congr (isMobius_id 2) fun _ => by simp [s3c2_j], rfl⟩
  | some z => ⟨(fun x => s3c2_q (stereoConj (unitInvOpt 2) (s3c2_q.symm x))) ∘ s3c2_a 1 (-z),
     s3c2_c (isMobius_congr (isMobius_stereo_unitInv 2) fun _ => by simp [s3c2_j])
      (s3c2_A one_ne_zero _), by
     simp [s3c2_q, stereoConj, s3c2_a, show stereoTo 2 = stereoEquiv 2 from rfl,
      show stereoFrom 2 = (stereoEquiv 2).symm from rfl, unitInvOpt]⟩ :
  ∃ t, s3c2_M t ∧ t p = none) with ⟨t, h, u⟩
 cases v : t q with | none => exact (i (J h (u.trans v.symm))).elim | some z =>
 cases x : t r with | none => exact (j (J h (u.trans x.symm))).elim | some w =>
 have d : w - z ≠ 0 := sub_ne_zero.2 fun e => k (J h (v.trans (e ▸ x.symm)))
 exact ⟨s3c2_a (w - z)⁻¹ (-(w - z)⁻¹ * z) ∘ t, s3c2_c (s3c2_A (inv_ne_zero d) _) h,
  by simp [s3c2_a, u], by simp [s3c2_a, v, neg_mul],
  by simp [s3c2_a, x, neg_mul, ← sub_eq_add_neg, ← mul_sub, inv_mul_cancel₀ d]⟩
open Complex in
private lemma s3c2_d (a b : ℂ) : (a / b).im = (a * star b).im / ‖b‖ ^ 2 := by
 rw [div_eq_mul_inv, inv_def, ← star_def, ← mul_assoc, mul_im, ofReal_re, ofReal_im, mul_zero,
  zero_add, normSq_eq_norm_sq, div_eq_mul_inv]
private def s3c2_L (p d : ℂ) : Set s3c2_O := insert none (Set.range fun t : ℝ => some (p + t * d))
private lemma s3c2_l {p d z : ℂ} (h : d ≠ 0) : some z ∈ s3c2_L p d ↔ ((z - p) * star d).im = 0 := by
 rw [mul_comm, s3c2_s (star_ne_zero.2 h), star_star]; simp [s3c2_L, eq_sub_iff_add_eq']
private lemma s3c2_h {p z : ℂ} : some z ∈ s3c2_L p 1 ↔ z.im = p.im := by
 simpa [sub_eq_zero] using s3c2_l one_ne_zero
private lemma s3c2_g {p d : ℂ} (h : d ≠ 0) : s3c2_r (s3c2_L p d) :=
 Or.inl ⟨star d, p, star_ne_zero.2 h, Set.ext fun x => by
  cases x with | none => simp [s3c2_L] | some => simp [s3c2_l h, mul_comm]⟩
private lemma s3c2_1 (p d : ℂ) : some p ∈ s3c2_L p d := Or.inr ⟨0, by simp⟩
private lemma s3c2_2 (p q : ℂ) : some q ∈ s3c2_L p (q - p) := Or.inr ⟨1, by simp⟩
private lemma s3c2_E {K} (c : s3c2_r K) {p d z} (h : d ≠ 0) (n : none ∈ K) (A : some p ∈ K)
 (B : some z ∈ K) (l : some z ∈ s3c2_L p d) (ne : p ≠ z) : K = s3c2_L p d :=
 s3c2_U c (s3c2_g h) (by simp) (by simp) (by simpa) n A B (Or.inl rfl) (s3c2_1 p d) l
private lemma s3c2_I {p d q e z} (h : (d * star e).im ≠ 0) (u : some z ∈ s3c2_L p d)
 (v : some z ∈ s3c2_L q e) : s3c2_L p d ∩ s3c2_L q e = {none, some z} ∧ s3c2_L p d ≠ s3c2_L q e :=
 have D : d ≠ 0 := fun k => h (by simp [k]); have E : e ≠ 0 := fun k => h (by simp [k])
 have n (k : s3c2_L p d = s3c2_L q e) := h (by
  have m : some (p + d) ∈ s3c2_L p d := Or.inr ⟨1, by simp⟩; have b := (s3c2_l E).1 (k ▸ m)
  rwa [add_sub_right_comm, add_mul, Complex.add_im, (s3c2_l E).1 (k ▸ s3c2_1 p d), zero_add] at b)
 ⟨s3c2_3 (s3c2_g D) (s3c2_g E) n (by simp) ⟨Or.inl rfl, Or.inl rfl⟩ ⟨u, v⟩, n⟩
open Complex Set in
private lemma s3c2_p {K} (c : s3c2_r K) {p q d} (D : d ≠ 0) (n : none ∈ K) (Q : some q ∈ K)
 (i : s3c2_L p d ∩ K = {none}) : K = s3c2_L q d := by
 rcases c with ⟨a, o, A, rfl⟩ | ⟨_, _, _, rfl⟩; swap; · simp at n
 rcases Q with h | ⟨_, P, ⟨⟩⟩; · simp at h
 have B : (a * d).im = 0 := by
  by_contra h; let t := -(a * (p - o)).im / (a * d).im
  have : some (p + t * d) ∈ ({none} : Set _) := i ▸ ⟨Or.inr ⟨t, rfl⟩, Or.inr ⟨_, by
   change (a * _).im = 0; rw [add_sub_right_comm, mul_add, mul_left_comm, ← real_smul, add_im,
    smul_im, smul_eq_mul, div_mul_cancel₀ _ h]; linarith, rfl⟩⟩; simp at this
 exact s3c2_E (Or.inl ⟨a, o, A, rfl⟩) D n (Or.inr ⟨q, P, rfl⟩) (Or.inr ⟨q + d, by
  change (a * _).im = 0; rw [add_sub_right_comm, mul_add, add_im, P, B, add_zero], rfl⟩)
  (Or.inr ⟨1, by simp⟩) (by simp [D])
private def s3c2_K (q a b : ℂ) : Set s3c2_O := some '' {z | (q * (z - a) * star (z - b)).im = 0}
private abbrev s3c2_C (a b r : ℂ) := s3c2_K (star (r - a) * (r - b)) a b
open Complex in
private lemma s3c2_o {q : ℂ} (h : q.im ≠ 0) (a b : ℂ) : ∃ o R, (a ≠ b → 0 < R) ∧
 ∀ z, (q * (z - a) * star (z - b)).im / q.im = ‖z - o‖ ^ 2 - R ^ 2 :=
 ⟨(2 : ℝ)⁻¹ • (a + b) + (q.re / (2 * q.im)) • (I * (b - a)), ‖b - a‖ * ‖q‖ / (2 * |q.im|),
  fun A => div_pos (mul_pos (norm_pos_iff.2 (sub_ne_zero.2 A.symm))
   (norm_pos_iff.2 fun k => h (by simp [k]))) (mul_pos zero_lt_two (abs_pos.2 h)), fun z => by
   simp only [div_pow, mul_pow, sq_abs, s3c2_n, mul_re, mul_im, sub_re, sub_im, add_re, add_im,
    smul_re, smul_im, smul_eq_mul, I_re, I_im, star_def, conj_re, conj_im]; field_simp; ring⟩
private lemma s3c2_G {q a b} (h : q.im ≠ 0) (C : a ≠ b) : s3c2_r (s3c2_K q a b) :=
 let ⟨o, R, r, k⟩ := s3c2_o h a b; .inr ⟨o, R, r C, by
  dsimp only [s3c2_K]; congr 1; ext z; change _ = (0 : ℝ) ↔ _
  rw [← (div_eq_zero_iff.trans (or_iff_left h)), k, sub_eq_zero, mem_sphere_iff_norm]
  exact ⟨fun e => by nlinarith [norm_nonneg (z - o), r C], (· ▸ rfl)⟩⟩
private lemma s3c2_B {a b r : ℂ} (h : ((r - a) * star (b - a)).im ≠ 0) : s3c2_r (s3c2_C a b r) :=
 s3c2_G (by rwa [show (star (r - a) * (r - b)).im = ((r - a) * star (b - a)).im by simp; ring])
  fun e => h (by simp [e])
private lemma s3c2_4 (a b r : ℂ) :
 some a ∈ s3c2_C a b r ∧ some b ∈ s3c2_C a b r ∧ some r ∈ s3c2_C a b r :=
 ⟨⟨a, by simp, rfl⟩, ⟨b, by simp, rfl⟩, ⟨r, by change (_ : ℝ) = 0; simp; ring, rfl⟩⟩
private lemma s3c2_w {a b r z} (m : some z ∈ s3c2_C a b r) : some r ∈ s3c2_C a b z := by
 rcases m with ⟨_, h, ⟨⟩⟩; refine ⟨r, neg_eq_zero.1 ?_, rfl⟩
 rw [← Complex.conj_im, ← Complex.star_def, ← h]; congr 1; simp only [star_mul', star_star]; ring
private def s3c2_F (a b r p : ℂ) := (star (r - a) * (r - b) * (p - a) * star (p - b)).im
private lemma s3c2_H {a b r p v : ℂ} (Q : (star (r - a) * (r - b)).im ≠ 0) (V : v ≠ 0)
 (P : s3c2_F a b r p / (star (r - a) * (r - b)).im ≤ 0) :
 ∃ z, some z ∈ s3c2_L p v ∧ some z ∈ s3c2_C a b r := by
 rcases s3c2_o Q a b with ⟨o, R, _, k⟩; let w := (p - o) / v
 have D : 0 ≤ R ^ 2 / ‖v‖ ^ 2 - w.im ^ 2 := by
  have : 0 ≤ (R ^ 2 - ‖p - o‖ ^ 2) / ‖v‖ ^ 2 :=
   div_nonneg (by dsimp only [s3c2_F] at P; linarith [k p]) (sq_nonneg _)
  rw [sub_div, ← div_pow ‖p - o‖, ← norm_div, s3c2_n w] at this; linarith [sq_nonneg w.re]
 let t := -w.re + Real.sqrt (R ^ 2 / ‖v‖ ^ 2 - w.im ^ 2)
 refine ⟨_, Or.inr ⟨t, rfl⟩, _, (div_eq_zero_iff.1 ?_).resolve_right Q, rfl⟩
 rw [k, show p + t * v - o = (w + t) * v by simp [w, add_mul, div_mul_cancel₀ _ V]; abel, norm_mul,
  mul_pow, s3c2_n]; simp [t, Real.sq_sqrt D, show ‖v‖ ^ 2 ≠ 0 by simp [V]]
open Complex in
private lemma s3c2_X {a b r z : ℂ} (C : a ≠ b) (A : z ≠ r) :
 some z ∈ s3c2_C a b r ↔ ((a - z) * (b - r) / ((z - r) * (a - b))).im = 0 := by
 set u := (a - z) * (b - r); set v := (z - r) * (a - b)
 rw [show some z ∈ s3c2_C a b r ↔ s3c2_F a b r z = 0 by simp [s3c2_C, s3c2_K, s3c2_F], s3c2_d,
  div_eq_zero_iff, or_iff_left (by simp [v, sub_eq_zero, A, C]), s3c2_F,
  show star (r - a) * (r - b) * (z - a) * star (z - b) = u * star (u - v) by
   rw [show u - v = (r - a) * (z - b) by ring, star_mul']; ring, star_sub, mul_sub, sub_im,
  star_def, mul_conj, ofReal_im, zero_sub, neg_eq_zero]
private def s3c2_R (g : s3c2_O → s3c2_O) (K : Set s3c2_O) :=
 ∃ u v w, u ∈ g '' K ∧ v ∈ g '' K ∧ w ∈ g '' K ∧ u ≠ v ∧ u ≠ w ∧ v ≠ w
private def s3c2_Q (g : s3c2_O → s3c2_O) (p d q e : ℂ) :=
 d ≠ 0 ∧ e ≠ 0 ∧ s3c2_R g (s3c2_L p d) ∧ ∀ x ∈ s3c2_L p d, g x ∈ s3c2_L q e
private lemma s3c2_S {g} (A : s3c2_5 g) {a b r x y z}
 (B : ((r - a) * star (b - a)).im ≠ 0) (C : ((z - x) * star (y - x)).im ≠ 0)
 (D : g (some a) = some x) (E : g (some b) = some y) (F : g (some r) = some z) :
 ∀ p ∈ s3c2_C a b r, g p ∈ s3c2_C x y z :=
 let ⟨_, c, s⟩ := A.1 _ (s3c2_B B); let m := s3c2_4 a b r; let n := s3c2_4 x y z
 s3c2_U (s3c2_B C) c (by rintro ⟨⟩; simp at C) (by rintro ⟨⟩; simp at C)
  (by rintro ⟨⟩; rw [Complex.star_def, Complex.mul_conj] at C; simp at C)
  n.1 n.2.1 n.2.2 (D ▸ s _ m.1) (E ▸ s _ m.2.1) (F ▸ s _ m.2.2) ▸ s
private lemma s3c2_N {g} (C : s3c2_5 g) {K} (c : s3c2_r K) {p a b x y} (D : p ∈ K)
 (A : some a ∈ K) (B : some b ∈ K) (E : g p = none) (F : g (some a) = some x)
 (G : g (some b) = some y) (H : x ≠ y) : ∀ q ∈ K, g q ∈ s3c2_L x (y - x) :=
 let ⟨_, d, s⟩ := C.1 K c
 s3c2_E d (sub_ne_zero.2 H.symm) (E ▸ s _ D) (F ▸ s _ A) (G ▸ s _ B) (s3c2_2 x y) H ▸ s
open Complex Set in
private lemma s3c2_D {g} (H : s3c2_5 g) {e f d : ℂ} {a y : ℝ} (C : e.im ≠ 0)
 (T : f.im ≠ 0) (hy : y ≠ 1) (N : g none = none) (M1 : ∀ x ∈ s3c2_L 0 1, g x ∈ s3c2_L 0 1)
 (M2 : ∀ x ∈ s3c2_L f d, g x ∈ s3c2_L 0 e) (ga : g (some ↑a) = some 1) (gb : g (some 1) = some ↑y)
 (o : g (some f) = some e)
 (hd : (a = 0 ∧ d = 1) ∨ (a ≠ 0 ∧ a ≠ 1 ∧ d = f ∧ g (some 0) = none)) : False := by
 have nz {z : ℂ} (h : z.im ≠ 0) : z ≠ 0 := fun q => h (by simp [q])
 have e0 := nz C; have f0 := nz T; have re (t : ℝ) : (t : ℂ) ≠ e := fun q => C (by simp [← q])
 have e1 : (1 : ℂ) ≠ e := by simpa using re 1
 have yc : (1 : ℂ) ≠ y := by exact_mod_cast hy.symm
 have d0 : d ≠ 0 := by rcases hd with ⟨_, rfl⟩ | ⟨_, _, rfl, _⟩; exacts [one_ne_zero, f0]
 have ry {z : ℂ} (h : z.im ≠ 0) : ((z - 1) * star ((y : ℂ) - 1)).im ≠ 0 := by
  simp [← ofReal_one, ← ofReal_sub, h, sub_ne_zero.2 hy]
 rcases H.1 _ (s3c2_g (p := 1) d0) with ⟨G6, c6, s6⟩
 let G := ![s3c2_L 0 1, s3c2_L 0 e, s3c2_L 1 (e - 1), s3c2_L y (e - y), s3c2_C 1 y e,
  s3c2_K (e⁻¹ - 1) y 1, G6]
 rcases s3c_not_subset_finite_clines H 7 G (fun i => by
  fin_cases i; exacts [s3c2_g one_ne_zero, s3c2_g e0, s3c2_g (sub_ne_zero.2 e1.symm),
   s3c2_g (sub_ne_zero.2 (re y).symm), s3c2_B (ry C), s3c2_G (by simp [C, e0]) yc.symm, c6])
  with ⟨none | r, pr⟩
 · exact pr (mem_iUnion.2 ⟨0, N.symm ▸ Or.inl rfl⟩)
 cases M : g (some r) with | none => exact pr (mem_iUnion.2 ⟨0, M.symm ▸ Or.inl rfl⟩) | some r' =>
 have n' (i) (q : some r' ∈ G i) := pr (mem_iUnion.2 ⟨i, M.symm ▸ q⟩)
 have ri : r.im ≠ 0 := fun q => n' 0 (M ▸ M1 _ (s3c2_h.2 (by simp [q])))
 have J : r'.im ≠ 0 := fun q => n' 0 (s3c2_h.2 (by simp [q]))
 have E : (r' * star e).im ≠ 0 := fun q => n' 1 ((s3c2_l e0).2 (by simpa using q))
 have r1 : 1 - r ≠ 0 := nz (by simp [ri])
 have a1 : a ≠ 1 := by rcases hd with ⟨rfl, _⟩ | ⟨_, q, _, _⟩; exacts [zero_ne_one, q]
 have L {b z} (b1 : 1 ≠ b) (yz : (y : ℂ) ≠ z) (gz : g (some b) = some z)
   (hr : some r ∈ s3c2_L 1 (b - 1)) := M ▸ s3c2_N H (s3c2_g (sub_ne_zero.2 b1.symm)) (Or.inl rfl)
  (s3c2_1 _ _) (s3c2_2 1 b) N gb gz yz _ hr
 have rd : ((r - 1) * star d).im ≠ 0 := fun q => n' 6 (M ▸ s6 _ ((s3c2_l d0).2 q))
 let k := f.im / ((r - 1) * star d).im; have k0 : k ≠ 0 := div_ne_zero T rd
 have K : some (1 + k * (r - 1)) ∈ s3c2_L f d := (s3c2_l d0).2 (by
  rw [add_sub_right_comm, add_mul, mul_assoc, ← real_smul, add_im, show ((1 - f) * star d).im =
   -f.im by rcases hd with ⟨_, rfl⟩ | ⟨_, _, rfl, _⟩ <;> simp [sub_mul, mul_conj], smul_im,
   smul_eq_mul, div_mul_cancel₀ _ rd, neg_add_cancel])
 rcases K.resolve_left (by simp) with ⟨m, hm⟩; have be := Option.some.inj hm; set b := f + m * d
 have b1 : 1 ≠ b := fun q => by simpa [k0, sub_eq_zero, Ne.symm (sub_ne_zero.1 r1)] using
  (by linear_combination -be - q : ↑k * (r - 1) = 0)
 have rb : some r ∈ s3c2_L 1 (b - 1) :=
  Or.inr ⟨k⁻¹, congrArg some (by simp [be, ← mul_assoc, inv_mul_cancel₀ (ofReal_ne_zero.2 k0)])⟩
 have D (q : g (some b) = some e) := n' 3 (L b1 (re y) q rb)
 have m0 : m ≠ 0 := fun q => D (by simpa [b, q] using o); have := ofReal_ne_zero.2 m0
 have cb : ((r - f) * star (b - f)).im ≠ 0 := fun q => n' 1 (M ▸ M2 _ ((s3c2_l d0).2
  (by rw [show star (b - f) = m • star d by simp [b, real_smul], mul_smul_comm, smul_im,
       smul_eq_mul] at q; exact (mul_eq_zero.1 q).resolve_left m0)))
 have br : b - r = (1 - k) * (1 - r) := by rw [be]; ring
 have fb : f ≠ b := by simp [b, m0, d0]
 have rm {u p q z : ℂ} (h : u⁻¹.im = 0) (pq : p ≠ q) (j : z ≠ r) (c : ℝ)
   (eq : (p - z) * (q - r) / ((z - r) * (p - q)) = c * u) : some z ∈ s3c2_C p q r :=
  (s3c2_X pq j).2 (by rw [eq, ← inv_inv u, mul_im, inv_im, h]; simp)
 rcases (by
  rcases hd with ⟨rfl, rfl⟩ | ⟨A, _, B, C⟩
  · let t := (r / (f * (1 - r))).im / (1 - r)⁻¹.im; let U := f * (1 - r) / (t * f - r)
    have V : U⁻¹.im = 0 := by
     rw [show U⁻¹ = t * (1 - r)⁻¹ - r / (f * (1 - r)) by dsimp [U]; field_simp, ← real_smul,
      sub_im, smul_im, smul_eq_mul, div_mul_cancel₀ _ (by simp [ri, r1]), sub_self]
    have W := s3c2_N H (s3c2_g f0) (Or.inl rfl) (s3c2_1 0 f) (Or.inr ⟨1, by simp⟩) N
     (by simpa using ga) o e1 _ (Or.inr ⟨t, congrArg some (zero_add _)⟩)
    have j : t * f ≠ r := fun q => n' 2 (M ▸ q ▸ W); have := sub_ne_zero.2 j
    exact ⟨_, rm V (by simp) j t (by simp only [U, ofReal_zero]; field_simp; ring),
     rm V fb j ((t - 1) * (1 - k) / m) (by
      dsimp only [U]; rw [show f - b = -↑m by simp [b], br]; push_cast; field_simp; ring), W⟩
  · have D := ofReal_ne_zero.2 A; let v := f⁻¹ - (a : ℂ)⁻¹
    have E : v ≠ 0 := fun q => by simpa [v, T, f0] using congrArg im q
    have F : (r / (1 - r)).im ≠ 0 := by
     rw [show r / (1 - r) = (1 - r)⁻¹ - 1 by field_simp; ring]; simp [ri, r1]
    let l := ((1 - r / a) / (v * (1 - r))).im / (r / (1 - r)).im; let Z := (a : ℂ)⁻¹ + l * v
    let U := Z⁻¹ * v * (1 - r) / (Z⁻¹ - r)
    have G : Z ≠ 0 := fun q => D (inv_eq_zero.1
     (by simpa [Z, show l = 0 by simpa [Z, v, T, f0] using congrArg im q] using q))
    have V : U⁻¹.im = 0 := by
     rw [show U⁻¹ = (1 - r / a) / (v * (1 - r)) - l * (r / (1 - r)) by
      dsimp only [U]; field_simp; dsimp only [Z]; field_simp; ring, ← real_smul, sub_im, smul_im,
      smul_eq_mul, div_mul_cancel₀ _ F, sub_self]
    have J : ↑a ≠ f := fun q => T (by simp [← q]); have n := s3c2_4 a f 0
    have W := s3c2_N H (s3c2_B (by simp [A, T])) n.2.2 n.1 n.2.1 C ga o e1 _ ((s3c2_X J
     (inv_ne_zero G)).2 (by rw [sub_zero, sub_zero, show (a - Z⁻¹) * f / (Z⁻¹ * (a - f)) = ↑l by
      have := sub_ne_zero.2 J; field_simp; dsimp only [Z, v]; field_simp; ring, ofReal_im]))
    have j : Z⁻¹ ≠ r := fun q => n' 2 (M ▸ q ▸ W); have := sub_ne_zero.2 j
    have a1' : (a : ℂ) - 1 ≠ 0 := by exact_mod_cast sub_ne_zero.2 a1
    exact ⟨_, rm V (sub_ne_zero.1 a1') j (l * a / (a - 1)) (by
      dsimp only [U]; push_cast; field_simp; dsimp only [Z]; field_simp; ring),
     rm V fb j ((1 - l) * (1 - k) / m) (by
      rw [show f - b = -↑m * f by simp [b, B], br]; dsimp only [U]; push_cast; field_simp
      dsimp only [Z, v]; field_simp; ring), W⟩ :
  ∃ z, some z ∈ s3c2_C a 1 r ∧ some z ∈ s3c2_C f b r ∧ g (some z) ∈ s3c2_L 1 (e - 1))
  with ⟨z, z1, z2, W⟩
 rcases s3c2_S H (by simp [← ofReal_one, ← ofReal_sub, ri, sub_ne_zero.2 a1.symm]) (ry J) ga gb
  M _ z1 with ⟨w, mw, zw⟩
 have w1 : some w ∈ s3c2_C 1 y r' := ⟨w, mw, rfl⟩; rw [← zw] at W
 have O (q : some e ∈ s3c2_C 1 y r') := n' 4 (s3c2_w q)
 cases B : g (some b) with
 | none =>
   have n := s3c2_4 f b r; have i := (s3c2_I (fun q => n' 2 ((s3c2_l (p := 1)
    (sub_ne_zero.2 e1.symm)).2 (by
     rw [show r' - 1 = r' - e + (e - 1) by abel, add_mul, add_im, q]; simp; ring)))
    (s3c2_1 e (r' - e)) (s3c2_2 1 e)).1
   have m : some w ∈ ({none, some e} : Set _) := i ▸ ⟨zw ▸ s3c2_N H (s3c2_B cb) n.2.1 n.1 n.2.2
    B o M (fun q => E (by simp [← q, mul_conj])) _ z2, W⟩
   exact O ((by simpa using m : w = e) ▸ w1)
 | some _ =>
  rcases (B ▸ M2 _ (be.symm ▸ K)).resolve_left (by simp) with ⟨u, G⟩
  cases (zero_add (↑u * e)).symm.trans (Option.some.inj G)
  have A : 1 - u ≠ 0 := sub_ne_zero.2 fun q => D (by simpa [← q] using B)
  have N : some w ∈ s3c2_C e (u * e) r' := zw ▸ s3c2_S H cb (by
   rw [show star (↑u * e - e) = (u - 1) • star e by simp [real_smul, sub_mul], mul_smul_comm,
    smul_im, smul_eq_mul, sub_mul r', sub_im, show (e * star e).im = 0 by simp; ring,
    sub_zero]; exact mul_ne_zero (fun q => A (by linarith)) E)
   o B M _ z2
  rcases W.resolve_left (by simp) with ⟨s, T⟩; cases Option.some.inj T
  have S : s - 1 ≠ 0 := sub_ne_zero.2 fun q => O (by simpa [q] using w1)
  have Q : 1 + s * (e - 1) ≠ r' := fun q => n' 2 (q ▸ W)
  have Y : (y : ℂ) ≠ r' := fun q => J (by simp [← q])
  rcases (if h : (y : ℂ) = u * e then ⟨1, one_ne_zero, by simp [h]⟩ else
   let ⟨t, V⟩ := (L b1 h B rb).resolve_left (by simp); let eq := Option.some.inj V
   have Z : t ≠ 0 := fun q => Y (by simpa [q] using eq)
   ⟨(t - 1) / t, div_ne_zero (sub_ne_zero.2 fun q => E (by
     simp [← eq, q, mul_assoc, mul_conj])) Z,
    by have := ofReal_ne_zero.2 Z; rw [← eq]; push_cast; field_simp; ring⟩ :
   ∃ p : ℝ, p ≠ 0 ∧ u * e - r' = p * (y - r')) with ⟨p, P, F⟩
  set U := ((1 : ℂ) - e) * (y - r') / (1 + s * (e - 1) - r')
  have a := (s3c2_X yc Q).1 w1
  rw [show (1 - _) * (↑y - r') / (_ * (1 - ↑y)) = ↑(s / (1 - y)) * U by
   have := sub_ne_zero.2 yc; dsimp only [U]; push_cast; field_simp; ring] at a
  have c := (s3c2_X (fun q => A (ofReal_eq_zero.1
   (by simpa [← one_sub_mul, e0] using sub_eq_zero.2 q))) Q).1 N
  rw [show (e - _) * (↑u * e - r') / (_ * (e - ↑u * e)) = ↑((s - 1) * p / (1 - u)) * (U / e) by
   dsimp only [U]; rw [F]; push_cast; field_simp; ring] at c
  have M {t : ℝ} {z : ℂ} (h : t ≠ 0) (q : (↑t * z).im = 0) : z.im = 0 :=
   (mul_eq_zero.1 (by rwa [← real_smul, smul_im, smul_eq_mul] at q)).resolve_left h
  have X := M (div_ne_zero (mul_ne_zero S P) A) c
  by_cases d : s = 0
  · have R : r' - 1 ≠ 0 := sub_ne_zero.2 fun q => J (by simp [q])
    rw [show U / e = (e⁻¹ - 1) * (r' - y) / (r' - 1) by
     have : 1 - r' ≠ 0 := fun q => R (by linear_combination -q)
     simp only [U, d, ofReal_zero, zero_mul, add_zero]; field_simp; ring, s3c2_d] at X
    exact n' 5 ⟨r', by simpa [R] using X, rfl⟩
  · exact C (by
     rw [← div_div_cancel₀ (b := e) (show U ≠ 0 by simp [U, sub_eq_zero, e1, Q, Y]), s3c2_d,
      mul_im, star_def, conj_re, conj_im, X, M (div_ne_zero d (sub_ne_zero.2 hy.symm)) a]; simp)
open Complex Set in
private lemma s3c2_P {g} (H : s3c2_5 g) (N : g none = none) {P p Q d2 A B}
 (h1 : p ≠ 0) (h2 : d2 ≠ 0) (c1 : s3c2_r A) (c2 : s3c2_r B)
 (R1 : s3c2_R g (s3c2_L P p)) (R2 : s3c2_R g (s3c2_L Q d2)) (F : ∀ x ∈ s3c2_L P p, g x ∈ A)
 (G : ∀ x ∈ s3c2_L Q d2, g x ∈ B) (C : A ≠ B) {q}
 (W : s3c2_L P p ∩ s3c2_L Q d2 = {none, q}) : A ∩ B = {none, g q} := by
 have J : q ∈ s3c2_L P p ∩ s3c2_L Q d2 := W.symm ▸ Or.inr rfl
 have O : none ∈ A ∩ B := ⟨N ▸ F _ (Or.inl rfl), N ▸ G _ (Or.inl rfl)⟩
 by_cases Z : g q = none; swap; · exact s3c2_3 c1 c2 C (Ne.symm Z) O ⟨F q J.1, G q J.2⟩
 rw [Z]; refine Subset.antisymm (fun w hw => ?_) (by rintro _ (rfl | rfl) <;> exact O)
 cases w with | none => exact Or.inl rfl | some o =>
 exfalso; have ex {K} (A : s3c2_R g K) (z) : ∃ a x, some a ∈ K ∧ x ≠ z ∧ g (some a) = some x := by
  by_contra h; have k {w} : w ∈ g '' K → w = none ∨ w = some z := by
   rintro ⟨none | a, m, rfl⟩; · exact Or.inl N
   cases e : g (some a) with
   | none => exact Or.inl rfl
   | some x => exact Or.inr (congrArg some (Classical.not_not.1 fun n => h ⟨a, x, m, n, e⟩))
  rcases A with ⟨_, _, _, a, b, c, _⟩
  rcases k a with rfl | rfl <;> rcases k b with rfl | rfl <;> rcases k c with rfl | rfl <;> tauto
 rcases ex R1 o with ⟨a1, M, ha, uw, g1⟩; rcases ex R1 M with ⟨b1, u2, hb, uu, g2⟩
 rcases ex R2 o with ⟨i, v2, hc, vw, g3⟩; have D := sub_ne_zero.2 uw
 let t := s3c2_a (M - o)⁻¹ (-(M - o)⁻¹ * o)
 have T := s3c2_A (inv_ne_zero D) (-(M - o)⁻¹ * o)
 have S (z) : t (some z) = some ((M - o)⁻¹ * (z - o)) := congrArg some (by ring)
 have E {L z} (c : s3c2_r L) (w : some o ∈ L) (n : none ∈ L) (m : some z ∈ L) (d : z ≠ o) :
   t '' L = s3c2_L 0 ((M - o)⁻¹ * (z - o)) :=
  have k : (M - o)⁻¹ * (z - o) ≠ 0 := by simp [D, sub_eq_zero, d]
  s3c2_E (s3c2_m T c) k ⟨none, n, rfl⟩ ⟨_, w, (S o).trans (by simp)⟩ ⟨_, m, S z⟩
   (Or.inr ⟨1, by simp⟩) k.symm
 have U : t '' A = s3c2_L 0 1 := inv_mul_cancel₀ D ▸ E c1 hw.1 O.1 (g1 ▸ F _ ha) uw
 let e := (M - o)⁻¹ * (v2 - o); have e0 : e ≠ 0 := by simp [e, D, sub_eq_zero, vw]
 have V : t '' B = s3c2_L 0 e := E c2 hw.2 O.2 (g3 ▸ G _ hc) vw
 have ei : e.im ≠ 0 := fun h => C (image_injective.2
  (fun x y k => by cases x <;> cases y <;> simp [t, s3c2_a, D] at k <;> simp [k])
  ((U.trans (s3c2_E (s3c2_g one_ne_zero) e0 (Or.inl rfl)
   (s3c2_1 _ _) (s3c2_h.2 (by rw [h, zero_im])) (Or.inr ⟨1, by simp⟩) e0.symm)).trans V.symm))
 let y := (M - o)⁻¹ * (u2 - o); have ym : some y ∈ s3c2_L 0 1 := U ▸ ⟨_, g2 ▸ F _ hb, S u2⟩
 have Y : (y.re : ℂ) = y := ext rfl (by rw [ofReal_im, s3c2_h.1 ym, zero_im])
 have ab : a1 ≠ b1 := fun h => uu (Option.some.inj (g2.symm.trans (h ▸ g1)))
 rcases (match q with
  | none =>
   have R := sub_ne_zero.2 ab.symm
   have j := s3c2_E (s3c2_g h1) R (Or.inl rfl) ha hb (s3c2_2 a1 b1) ab
   ⟨_, a1, 1, 0, R, j, (by
     simpa using s3c2_p (s3c2_g h2) R (Or.inl rfl) hc (j ▸ pair_eq_singleton none ▸ W)),
    by simp, by simp, .inl ⟨rfl, rfl⟩⟩
  | some r =>
   have A : b1 - r ≠ 0 := sub_ne_zero.2 fun h => by simp [h, Z] at g2
   have B : i - r ≠ 0 := sub_ne_zero.2 fun h => by simp [h, Z] at g3
   have j := s3c2_E (s3c2_g h1) A (Or.inl rfl) J.1 hb (s3c2_2 r b1) (sub_ne_zero.1 A).symm
   let ⟨a, l⟩ := (j ▸ ha).resolve_left (by simp); have l := (Option.some.inj l).symm
   ⟨_, r, (b1 - r)⁻¹ * (i - r), a, A, j, (by
     rw [mul_inv_cancel_left₀ A]
     exact s3c2_E (s3c2_g h2) B (Or.inl rfl) hc J.2 (Or.inr ⟨-1, by simp⟩) (sub_ne_zero.1 B)),
    (by rw [l]; ring), by simp,
    .inr ⟨fun h => by simp [l, h, Z] at g1, fun h => ab (by simp [l, h]), rfl, Z⟩⟩ :
  ∃ u v d, ∃ a : ℝ, u ≠ 0 ∧ s3c2_L P p = s3c2_L v u ∧ s3c2_L Q d2 = s3c2_L i (u * d) ∧
   u * a + v = a1 ∧ u + v = b1 ∧ ((a = 0 ∧ d = 1) ∨ (a ≠ 0 ∧ a ≠ 1 ∧ d = u⁻¹ * (i - v) ∧
    g (some v) = none))) with ⟨u, v, d, a, R, j, k2, l, eb, hd⟩
 let f := u⁻¹ * (i - v)
 have X : u * f + v = i := by rw [mul_inv_cancel_left₀ R, sub_add_cancel]
 refine s3c2_D (e := e) (f := f) (d := d) (a := a) (y := y.re) (s3c2_6 T (s3c2_A R v) H) ei
  (fun h => ?_) (fun h =>
   uu (by linear_combination ((inv_mul_eq_one₀ D).1 (show y = 1 by rw [← Y, h, ofReal_one])).symm))
  (by simp [s3c2_a, N])
  (by rintro _ (rfl | ⟨s, rfl⟩); exacts [U ▸ ⟨_, F _ (Or.inl rfl), rfl⟩,
   U ▸ ⟨_, F _ (j.symm ▸ Or.inr ⟨s, congrArg some (by simp; ring)⟩), rfl⟩])
  (by rintro _ (rfl | ⟨s, rfl⟩); exacts [V ▸ ⟨_, G _ (Or.inl rfl), rfl⟩,
   V ▸ ⟨_, G _ (by rw [k2]; exact Or.inr ⟨s, congrArg some (by
    change i + _ = u * _ + v; rw [← X]; ring)⟩), rfl⟩])
  (show t (g (some (u * _ + v))) = _ by rw [l, g1, S, inv_mul_cancel₀ D])
  (show t (g (some (u * _ + v))) = _ by rw [mul_one, eb, g2, S, Y])
  (show t (g (some (u * _ + v))) = _ by rw [X, g3, S]) (by simpa [s3c2_a] using hd)
 have m : some i ∈ s3c2_L v u := Or.inr ⟨f.re, congrArg some (by
  rw [show (f.re : ℂ) = f from ext rfl (by simp [h]), add_comm, mul_comm, X])⟩
 have n : some i ∈ ({none, q} : Set _) := W ▸ ⟨j.symm ▸ m, hc⟩
 rw [← (n.resolve_left (by simp) : some i = q), g3] at Z; cases Z
open Real in
private lemma s3c2_V (P : ℝ → ℝ → Prop) (z : P 0 0) (o : P 1 1)
 (f : ∀ {x a b}, P x a → P x b → a = b) (g : ∀ {x y a b}, P x a → P y b → P (x + y) (a + b))
 (r : ∀ {x a}, P x a → P (-x) (-a)) (s : ∀ {x y a b}, P x a → P y b → P (x * y) (a * b))
 (w : ∀ {x}, (∀ a, ¬ P x a) → P x⁻¹ 0) (x : ℝ) : P x x := by
 have N (m : ℕ) : P m m := by
  induction m with | zero => simpa | succ m i => simpa using g i o
 have l {y a} (Y : 0 ≤ y) (h : P y a) : 0 ≤ a := by
  by_cases v : ∃ b, P (sqrt y) b
  · rcases v with ⟨b, B⟩; nlinarith [f h (mul_self_sqrt Y ▸ s B B), sq_nonneg b]
  have q := w fun _ k => v ⟨_, k⟩; have : y ≠ 0 := fun e => v ⟨0, by simpa [e] using z⟩
  have k := f o ((show y * ((sqrt y)⁻¹ * (sqrt y)⁻¹) = 1 by
   rw [← mul_inv_rev, mul_self_sqrt Y, mul_inv_cancel₀ this]) ▸ s h (s q q))
  simp at k
 have p {y} (Y : 0 < y) : ∃ a, P y a := by
  by_contra n; rcases exists_nat_gt y with ⟨m, M⟩; have u := sub_pos.2 M
  have q := w (x := m - y) fun _ h => n ⟨_, (by ring : m + -(m - y) = y) ▸ g (N m) (r h)⟩
  have k := l (div_pos Y u).le ((by have := u.ne'; field_simp; ring :
   (m : ℝ) * (m - y)⁻¹ + -1 = y / (m - y)) ▸ g (s (N m) q) (r o)); norm_num at k
 have A (y) : ∃ a, P y a := (lt_trichotomy y 0).elim (fun h => let ⟨_, k⟩ := p (neg_pos.2 h)
  ⟨_, neg_neg y ▸ r k⟩) (Or.rec (⟨0, · ▸ z⟩) p)
 have L {u v a b} (h : u < v) (U : P u a) (V : P v b) : a < b := by
  have t := sub_pos.2 h; have d := g V (r U); rw [← sub_eq_add_neg, ← sub_eq_add_neg] at d
  rcases A (v - u)⁻¹ with ⟨_, c⟩
  exact sub_pos.1 ((l t.le d).lt_of_ne' fun e =>
   by linarith [f o (mul_inv_cancel₀ t.ne' ▸ s (e ▸ d) c)])
 have Q (q : ℚ) : P q q := by
  have m : P q.num q.num := by
   rcases q.num with k | k
   exacts [by simpa using N k, by simpa [Int.cast_negSucc] using r (N (k + 1))]
  rcases A q with ⟨a, j⟩; exact mul_right_cancel₀ (by positivity : (q.den : ℝ) ≠ 0)
   (f (s j (N _)) ((show (q.num : ℝ) = q * q.den by exact_mod_cast q.mul_den_eq_num.symm) ▸ m)) ▸ j
 rcases A x with ⟨a, m⟩; exact le_antisymm
  (le_of_not_gt fun h => let ⟨q, c, d⟩ := exists_rat_btwn h; (L c m (Q q)).not_gt d)
  (le_of_not_gt fun h => let ⟨q, c, d⟩ := exists_rat_btwn h; (L d (Q q) m).not_gt c) ▸ m
private lemma s3c2_7 {g} (G : s3c2_5 g) (N : g none = none) {p d w e} (D : d ≠ 0)
 (E : e ≠ 0) (P : g (some p) = some w) (Z : g (some (p + d)) = some (w + e)) : s3c2_Q g p d w e :=
 have m : some (p + d) ∈ s3c2_L p d := Or.inr ⟨1, by simp⟩; have n : w ≠ w + e := by simp [E]
 ⟨D, E, ⟨_, _, _, ⟨none, Or.inl rfl, N⟩, ⟨_, s3c2_1 p d, P⟩, ⟨_, m, Z⟩, by simp, by simp,
  by simpa⟩, by simpa using s3c2_N G (s3c2_g D) (Or.inl rfl) (s3c2_1 p d) m N P Z n⟩
private lemma s3c2_b {g} (G : s3c2_5 g) (N : g none = none) {p d q f u e v r}
 (H : s3c2_Q g p d u e) (F : f ≠ 0) (R : s3c2_R g (s3c2_L q f))
 (i : s3c2_L p d ∩ s3c2_L q f = {none, r}) (D : g r = none) (A : g (some q) = some v)
 (B : some v ∉ s3c2_L u e) : s3c2_Q g q f v e :=
 let ⟨_, c, s⟩ := G.1 _ (s3c2_g F); have V := A ▸ s _ (s3c2_1 q f)
 ⟨F, H.2.1, R, s3c2_p c H.2.1 (N ▸ s _ (Or.inl rfl)) V (Set.pair_eq_singleton none ▸ D ▸
  s3c2_P G N H.1 F (s3c2_g H.2.1) c H.2.2.1 R H.2.2.2 s (fun h => B (h ▸ V)) i) ▸ s⟩
private lemma s3c2_8 {g} (G : s3c2_5 g) (N : g none = none) {p q d u v e}
 (H : s3c2_Q g p d u e) (R : s3c2_R g (s3c2_L q d)) (Q : some q ∉ s3c2_L p d)
 (V : g (some q) = some v) (W : some v ∉ s3c2_L u e) : s3c2_Q g q d v e :=
 s3c2_b G N H H.1 R (r := none) (by
  ext (_ | z); · simp [s3c2_L]
  exact ⟨fun m => (Q ((s3c2_l H.1).2 (by rw [show q - p = z - p - (z - q) by abel, sub_mul,
   Complex.sub_im, (s3c2_l H.1).1 m.1, (s3c2_l H.1).1 m.2, sub_self]))).elim, by simp⟩) N V W
private lemma s3c2_9 {g} (G : s3c2_5 g) (N : g none = none) {p d q e u f v k z w}
 (h : (d * star e).im ≠ 0) (i : (f * star k).im ≠ 0) (A : s3c2_Q g p d u f) (B : s3c2_Q g q e v k)
 (a : some z ∈ s3c2_L p d) (b : some z ∈ s3c2_L q e) (c : some w ∈ s3c2_L u f)
 (r : some w ∈ s3c2_L v k) : g (some z) = some w := by
 have j := s3c2_I i c r; have d := j.1 ▸ s3c2_P G N A.1 B.1 (s3c2_g A.2.1) (s3c2_g B.2.1)
  A.2.2.1 B.2.2.1 A.2.2.2 B.2.2.2 j.2 (s3c2_I h a b).1
 have m : some w ∈ ({none, g (some z)} : Set _) := d ▸ Or.inr rfl
 exact (by simpa using m : _ = _).symm
open Complex in
private lemma s3c2_y {g} (G : s3c2_5 g) (N : g none = none) {a b : ℝ} {c C p P d : ℂ}
 (A : a ≠ b) (J : c.im ≠ 0) (K : C.im ≠ 0) (f : d ≠ 0) (i : g (some ↑a) = some ↑a)
 (j : g (some ↑b) = some ↑b) (k : g (some c) = some C) (O : g (some p) = some P)
 (l : s3c2_F a b c p / ((b - a) * c.im) < 0) (n : s3c2_F a b C P / ((b - a) * C.im) < 0) :
 s3c2_R g (s3c2_L p d) := by
 have D := sub_ne_zero.2 A.symm
 have E {e : ℂ} : (star (e - a) * (e - b)).im = (b - a) * e.im := by simp; ring
 rcases s3c2_H (E ▸ mul_ne_zero D J) f (E.symm ▸ l.le) with ⟨u, q, r⟩
 have F {e : ℂ} (h : e.im ≠ 0) : ((e - a) * star ((b : ℂ) - a)).im ≠ 0 := by
  simp [← ofReal_sub, h, D]
 have U := s3c2_S G (F J) (F K) i j k _ r
 exact ⟨none, some P, _, ⟨none, Or.inl rfl, N⟩, ⟨_, s3c2_1 p d, O⟩, ⟨_, q, rfl⟩, by simp,
  fun h => by rcases h ▸ U with ⟨_, _, ⟨⟩⟩,
  fun h => by rcases h ▸ U with ⟨_, m, ⟨⟩⟩; change s3c2_F _ _ _ _ = 0 at m; simp [m] at n⟩
open Complex Set in
private lemma s3c2_J {g} (H : s3c2_5 g) (N : g none = none) (Z : g (some 0) = some 0)
 (O : g (some 1) = some 1) {M} (S : s3c2_r M) :
 ∃ c C : ℂ, c.im ≠ 0 ∧ C.im ≠ 0 ∧ some C ∉ M ∧ g (some c) = some C ∧ s3c2_Q g c 1 C 1 := by
 have o : (1 : ℂ) ≠ 0 := one_ne_zero; have H0 := s3c2_7 H N o o Z (by simpa using O)
 obtain ⟨s, F⟩ : ∃ s : ℝ, ∀ K, s3c2_r K →
   ∃ z C : ℂ, 0 < s * z.im ∧ C.im ≠ 0 ∧ some C ∉ M ∧ g (some z) = some C ∧ some C ∉ K := by
  by_contra no; have G (s : ℝ) : ∃ K, s3c2_r K ∧ ∀ z : ℂ, 0 < s * z.im →
    g (some z) ∈ s3c2_L 0 1 ∨ g (some z) ∈ M ∨ g (some z) ∈ K := by
   by_contra h; exact no ⟨s, fun K c => by
    by_contra k; refine h ⟨K, c, fun z p => ?_⟩; cases e : g (some z) with
    | none => exact .inl (Or.inl rfl)
    | some C => exact (Classical.em _).elim .inl fun a => .inr ((Classical.em _).elim .inl
   fun b => .inr (Classical.not_not.1 fun m =>
    k ⟨z, C, p, fun q => a (s3c2_h.2 (by simp [q])), b, e, m⟩))⟩
  rcases G 1 with ⟨K1, h1, k1⟩; rcases G (-1) with ⟨K2, h2, k2⟩
  rcases s3c_not_subset_finite_clines H 4 ![s3c2_L 0 1, M, K1, K2] (fun i => by
   fin_cases i; exacts [s3c2_g o, S, h1, h2]) with ⟨none | z, hp⟩
  · exact hp (mem_iUnion.2 ⟨0, N.symm ▸ Or.inl rfl⟩)
  have n (i) (m) := hp (mem_iUnion.2 ⟨i, m⟩); rcases lt_trichotomy z.im 0 with h | h | h
  exacts [(k2 z (by linarith)).elim (n 0) (Or.rec (n 1) (n 3)),
   n 0 (H0.2.2.2 _ (s3c2_h.2 (by simp [h]))), (k1 z (by linarith)).elim (n 0) (Or.rec (n 1) (n 2))]
 rcases F _ (s3c2_g (p := 0) o) with ⟨a, A, pa, T, ma, y, _⟩
 rcases F _ (s3c2_B (a := 0) (b := 1) (r := A) (by simp [T])) with ⟨b, B, pb, t, mb, x, nb⟩
 rcases (if h : s * a.im ≤ s * b.im then ⟨a, A, b, B, pa, h, ma, y, x, T, t, nb ∘ s3c2_w⟩
  else ⟨b, B, a, A, pb, le_of_not_ge h, mb, x, y, t, T, nb⟩ : ∃ c C d D : ℂ, 0 < s * c.im ∧
   s * c.im ≤ s * d.im ∧ some C ∉ M ∧ g (some c) = some C ∧ g (some d) = some D ∧ C.im ≠ 0 ∧
   D.im ≠ 0 ∧ some C ∉ s3c2_C 0 1 D) with ⟨c, C, d, D, P, L, W, X, Y, v, w, R⟩
 have Q := P.trans_le L; have J : d.im ≠ 0 := fun h => Q.ne' (by simp [h])
 have V : c.im ≠ 0 := fun h => P.ne' (by simp [h]); let k := c.im / d.im
 have E : k = s * c.im / (s * d.im) := (mul_div_mul_left _ _ fun h => P.ne' (by simp [h])).symm
 have j {z : ℂ} : (star (z - 0) * (z - 1)).im = z.im := by simp; ring
 rcases s3c2_H (a := 0) (b := 1) (r := d) (p := k * d) (j.symm ▸ J) o (by
  rw [j, show s3c2_F 0 1 d (k * d) =
   k * (k - 1) * (d.re ^ 2 + d.im ^ 2) * d.im by simp [s3c2_F]; ring, mul_div_cancel_right₀ _ J]
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (E ▸ (div_pos P Q).le)
   (by simpa [← E] using (div_le_one Q).2 L)) (by positivity)) with ⟨u, f, l⟩
 have U := s3c2_S H (by simp [J]) (by simp [w]) Z O Y _ l
 exact ⟨c, C, V, v, W, X, s3c2_8 H N H0 ⟨none, some C, g (some u), ⟨none, Or.inl rfl, N⟩,
  ⟨_, s3c2_1 c 1, X⟩, ⟨_, s3c2_h.2 ((s3c2_h.1 f).trans (by simp [k, div_mul_cancel₀ _ J])), rfl⟩,
  by simp, fun h => by rcases h ▸ U with ⟨_, _, ⟨⟩⟩, fun h => R (h ▸ U)⟩
  (fun h => V (by rw [s3c2_h.1 h, zero_im])) X fun h => v (by rw [s3c2_h.1 h, zero_im])⟩
open Complex in
private lemma s3c2_W {g} (M : s3c2_5 g) (N : g none = none) (L : g (some 0) = some 0)
 (g1 : g (some 1) = some 1) : g = id ∨ g = Option.map (starRingEnd ℂ) := by
 have o : (1 : ℂ) ≠ 0 := one_ne_zero; have H0 := s3c2_7 M N o o L (by simpa using g1)
 rcases s3c2_J M N L g1 (s3c2_g (p := 0) o) with ⟨c, C, S, Z, _, gc, H1⟩
 rcases s3c2_J M N L g1 (s3c2_g (p := C) o) with ⟨d, D, di, Di, nM, gd, Hd⟩
 have c0 : c ≠ 0 := fun h => S (by simp [h]); have C0 : C ≠ 0 := fun h => Z (by simp [h])
 have V0 := s3c2_7 M N c0 C0 L (by simpa using gc)
 let G (x y X Y : ℝ) := g (some (x + y * c)) = some (X + Y * C); let P (x X) := G x 0 X 0
 have s : P 0 0 := by simpa [P, G] using L
 have r : P 1 1 := by simpa [P, G] using g1
 have p1 : G 0 1 0 1 := by simpa [G] using gc
 have h0 : s3c2_Q g ((0 : ℝ) * c) 1 ((0 : ℝ) * C) 1 := by simpa using H0
 have h1 : s3c2_Q g ((1 : ℝ) * c) 1 ((1 : ℝ) * C) 1 := by simpa using H1
 let b := d.im / c.im; let B := D.im / C.im
 have b0 : b ≠ 0 := div_ne_zero di S; have B0 : B ≠ 0 := div_ne_zero Di Z
 have b1 : 1 ≠ b := fun h => nM (gd ▸ H1.2.2.2 _ (s3c2_h.2 ((div_eq_one_iff_eq S).1 h.symm)))
 have B1 : 1 ≠ B := fun h => nM (s3c2_h.2 ((div_eq_one_iff_eq Z).1 h.symm))
 have hl {p q : ℂ} (h : p.im = q.im) : s3c2_L p 1 = s3c2_L q 1 :=
  Set.ext fun | none => by simp [s3c2_L] | some _ => by simp [s3c2_h, h]
 have eb := hl (p := d) (q := b * c) (by simp [b, div_mul_cancel₀ _ S])
 have Hb : s3c2_Q g (b * c) 1 (B * C) 1 := ⟨o, o, eb ▸ Hd.2.2.1, fun _ m =>
  hl (p := D) (q := B * C) (by simp [B, div_mul_cancel₀ _ Z]) ▸ Hd.2.2.2 _ (eb.symm ▸ m)⟩
 have vc : (c * star 1).im ≠ 0 := by simp [S]
 have vC : (C * star 1).im ≠ 0 := by simp [Z]
 have pb : G 0 b 0 B := s3c2_9 M N vc vC V0 Hb (Or.inr ⟨b, by simp⟩) (s3c2_h.2 (by simp))
  (Or.inr ⟨B, by simp⟩) (s3c2_h.2 (by simp))
 clear_value b B
 have z4 {a u v w : ℝ} (h : a ^ 2 + u ^ 2 + v ^ 2 + w ^ 2 = 0) :
   (a = 0 ∧ u = 0) ∧ v = 0 ∧ w = 0 := by
  have := sq_nonneg a; have := sq_nonneg u; have := sq_nonneg v; have := sq_nonneg w
  exact ⟨⟨by nlinarith, by nlinarith⟩, by nlinarith, by nlinarith⟩
 have E {p q u v} (H : s3c2_Q g p q u v) (t T : ℝ) {a f i j A F I J x y X Y : ℝ}
   (B : ((i + j * c - (a + f * c)) * star q).im ≠ 0)
   (D : ((I + J * C - (A + F * C)) * star v).im ≠ 0) (r1 : G a f A F) (r2 : G i j I J)
   (L : some (x + y * c) ∈ s3c2_L p q) (P : some (X + Y * C) ∈ s3c2_L u v)
   (e : (x - (a + t * (i - a))) ^ 2 + (y - (f + t * (j - f))) ^ 2 + (X - (A + T * (I - A))) ^ 2 +
    (Y - (F + T * (J - F))) ^ 2 = 0) : G x y X Y :=
  let ⟨⟨Q, R⟩, V, W⟩ := z4 e; s3c2_9 M N B D
   (s3c2_7 M N (fun h => B (by simp [h])) (fun h => D (by simp [h])) r1 (by simpa using r2)) H
   (Or.inr ⟨t, congrArg some (by rw [sub_eq_zero.1 Q, sub_eq_zero.1 R]; push_cast; ring)⟩) L
   (Or.inr ⟨T, congrArg some (by rw [sub_eq_zero.1 V, sub_eq_zero.1 W]; push_cast; ring)⟩) P
 have O {k K x X : ℝ} (H : s3c2_Q g (k * c) 1 (K * C) 1) (t T) {a f i j A F I J} (u : j ≠ f)
   (U : J ≠ F) (r1 : G a f A F) (r2 : G i j I J) (e) : G x k X K :=
  E H t T (by simp [← sub_mul, sub_ne_zero.2 u, S]) (by simp [← sub_mul, sub_ne_zero.2 U, Z])
   r1 r2 (s3c2_h.2 (by simp)) (s3c2_h.2 (by simp)) e
 have dv {e : ℂ} {a f i j : ℝ} (ei : e.im ≠ 0) (u : i ≠ a) :
   ((i + j * e - (a + f * e)) * star e).im ≠ 0 := by
  rw [show ((_ - _) * star e).im = (a - i) * e.im by simp; ring]; simp [sub_eq_zero, u.symm, ei]
 have Q {k K y Y : ℝ} (V : s3c2_Q g k c K C) (t T) {a f i j A F I J} (u : i ≠ a) (U : I ≠ A)
   (r1 : G a f A F) (r2 : G i j I J) (e) : G k y K Y :=
  E V t T (dv S u) (dv Z U) r1 r2 (Or.inr ⟨y, rfl⟩) (Or.inr ⟨Y, rfl⟩) e
 have W {x y X Y} (a : P x X) (k : P y Y) : P (x - y) (X - Y) := by
  have := sub_ne_zero.2 b1.symm; have := sub_ne_zero.2 B1.symm
  exact O h0 (b / (b - 1)) (B / (B - 1)) b1 B1 pb (O h1 b⁻¹ B⁻¹ b0 B0 a
   (O Hb b B one_ne_zero one_ne_zero k p1 (x := (1 - b) * y) (X := (1 - B) * Y) (by ring))
   (x := (1 - b⁻¹) * (x - y)) (X := (1 - B⁻¹) * (X - Y)) (by field_simp; ring))
   (by field_simp; ring)
 have ng {x X} (h : P x X) : P (-x) (-X) := by simpa using W s h
 have l {x y X Y} (h : P x X) (k : P y Y) : P (x + y) (X + Y) := by simpa using W h (ng k)
 have q2 : P 2 2 := by simpa [one_add_one_eq_two] using l r r
 have i1 {e : ℂ} (ei : e.im ≠ 0) : s3c2_F (0 : ℝ) (2 : ℝ) e (1 : ℝ) / ((2 - 0) * e.im) < 0 := by
  rw [show s3c2_F (0 : ℝ) (2 : ℝ) e (1 : ℝ) = -((2 - 0) * e.im) by simp [s3c2_F]; ring, neg_div,
   div_self (by simp [ei])]; norm_num
 have V1 := s3c2_8 M N V0 (s3c2_y M N (by norm_num) S Z c0 (by simpa using L)
   (by simpa [P, G] using q2) gc (by simpa using g1) (i1 S) (i1 Z))
  (fun h => S (by simpa using (s3c2_l c0).1 h)) g1 (fun h => Z (by simpa using (s3c2_l C0).1 h))
 have u1 : G 1 1 1 1 := by
  simpa [G] using s3c2_9 M N vc vC V1 h1 (Or.inr ⟨1, by simp⟩) (s3c2_h.2 (by simp))
   (Or.inr ⟨1, by simp⟩) (s3c2_h.2 (by simp))
 have p2 : G 0 2 0 2 := Q (by simpa using V0) 2 2 (by norm_num) (by norm_num) q2 u1 (by ring)
 have x1 {x X} (h : P x X) : G x 1 X 1 :=
  O h1 2⁻¹ 2⁻¹ two_ne_zero two_ne_zero (l h h) p2 (by ring)
 have Vx {x X} (h : P x X) : s3c2_Q g x c X C :=
  s3c2_7 M N c0 C0 (by simpa [P, G] using h) (by simpa [G] using x1 h)
 have x2 {x X} (h : P x X) : G x 2 X 2 :=
  Q (Vx h) 2 2 (by norm_num) (by norm_num) (W h q2) (x1 (W h r)) (by ring)
 have Hy {y Y} (h : P y Y) : s3c2_Q g (y * c) 1 (Y * C) 1 :=
  have A {k} (B : P k k) : G k y k Y := Q (Vx B) (2 - y) (2 - Y) (by linarith) (by linarith)
   (x2 (W (l q2 B) h)) (x1 (W (l r B) h)) (by ring)
  s3c2_7 M N o o (by simpa [G] using A s) (by simpa [G, add_comm] using A r)
 have pf {x a u} (h : P x a) (k : P x u) : a = u := by
  simpa [P, G] using Option.some.inj (h.symm.trans k)
 have mn {x y X Y} (a : P x X) (k : P y Y) (n : Y ≠ 0) : P (x * y) (X * Y) :=
  have u : P (2 * y) (2 * Y) := by simpa [two_mul] using l k k
  O h0 (-1) (-1) (fun h : 2 * y = y => n (pf ((by linarith : y = 0) ▸ k) s))
   (fun _ : 2 * Y = Y => n (by linarith))
   (O (Hy k) y Y one_ne_zero one_ne_zero s (x1 a) (x := x * y) (X := X * Y) (by ring))
   (O (Hy u) y Y two_ne_zero two_ne_zero s (x2 a) (x := x * y) (X := X * Y) (by ring)) (by ring)
 have co := s3c2_V P s r pf l ng (fun {_ _ _ Y} A B => if h : Y = 0 then
   by simpa [h, mul_add] using W (mn A (l B r) (by simp [h])) A else mn A B h)
  fun {x} C => by
   have D : x ≠ 0 := fun h => C 0 (h ▸ s); let u := x - 1
   have E : g (some ↑u) = none := by
    cases e : g (some ↑u) with | none => rfl | some w =>
    have : w.re = w := ext rfl (by rw [ofReal_im, s3c2_h.1 (e ▸ H0.2.2.2 _ (s3c2_h.2 (by simp))),
     zero_im])
    exact (C _ ((by simp [u] : u + 1 = x) ▸ l (show P u w.re by simpa [P, G, this] using e) r)).elim
   have F : u ≠ 0 := fun h => by simp [h, L] at E
   have H : (u : ℂ) - c ≠ 0 := fun h => S (by simpa using congrArg im (sub_eq_zero.1 h).symm)
   have J {e : ℂ} (ei : e.im ≠ 0) : s3c2_F (-1 : ℝ) (1 : ℝ) (2 * e) e / ((1 - -1) * (2 * e).im) <
     0 := by
    rw [show s3c2_F (-1 : ℝ) (1 : ℝ) (2 * e) e = -(4 * (e.re ^ 2 + e.im ^ 2) + 2) * e.im by
     simp [s3c2_F]; ring, show (1 - -1) * (2 * e).im = 4 * e.im by simp; ring,
     mul_div_mul_right _ _ ei]; nlinarith [sq_nonneg e.re, sq_nonneg e.im]
   have := ofReal_ne_zero.2 F
   have r1 : G 1 (1 - u⁻¹) 1 1 := s3c2_9 M N (by simp [sub_mul, mul_conj, F, S]) (by simp [Z])
    (s3c2_b M N H0 H (s3c2_y M N (by norm_num) (by simp [S]) (by simp [Z]) H
      (by simpa [P, G] using ng r) (by simpa using g1) (by simpa [G] using p2) gc (J S) (J Z))
     (s3c2_I (by simp [S]) ((s3c2_h (p := 0)).2 (by simp)) (s3c2_2 c u)).1 E gc
     fun h => Z (by rw [s3c2_h.1 h, zero_im])) (Vx r)
    (Or.inr ⟨u⁻¹, congrArg some (by push_cast; field_simp; ring)⟩)
    (Or.inr ⟨1 - u⁻¹, by simp⟩) (s3c2_h.2 (by simp)) (Or.inr ⟨1, by simp⟩)
   exact O h0 x⁻¹ 0 (fun h => D (by dsimp [u] at F h ⊢; field_simp at h; linarith))
    two_ne_zero (Q (Vx s) (-1) (-1) (by norm_num) (by norm_num) r1 (x2 q2) (y := -2 * u⁻¹)
     (Y := 0) (by ring)) (x2 r) (by dsimp [u] at F ⊢; field_simp; ring)
 let w := (C - c.re) / c.im; have A : w.im ≠ 0 := by simp [w, div_eq_mul_inv, ← ofReal_inv, S, Z]
 have B (z : ℂ) : g (some z) = some (z.re + z.im * w) := by
  let u := z.re - c.re * (z.im / c.im)
  have h : G u (z.im / c.im) u (z.im / c.im) := s3c2_9 M N vc vC (Vx (co u)) (Hy (co (z.im / c.im)))
   (Or.inr ⟨_, rfl⟩) (s3c2_h.2 (by simp)) (Or.inr ⟨_, rfl⟩) (s3c2_h.2 (by simp))
  dsimp only [G] at h; rw [show u + ↑(z.im / c.im) * c = z from ext (by simp [u]; ring)
   (by simp [div_mul_cancel₀ _ S])] at h; have := ofReal_ne_zero.2 S
  exact h.trans (congrArg some (by dsimp [u, w]; push_cast; field_simp; ring))
 have D (x y : ℝ) (h : x ^ 2 + y ^ 2 = 1) : some ⟨x, y⟩ ∈ some '' Metric.sphere (0 : ℂ) 1 :=
  ⟨_, mem_sphere_zero_iff_norm.2 (by nlinarith [s3c2_n ⟨x, y⟩, norm_nonneg (⟨x, y⟩ : ℂ)]), rfl⟩
 rcases M.1 _ (.inr ⟨0, 1, zero_lt_one, rfl⟩) with ⟨_, ⟨a, q, E, rfl⟩ | ⟨q, R, _, rfl⟩, X⟩
 · have F (x y) (h : x ^ 2 + y ^ 2 = 1) :
     a.re * (y * w.im - q.im) + a.im * (x + y * w.re - q.re) = 0 := by
    rcases (B ⟨x, y⟩ ▸ X _ (D x y h)).resolve_left (by simp) with ⟨_, p, ⟨⟩⟩
    change (_ : ℝ) = 0 at p; simpa using p
   have H : a.im = 0 := by linarith [F 1 0 (by norm_num), F (-1) 0 (by norm_num)]
   have J := F 1 0 (by norm_num); have K := F 0 1 (by norm_num); rw [H] at J K
   exact (E (ext (by rw [zero_re]; exact mul_right_cancel₀ A (by linarith)) (by simp [H]))).elim
 · have L (x y) (h : x ^ 2 + y ^ 2 = 1) :
     (x + y * w.re - q.re) ^ 2 + (y * w.im - q.im) ^ 2 = R ^ 2 := by
    rcases B ⟨x, y⟩ ▸ X _ (D x y h) with ⟨_, m, ⟨⟩⟩; rw [← mem_sphere_iff_norm.1 m, s3c2_n]; simp
   have O := L 1 0 (by norm_num); have P : q.re = 0 := by linarith [O, L (-1) 0 (by norm_num)]
   have Q := L 0 1 (by norm_num); have T := L 0 (-1) (by norm_num)
   have U := L (3 / 5) (4 / 5) (by norm_num); rw [P] at O Q T U
   have : q.im = 0 := mul_right_cancel₀ A (by linarith); rw [this] at O Q U
   have V : w.re = 0 := by linarith
   have W (j : ℂ → ℂ) (e : ∀ z : ℂ, ↑z.re + ↑z.im * w = j z) : g = Option.map j :=
    funext fun | none => N | some z => by simp [B, e]
   exact (sq_eq_one_iff.1 (by nlinarith : w.im ^ 2 = 1)).imp
    (fun h => by simpa using W id fun z => by simp [show w = I from ext V h, re_add_im])
    fun h => W _ fun z => ext (by simp [V]) (by simp [h])
open Finset in
private lemma s3c2_x {T} {s : Finset T} (h : 3 ≤ s.card) :
 ∃ a b c, a ∈ s ∧ b ∈ s ∧ c ∈ s ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
 classical
 rcases card_pos.1 (by omega : 0 < s.card) with ⟨a, m⟩
 obtain ⟨b, u, c, v, w⟩ := one_lt_card.1 (by rw [card_erase_of_mem m]; omega : 1 < (s.erase a).card)
 simp only [mem_erase] at u v; exact ⟨a, b, c, m, u.2, v.2, u.1.symm, v.1.symm, w⟩
open Set in
private lemma s3c2_Y {f : Sph 2 → Sph 2} (H : IsWeaklyCirclePreserving 2 2 f)
 (S : ∃ s : Finset (Sph 2), 6 ≤ s.card ∧ (s : Set (Sph 2)) ⊆ range f)
 (M : ∀ C, IsRoundSphere 2 2 C → ∃ u v : Sph 2, u ∈ range f ∧ v ∈ range f ∧ u ≠ v ∧
  (u : Euc 3) ∉ C ∧ (v : Euc 3) ∉ C) : IsMobius 2 f := by
 classical
 let g (p) := s3c2_q (f (s3c2_q.symm p)); have F (x) : g (s3c2_q x) = s3c2_q (f x) := by simp [g]
 have G : s3c2_5 g := ⟨fun K c => by
  rcases H _ ((s3c2_k K).1 c) with ⟨_, ⟨P, d, rfl, n⟩, s⟩
  let C : Set (Euc 3) := (P : Set _) ∩ Sph 2
  exact ⟨s3c2_u ⁻¹' C, (s3c2_k _).2 ((show s3c2_u '' _ = C from image_preimage_eq_iff.2
   fun x m => ⟨s3c2_q ⟨x, m.2⟩, by simp [s3c2_u]⟩).symm ▸ ⟨P, d, rfl, n⟩),
   fun p m => by simpa [g, s3c2_u, C] using s _ ⟨p, m, rfl⟩⟩,
  let ⟨s, D, r⟩ := S; ⟨s.image s3c2_q, by rwa [Finset.card_image_of_injective _ s3c2_q.injective],
   fun _ h => let ⟨_, y, e⟩ := Finset.mem_image.1 h; let ⟨x, k⟩ := r y; ⟨_, e ▸ k ▸ F x⟩⟩,
  fun L c => let ⟨_, _, ⟨x, a⟩, ⟨y, b⟩, n, p, q⟩ := M _ ((s3c2_k L).1 c)
   ⟨_, _, ⟨s3c2_q x, rfl⟩, ⟨s3c2_q y, rfl⟩,
    fun h => n (by rw [F, F, a, b] at h; exact s3c2_q.injective h),
    fun h => p (a ▸ ⟨_, F x ▸ h, by simp [s3c2_u]⟩),
    fun h => q (b ▸ ⟨_, F y ▸ h, by simp [s3c2_u]⟩)⟩⟩
 rcases G.2.1 with ⟨s, D, r⟩
 rcases s3c2_x (by omega : 3 ≤ s.card) with ⟨_, _, _, a, b, c, i, j, l⟩
 rcases r a, r b, r c with ⟨⟨p, rfl⟩, ⟨q, rfl⟩, ⟨w, rfl⟩⟩
 rcases s3c2_T (mt (congrArg g) i) (mt (congrArg g) j) (mt (congrArg g) l) with ⟨u, U, u1, o, t⟩
 rcases s3c2_v U with ⟨x, J, A, _⟩; rcases s3c2_T i j l with ⟨v, V, z, B, E⟩
 rcases s3c2_v V with ⟨_, W, R, _⟩
 have K : s3c2_M (v ∘ g ∘ x) := (s3c2_W (s3c2_6 V J G) (by simp [← u1, A p, z])
  (by simp [← o, A q, B]) (by simp [← t, A w, E])).elim
  (fun e => by rw [e]; exact isMobius_congr (isMobius_id 2) fun _ => by simp [s3c2_j]) fun e => by
   rw [e, s3c2_M, s3c2_t]
   exact isMobius_stereo_linIso (s3c2_e.symm.trans (Complex.conjLIE.trans s3c2_e))
 exact isMobius_congr (s3c2_c W (s3c2_c K U)) fun _ => by simp [s3c2_j, g, A _, R _]
open Submodule AffineSubspace in
private lemma s3c2_Z {N} {P Q : AffineSubspace ℝ (Euc (N + 1))}
 (h : Module.finrank ℝ P.direction = 2) (n : ¬ P ≤ Q) {x y z} (a : x ∈ (P : Set _) ∩ Sph N ∧ x ∈ Q)
 (b : y ∈ (P : Set _) ∩ Sph N ∧ y ∈ Q) (c : z ∈ (P : Set _) ∩ Sph N ∧ z ∈ Q) :
 x = y ∨ x = z ∨ y = z :=
 have m {u} (k : u ∈ (P : Set _) ∩ Sph N ∧ u ∈ Q) : u ∈ ((P ⊓ Q : _) : Set _) ∩ Sph N :=
  ⟨⟨k.1.1, k.2⟩, k.1.2⟩
 finrank_le_one_inter_sph_subsingleton (P := P ⊓ Q) (by
  have := finrank_lt_finrank_of_lt (lt_of_le_of_ne
   (direction_le inf_le_left) fun e => n (ext_of_direction_eq e ⟨x, (m a).1, a.1.1⟩ ▸ inf_le_right))
  omega) (m a) (m b) (m c)
open Submodule AffineSubspace Finset Module in
private lemma s3c2_z {N} {f : Sph 2 → Sph N} (o : IsWeaklyCirclePreserving 2 N f)
 {p q r : Sph N} (J : p ≠ q) (K : p ≠ r) (L : q ≠ r) (r0 : p ∈ Set.range f)
 (r1 : q ∈ Set.range f) (r2 : r ∈ Set.range f)
 (no : ∀ C, IsRoundSphere N 2 C → ∃ u : Sph N, u ∈ Set.range f ∧ (u : Euc (N + 1)) ∉ C) :
 ∃ S, IsRoundSphere N 3 S ∧ ∀ x, (f x : Euc (N + 1)) ∈ S := by
 classical
 have O {T : Type} [DecidableEq T] (a b c : T) : ({a, b, c} : Finset T).card ≤ 3 :=
  by have := card_insert_le a {b, c}; have := card_insert_le b {c}; simp at *; omega
 let U : Euc (N + 1) := p; let V : Euc (N + 1) := q; let W : Euc (N + 1) := r
 have av {S : Set (Euc (N + 1))} {x} (h : x ∈ S) := subset_affineSpan ℝ S h
 let A := affineSpan ℝ ({U, V, W} : Set _); have Z : U ≠ V := Subtype.val_injective.ne J
 have E : U ∈ A := av (by simp); have F : V ∈ A := av (by simp)
 have H : W ∈ A := av (by simp)
 have f2 : finrank ℝ A.direction = 2 := by
  by_contra h; have : finrank ℝ A.direction ≤ 2 := finrank_triple_direction_le U V W
  rcases finrank_le_one_inter_sph_subsingleton (P := A) (by omega) ⟨E, p.2⟩ ⟨F, q.2⟩
   ⟨H, r.2⟩ with e | e | e <;> exact absurd (Subtype.ext e) (by tauto)
 rcases no _ (isRoundSphere_of_mem_pair A f2 E F p.2 q.2 Z) with ⟨p3, r3, h3⟩
 let X : Euc (N + 1) := p3; have Y : X ∉ A := fun h => h3 ⟨h, p3.2⟩
 let D : Set _ := {U, V, W, X}; let B := affineSpan ℝ D
 have I : X ∈ B := av (by simp [D])
 have M : A ≤ B := affineSpan_mono ℝ fun _ h => by simp [D] at h ⊢; tauto
 let t : Finset _ := {V -ᵥ U, W -ᵥ U, X -ᵥ U}
 have f3 : finrank ℝ B.direction = 3 := le_antisymm (((finrank_mono (by
  rw [direction_affineSpan, vectorSpan_def, span_le]; rintro _ ⟨a, A, b, B, rfl⟩
  have C {w} (h : w ∈ D) : w -ᵥ U ∈ span ℝ (t : Set _) := by
   rcases h with rfl | rfl | rfl | rfl; · simp
   all_goals exact subset_span (by simp [t])
  change a -ᵥ b ∈ _; rw [← vsub_sub_vsub_cancel_right a b U]
  exact sub_mem (C A) (C B))).trans (finrank_span_le_card _)).trans
  (by rw [show (t : Set _).toFinset = t from Finset.ext fun _ =>
       ⟨Set.mem_toFinset.1, Set.mem_toFinset.2⟩]; exact O _ _ _))
  (by
  have := finrank_lt_finrank_of_lt (lt_of_le_of_ne (direction_le M)
   fun e => Y (ext_of_direction_eq e ⟨_, E, M E⟩ ▸ I)); omega)
 refine ⟨_, isRoundSphere_of_mem_pair B f3 (M E) (M F) p.2 q.2 Z, fun x => ⟨?_, (f x).2⟩⟩
 by_contra hx
 let l (y : Sph N) : Fin 5 := if y = p then 0 else if y = q then 1 else if (y : Euc _) ∈ A
  then 2 else if (y : Euc _) ∈ B then 3 else 4
 have R {y : Sph N} (a : (y : Euc _) ∉ A) : y ≠ p ∧ y ≠ q :=
  ⟨fun e => a (e ▸ E), fun e => a (e ▸ F)⟩
 have c3 {y : Sph N} (a : (y : Euc _) ∉ A) (b : (y : Euc _) ∈ B) : l y = 3 := by
  simp [l, (R a).1, (R a).2, a, b]
 have c4 {y : Sph N} (a : (y : Euc _) ∉ B) : l y = 4 := by
  have h : (y : Euc _) ∉ A := fun k => a (M k); simp [l, (R h).1, (R h).2, h, a]
 rcases r0, r1, r2, r3 with ⟨⟨a, rfl⟩, ⟨b, rfl⟩, ⟨d, rfl⟩, ⟨e, rfl⟩⟩
 rcases no_five_coloring_twoSphere 5 le_rfl (l ∘ f) (fun i => by fin_cases i; exacts [
  ⟨a, by simp [l]⟩, ⟨b, by simp [l, J.symm]⟩,
  ⟨d, by dsimp [l]; rw [if_neg K.symm, if_neg L.symm, if_pos H]⟩,
  ⟨e, c3 Y I⟩, ⟨x, c4 hx⟩]) with ⟨C, h, s, hs, g⟩
 rcases o C h with ⟨_, ⟨P, fP, rfl, _⟩, G⟩
 have kl (Q k) (J : ¬ P ≤ Q)
   (K : ∀ z : Sph 2, (z : Euc 3) ∈ C → (f z : Euc _) ∉ Q → l (f z) = k) : False := by
  rcases s3c2_x (s := s.erase k) (by have := pred_card_le_card_erase (s := s) (a := k); omega) with
   ⟨_, _, _, a, b, d, i, j, w⟩
  have A {u} (m : u ∈ s.erase k) :
   ∃ y : Sph N, ((y : Euc _) ∈ (P : Set _) ∩ Sph N ∧ (y : Euc _) ∈ Q) ∧ l y = u :=
   let ⟨z, n, v⟩ := g u (mem_of_mem_erase m)
   ⟨_, ⟨G z n, Classical.not_not.1 fun h => ne_of_mem_erase m (v.symm.trans (K z n h))⟩, v⟩
  rcases A a, A b, A d with ⟨⟨_, B, E⟩, ⟨_, C, F⟩, ⟨_, D, H⟩⟩
  rcases s3c2_Z fP J B C D with e | e | e
  · exact i (E ▸ F ▸ congrArg l (Subtype.ext e))
  · exact j (E ▸ H ▸ congrArg l (Subtype.ext e))
  · exact w (F ▸ H ▸ congrArg l (Subtype.ext e))
 exact if C : P ≤ A then absurd (hs.trans ((card_le_card fun i E => let ⟨z, H, F⟩ := g i E
  by rw [← F]; have := C (G z H).1; dsimp [l]; split_ifs <;> simp).trans (O 0 1 2)))
  (by omega) else if D : P ≤ B then kl A 3 C fun z H a => c3 a (D (G z H).1)
 else kl B 4 D fun _ _ => c4

/-- Global six-point theorem in arbitrary codimension: for `N >= 2`, every weakly
circle-preserving map `f : S^2 -> S^N` whose range has cardinality at least `6` and omits at
least two distinct points outside every round circle of `S^N` is a Mobius embedding. -/
theorem weakly_circle_preserving_six_point (N : ℕ) (hN : 2 ≤ N) (f : Sph 2 → Sph N)
    (hf : IsWeaklyCirclePreserving 2 N f)
    (h6 : ∃ s : Finset (Sph N), 6 ≤ s.card ∧ (s : Set (Sph N)) ⊆ Set.range f)
    (hmiss : ∀ C' : Set (EuclideanSpace ℝ (Fin (N + 1))), IsRoundSphere N 2 C' →
      ∃ u v : Sph N, u ∈ Set.range f ∧ v ∈ Set.range f ∧ u ≠ v ∧
        ((u : Sph N) : EuclideanSpace ℝ (Fin (N + 1))) ∉ C' ∧
        ((v : Sph N) : EuclideanSpace ℝ (Fin (N + 1))) ∉ C') :
    IsMobiusEmbedding 2 N f := by
 classical
 rcases h6 with ⟨s, i, r⟩
 rcases s3c2_x (by have := hN; omega : 3 ≤ s.card) with ⟨_, _, _, h0, h1, h2, a, b, c⟩
 rcases s3c2_z hf a b c (r h0) (r h1) (r h2)
  (fun C d => let ⟨u, _, m, _, _, n, _⟩ := hmiss C d; ⟨u, m, n⟩) with ⟨_, hS, V⟩
 rcases roundSphere_isometric_param (k := 2) hS with ⟨A, M, H, X⟩
 rcases isMobius_inv H with ⟨I, Y, L, R⟩; let W := LinearMap.range A.toLinearMap
 let B : Euc 3 ≃ₗᵢ[ℝ] W := .ofSurjective
  ⟨A.toLinearMap.codRestrict W fun x => ⟨x, rfl⟩, A.norm_map⟩ fun ⟨_, x, e⟩ => ⟨x, Subtype.ext e⟩
 let l (y) : Sph 2 := if h : (I y : Euc _) ∈ W then
  ⟨B.symm ⟨_, h⟩, by rw [mem_sph_iff, B.symm.norm_map]; exact sph_norm _⟩ else s3c2_q.symm none
 let g (x) := l (f x)
 have E (x) : f x = M (isoEmbedSph A (g x)) := let ⟨y, ⟨C, _⟩, D⟩ := X ▸ V x
  have h : (I (f x) : Euc _) ∈ W := ((congrArg I (Subtype.ext D.symm)).trans (L y)).symm ▸ C
  (R _).symm.trans (congrArg M (Subtype.ext (by
   simp only [isoEmbedSph, g, l, dif_pos h]; exact congrArg (·.1) (B.apply_symm_apply _))).symm)
 have t := s3c2_Y (fun C hC => by
  rcases hf C hC with ⟨C', d, F⟩; have Z := isMobius_maps_roundSphere Y d
  have J (x : Sph 2) (m : (x : Euc 3) ∈ C) : A (g x) ∈ sphImage I C' :=
   ⟨f x, F x m, congrArg (·.1) ((congrArg I (E x)).trans (L _))⟩
  by_cases K : sphImage I C' ⊆ Set.range A
  · exact ⟨_, isoEmbed_preimage_roundSphere A Z K, J⟩
  let T := (fun x : Sph 2 => (g x : Euc 3)) '' {x | (x : Euc 3) ∈ C}
  rcases exists_roundCircle_superset (n := 2) (by omega) (S := T)
   (by rintro _ ⟨x, _, rfl⟩; exact (g x).2) (Classical.not_not.1 fun B => by
    have O (u v) : ∃ w ∈ T, w ≠ u ∧ w ≠ v := by
     by_contra h; exact B ⟨u, v, v, fun w m => by have := fun p q => h ⟨w, m, p, q⟩; tauto⟩
    rcases O 0 0 with ⟨_, ⟨x, D, rfl⟩, _⟩; rcases O (g x) (g x) with ⟨_, ⟨y, E, rfl⟩, G, _⟩
    rcases O (g x) (g y), Z with ⟨⟨_, ⟨z, F, rfl⟩, H, L⟩, P, M, e, _⟩
    have q (u) (m) : (A (g u) ∈ (P : Set _) ∩ Sph N) ∧ A (g u) ∈ W.toAffineSubspace :=
     ⟨e ▸ J u m, _, rfl⟩
    rcases s3c2_Z M (fun h => K fun _ k => h (e ▸ k).1) (q x D) (q y E) (q z F) with o | o | o <;>
     exact absurd (A.injective o.symm) (by tauto))
   with ⟨Q, j, U⟩
  exact ⟨Q, j, fun x R => U ⟨x, R, rfl⟩⟩)
  ⟨s.image l, (Finset.card_image_iff.2 fun u B v C (h : l u = l v) => by
    rcases r B, r C with ⟨⟨x, rfl⟩, y, rfl⟩
    rw [E x, E y]; exact congrArg (M ∘ isoEmbedSph A) h).symm ▸ i,
   fun _ z => by
    rcases Finset.mem_image.1 z with ⟨_, y, e⟩; rcases r y with ⟨x, k⟩
    exact ⟨x, (congrArg l k).trans e⟩⟩
  fun Q j =>
  let ⟨_, _, ⟨x, a⟩, ⟨y, b⟩, n, D, F⟩ :=
   hmiss _ (isMobius_maps_roundSphere H (isoEmbed_roundSphere A j))
  ⟨_, _, ⟨x, rfl⟩, ⟨y, rfl⟩, fun h =>
   n (by rw [← a, ← b, E x, E y]; exact congrArg (M ∘ isoEmbedSph A) h),
   fun h => D (a ▸ ⟨_, ⟨_, h, rfl⟩, congrArg (·.1) (E x).symm⟩),
   fun h => F (b ▸ ⟨_, ⟨_, h, rfl⟩, congrArg (·.1) (E y).symm⟩)⟩
 rcases extend_isMobius A t with ⟨G, J, o⟩
 exact ⟨A, M ∘ G, isMobius_comp H J, fun x y h => by
  rw [show y = isoEmbedSph A x from Subtype.ext h, E x]; exact congrArg M (o x).symm⟩

/-- Five-point theorem in arbitrary codimension: for `N >= 2`, every weakly circle-preserving
map `f : S^2 -> S^N` whose range contains five distinct points with no four contained in a
single round circle of `S^N` is a Mobius embedding. -/
theorem weakly_circle_preserving_twoSphere (N : ℕ) (hN : 2 ≤ N) (f : Sph 2 → Sph N)
    (hf : IsWeaklyCirclePreserving 2 N f) (hgp : HasGeneralPositionRange 2 N f) :
    IsMobiusEmbedding 2 N f := by
 classical
 rcases hgp with ⟨p, g, r, E⟩
 have l {t : Finset (Fin 5)} (h : t.card ≤ 1) : ∃ i, ∀ j ≠ i, j ∉ t :=
  if e : t.Nonempty then let ⟨i, m⟩ := e; ⟨i, fun _ n k => n (Finset.card_le_one.1 h _ k _ m)⟩
  else ⟨0, fun _ _ k => e ⟨_, k⟩⟩
 obtain ⟨q, z, u⟩ : ∃ q ∈ Set.range f, ∀ i, q ≠ p i := by
  by_contra o
  let c (x) : Fin 5 := if f x = p 0 then 0 else if f x = p 1 then 1 else if f x = p 2 then 2
   else if f x = p 3 then 3 else 4
  have v (x) : p (c x) = f x := by
   obtain ⟨i, _⟩ : ∃ i, f x = p i := by by_contra h; exact o ⟨_, ⟨x, rfl⟩, fun i k => h ⟨i, k⟩⟩
   dsimp [c]; split_ifs with a b d e
   exacts [a.symm, b.symm, d.symm, e.symm, by fin_cases i <;> tauto]
  rcases no_five_coloring_twoSphere 5 le_rfl c
   (fun i => let ⟨x, e⟩ := r i; ⟨x, g ((v x).trans e)⟩) with ⟨C, hC, s, _, w⟩
  rcases hf C hC with ⟨C', d, y⟩
  rcases l (t := sᶜ) (by rw [Finset.card_compl, Fintype.card_fin]; omega) with ⟨i, F⟩
  exact E i ⟨C', d, fun j G => let ⟨x, A, e⟩ := w j (by simpa using F j G)
   e ▸ (v x).symm ▸ y x A⟩
 exact weakly_circle_preserving_six_point N hN f hf ⟨insert q (.image p .univ), by
   rw [Finset.card_insert_of_notMem (by simp [fun i => (u i).symm]),
    Finset.card_image_of_injective _ g, Finset.card_fin],
   fun _ h => (Finset.mem_insert.1 h).elim (· ▸ z) fun m =>
    let ⟨i, _, e⟩ := Finset.mem_image.1 m; e ▸ r i⟩ fun C' d => by
  let t : Finset (Fin 5) := Finset.univ.filter fun j => (p j : Euc _) ∉ C'
  rcases Finset.one_lt_card.1 (show 1 < t.card by
   by_contra h; rcases l (t := t) (by omega) with ⟨i, k⟩
   exact E i ⟨C', d, fun j e => by simpa [t] using k j e⟩) with ⟨i, a, j, b, B⟩
  exact ⟨_, _, r i, r j, g.ne B, (Finset.mem_filter.1 a).2, (Finset.mem_filter.1 b).2⟩

private noncomputable def eqEmbed (k : ℕ) : Euc (k + 1) →ₗᵢ[ℝ] Euc (k + 2) where
  toFun u := splitVec u 0
  map_add' u₁ u₂ := by simpa only [add_zero] using splitVec_add u₁ u₂ 0 0
  map_smul' s u := by simpa only [RingHom.id_apply, mul_zero] using splitVec_smul s u 0
  norm_map' u := by
    change ‖splitVec u 0‖ = ‖u‖
    have h : ‖splitVec u 0‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [norm_sq_splitVec, zero_pow two_ne_zero, add_zero]
    nlinarith only [h, norm_nonneg (splitVec u 0), norm_nonneg u]

private noncomputable def extendIsoWithUnit {k m : ℕ} (E : Euc (k + 1) →ₗᵢ[ℝ] Euc m)
    (v : Euc m) (hv : ‖v‖ = 1) (ho : ∀ u : Euc (k + 1), inner ℝ (E u) v = 0) :
    Euc (k + 2) →ₗᵢ[ℝ] Euc m where
  toFun x := E (headVec x) + x (Fin.last (k + 1)) • v
  map_add' x y := by
    have hh : headVec (x + y) = headVec x + headVec y := by ext i; rfl
    rw [hh, E.map_add, PiLp.add_apply, add_smul]; abel
  map_smul' s x := by
    have hh : headVec (s • x) = s • headVec x := by ext i; rfl
    rw [RingHom.id_apply, hh, E.map_smul, PiLp.smul_apply, smul_eq_mul, mul_smul, smul_add]
  norm_map' x := by
    change ‖E (headVec x) + x (Fin.last (k + 1)) • v‖ = ‖x‖
    have hsq : ‖E (headVec x) + x (Fin.last (k + 1)) • v‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [norm_add_sq_real, inner_smul_right, ho (headVec x), mul_zero, mul_zero, add_zero,
        E.norm_map, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hv, one_pow, mul_one]
      have hx := norm_sq_splitVec (headVec x) (x (Fin.last (k + 1)))
      rw [splitVec_head_last] at hx; exact hx.symm
    nlinarith only [hsq, norm_nonneg (E (headVec x) + x (Fin.last (k + 1)) • v), norm_nonneg x]

private lemma wcp_comp_isoEmbed {k n N : ℕ} {f : Sph n → Sph N}
    (hf : IsWeaklyCirclePreserving n N f) (A : Euc (k + 1) →ₗᵢ[ℝ] Euc (n + 1)) :
    IsWeaklyCirclePreserving k N (f ∘ isoEmbedSph A) := fun C hC => by
  obtain ⟨C', hC', hmap⟩ := hf (A '' C) (isoEmbed_roundSphere A hC)
  exact ⟨C', hC', fun x hx => hmap (isoEmbedSph A x) ⟨x, hx, rfl⟩⟩

private lemma wcp_comp_mobius_left {n N : ℕ} {f : Sph n → Sph N}
    (hf : IsWeaklyCirclePreserving n N f) {M : Sph n → Sph n} (hM : IsMobius n M) :
    IsWeaklyCirclePreserving n N (f ∘ M) := fun C hC => by
  obtain ⟨C', hC', hmap⟩ := hf (sphImage M C) (isMobius_maps_roundSphere hM hC)
  exact ⟨C', hC', fun x hx => hmap (M x) ⟨x, hx, rfl⟩⟩

private lemma wcp_comp_mobius_right {n N : ℕ} {f : Sph n → Sph N}
    (hf : IsWeaklyCirclePreserving n N f) {M : Sph N → Sph N} (hM : IsMobius N M) :
    IsWeaklyCirclePreserving n N (M ∘ f) := fun C hC => by
  obtain ⟨C', hC', hmap⟩ := hf C hC
  exact ⟨sphImage M C', isMobius_maps_roundSphere hM hC', fun x hx => ⟨f x, hmap x hx, rfl⟩⟩

private lemma gp_comp_mobius_left {n N : ℕ} {f : Sph n → Sph N}
    (hgp : HasGeneralPositionRange n N f) {M : Sph n → Sph n} (hM : IsMobius n M) :
    HasGeneralPositionRange n N (f ∘ M) := by
  rcases hgp with ⟨p, hinj, hrng, hno⟩
  refine ⟨p, hinj, fun i => ?_, hno⟩
  rcases hrng i with ⟨x, hx⟩; rcases (isMobius_bijective hM).2 x with ⟨y, rfl⟩; exact ⟨y, hx⟩

private lemma gp_comp_mobius_right {n N : ℕ} {f : Sph n → Sph N}
    (hgp : HasGeneralPositionRange n N f) {M : Sph N → Sph N} (hM : IsMobius N M) :
    HasGeneralPositionRange n N (M ∘ f) := by
  rcases hgp with ⟨p, hinj, hrng, hno⟩; obtain ⟨Mi, hMi, hL, _⟩ := isMobius_inv hM
  refine ⟨M ∘ p, (isMobius_bijective hM).1.comp hinj,
    fun i => let ⟨x, hx⟩ := hrng i; ⟨x, congr_arg M hx⟩, fun i ⟨T, hT, hall⟩ =>
    hno i ⟨sphImage Mi T, isMobius_maps_roundSphere hMi hT,
      fun j hji => ⟨M (p j), hall j hji, by rw [hL (p j)]⟩⟩⟩

private lemma isMobiusEmbedding_comp_left {n N : ℕ} {f : Sph n → Sph N}
    {M : Sph n → Sph n} (hM : IsMobius n M)
    (h : IsMobiusEmbedding n N (f ∘ M)) : IsMobiusEmbedding n N f := by
  rcases h with ⟨A, G, hG, hfg⟩; obtain ⟨Mi, hMi, _, hR⟩ := isMobius_inv hM
  obtain ⟨H, hH, hHe⟩ := extend_isMobius A hMi
  refine ⟨A, G ∘ H, isMobius_comp hG hH, fun x y hy => ?_⟩
  rw [show y = isoEmbedSph A x from Subtype.ext hy]
  change f x = G (H (isoEmbedSph A x)); rw [hHe x]
  have hfm := hfg (Mi x) (isoEmbedSph A (Mi x)) rfl
  dsimp only [Function.comp_apply] at hfm; rwa [hR x] at hfm

private lemma isMobiusEmbedding_comp_right {n N : ℕ} {f : Sph n → Sph N}
    {M : Sph N → Sph N} (hM : IsMobius N M)
    (h : IsMobiusEmbedding n N (M ∘ f)) : IsMobiusEmbedding n N f := by
  rcases h with ⟨A, G, hG, hfg⟩; obtain ⟨Mi, hMi, hL, _⟩ := isMobius_inv hM
  refine ⟨A, Mi ∘ G, isMobius_comp hMi hG, fun x y hy => ?_⟩
  have h1 := congr_arg Mi (hfg x y hy); dsimp only [Function.comp_apply] at h1 ⊢
  rwa [hL (f x)] at h1

private lemma isMobiusEmbedding_normalize {n N : ℕ} {f : Sph n → Sph N}
    (hf : IsMobiusEmbedding n N f) :
    ∃ (B : Euc (n + 1) →ₗᵢ[ℝ] Euc (N + 1)) (M : Sph N → Sph N),
      IsMobius N M ∧ ∀ x : Sph n, M (f x) = isoEmbedSph B x := by
  rcases hf with ⟨B, G, hG, hfg⟩; obtain ⟨M, hM, hL, _⟩ := isMobius_inv hG
  exact ⟨B, M, hM, fun x => by rw [hfg x (isoEmbedSph B x) rfl, hL]⟩

private lemma stdBasis_mem_sph {n : ℕ} (i : Fin (n + 1)) :
    EuclideanSpace.single i (1 : ℝ) ∈ Sph n := by
  rw [mem_sph_iff, PiLp.norm_single, norm_one]

private lemma neg_mem_sph {n : ℕ} {x : Euc (n + 1)} (hx : x ∈ Sph n) : -x ∈ Sph n := by
  rw [mem_sph_iff, norm_neg]; exact mem_sph_iff.mp hx

private lemma unit_smul_norm {m : ℕ} {v : Euc m} (hv : v ≠ 0) : ‖‖v‖⁻¹ • v‖ = 1 := by
  have hp := norm_pos_iff.mpr hv
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']

private lemma solve_smul {m : ℕ} {r : ℝ} {x y : Euc m} (hr : r ≠ 0) (h : r • x = y) :
    x = r⁻¹ • y := by
  have := congr_arg (r⁻¹ • ·) h; rwa [inv_smul_smul₀ hr] at this

private lemma orth_comb_mem_sph {n : ℕ} {u v : Euc (n + 1)} {a b : ℝ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (ho : inner ℝ u v = 0) (hab : a ^ 2 + b ^ 2 = 1) :
    a • u + b • v ∈ Sph n := by
  rw [mem_sph_iff]
  have hsq : ‖a • u + b • v‖ ^ 2 = 1 := by
    rw [norm_add_sq_real, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
      ho, mul_zero, mul_zero, mul_zero, add_zero, norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, hu, hv, one_pow, mul_one, mul_one, hab]
  nlinarith only [hsq, norm_nonneg (a • u + b • v)]

private lemma finrank_span_orth_pair {m : ℕ} {u v : Euc m}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (ho : inner ℝ u v = 0) :
    Module.finrank ℝ (Submodule.span ℝ ({u, v} : Set (Euc m))) = 2 := by
  have hli : LinearIndependent ℝ ![u, v] := by
    rw [Fintype.linearIndependent_iff]; intro α hα j; rw [Fin.sum_univ_two] at hα
    have h0 := congr_arg (inner ℝ u) hα; have h1 := congr_arg (inner ℝ v) hα
    have ho' : inner ℝ v u = 0 := by rw [real_inner_comm]; exact ho
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, inner_add_right, inner_smul_right,
      inner_zero_right, real_inner_self_eq_norm_sq, hu, hv, one_pow, mul_one, ho, ho',
      mul_zero, add_zero, zero_add] at h0 h1
    fin_cases j <;> assumption
  have hr : ({u, v} : Set (Euc m)) = Set.range ![u, v] := by
    ext y; simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  rw [hr, finrank_span_eq_card hli, Fintype.card_fin]

private lemma finrank_sup_le' {m : ℕ} (U V : Submodule ℝ (Euc m)) :
    Module.finrank ℝ (U ⊔ V : Submodule ℝ (Euc m)) ≤
      Module.finrank ℝ U + Module.finrank ℝ V := by
  have := Submodule.finrank_sup_add_finrank_inf_eq U V; omega

private lemma finrank_span_finset_le {m : ℕ} (S : Finset (Euc m)) :
    Module.finrank ℝ (Submodule.span ℝ (S : Set (Euc m))) ≤ S.card := by
  simpa only [Finset.toFinset_coe] using finrank_span_le_card (R := ℝ) (M := Euc m) (S : Set _)

private lemma finrank_span_singleton_le' {m : ℕ} (v : Euc m) :
    Module.finrank ℝ (Submodule.span ℝ ({v} : Set (Euc m))) ≤ 1 := by
  rw [show ({v} : Set (Euc m)) = (({v} : Finset (Euc m)) : Set (Euc m)) by simp]
  exact (finrank_span_finset_le _).trans (by rw [Finset.card_singleton])

private lemma finrank_span_pair_le {m : ℕ} (a b : Euc m) :
    Module.finrank ℝ (Submodule.span ℝ ({a, b} : Set (Euc m))) ≤ 2 := by
  rw [show ({a, b} : Set (Euc m)) = (({a, b} : Finset (Euc m)) : Set (Euc m)) by simp]
  exact (finrank_span_finset_le _).trans Finset.card_le_two

private lemma orth_triple_linIndep {m : ℕ} {v₀ v₁ v₂ : Euc m}
    (h0 : ‖v₀‖ = 1) (h1 : ‖v₁‖ = 1) (h2 : ‖v₂‖ = 1)
    (h01 : inner ℝ v₀ v₁ = 0) (h02 : inner ℝ v₀ v₂ = 0) (h12 : inner ℝ v₁ v₂ = 0) :
    LinearIndependent ℝ ![v₀, v₁, v₂] := by
  rw [Fintype.linearIndependent_iff]; intro α hα j; rw [Fin.sum_univ_three] at hα
  have h10 : inner ℝ v₁ v₀ = 0 := by rw [real_inner_comm]; exact h01
  have h20 : inner ℝ v₂ v₀ = 0 := by rw [real_inner_comm]; exact h02
  have h21 : inner ℝ v₂ v₁ = 0 := by rw [real_inner_comm]; exact h12
  have e0 := congr_arg (inner ℝ v₀) hα; have e1 := congr_arg (inner ℝ v₁) hα
  have e2 := congr_arg (inner ℝ v₂) hα
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, inner_add_right,
    inner_smul_right, inner_zero_right, real_inner_self_eq_norm_sq, h0, h1, h2, one_pow, mul_one,
    h01, h02, h12, h10, h20, h21, mul_zero, add_zero, zero_add] at e0 e1 e2
  fin_cases j <;> assumption

private lemma exists_roundCircle_of_subspace {n : ℕ} (hn : 1 ≤ n)
    (P : AffineSubspace ℝ (Euc (n + 1))) (hd : Module.finrank ℝ P.direction ≤ 2)
    {x y : Euc (n + 1)} (hxP : x ∈ P) (hxS : x ∈ Sph n)
    (hyP : y ∈ P) (hyS : y ∈ Sph n) (hxy : x ≠ y) :
    ∃ C : Set (Euc (n + 1)), IsRoundSphere n 2 C ∧ (P : Set (Euc (n + 1))) ∩ Sph n ⊆ C := by
  obtain ⟨Q, hPQ, hfQ⟩ := exists_affineSubspace_of_le P (d := 2) ⟨x, hxP⟩ hd (by omega)
  exact ⟨_, isRoundSphere_of_mem_pair Q hfQ (hPQ hxP) (hPQ hyP) hxS hyS hxy,
    fun z hz => ⟨hPQ hz.1, hz.2⟩⟩

private lemma midpoint_neg_mem {m : ℕ} {P : AffineSubspace ℝ (Euc m)} {v : Euc m}
    (h1 : v ∈ P) (h2 : -v ∈ P) : (0 : Euc m) ∈ P := by
  have hlm := AffineMap.lineMap_mem (1 / 2 : ℝ) h1 h2
  rw [AffineMap.lineMap_apply_module'] at hlm
  convert hlm using 1; ext i
  simp only [PiLp.zero_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.neg_apply,
    smul_eq_mul]
  ring

private lemma mem_dir_of_anti {m : ℕ} {P : AffineSubspace ℝ (Euc m)} {d x : Euc m}
    (hd : d ∈ P) (hnd : -d ∈ P) (hx : x ∈ P) : x ∈ P.direction := by
  simpa only [vsub_eq_sub, sub_zero] using
    AffineSubspace.vsub_mem_direction hx (midpoint_neg_mem hd hnd)

private lemma not_li3_of_dir2 {m : ℕ} {P : AffineSubspace ℝ (Euc m)}
    (hd : Module.finrank ℝ P.direction = 2) {v₀ v₁ v₂ : Euc m}
    (h0 : v₀ ∈ P.direction) (h1 : v₁ ∈ P.direction) (h2 : v₂ ∈ P.direction) :
    ¬LinearIndependent ℝ ![v₀, v₁, v₂] := fun hli => by
  have hsp : Submodule.span ℝ (Set.range ![v₀, v₁, v₂]) ≤ P.direction := by
    rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; fin_cases j <;> assumption
  have hfr := (finrank_span_eq_card hli).symm.trans_le (Submodule.finrank_mono hsp)
  rw [Fintype.card_fin, hd] at hfr; omega

private lemma exists_roundCircle_of_three {n : ℕ} (hn : 1 ≤ n) {u₀ u₁ u₂ : Euc (n + 1)}
    (h0 : u₀ ∈ Sph n) (h1 : u₁ ∈ Sph n) (h2 : u₂ ∈ Sph n) :
    ∃ C : Set (Euc (n + 1)), IsRoundSphere n 2 C ∧ u₀ ∈ C ∧ u₁ ∈ C ∧ u₂ ∈ C := by
  obtain ⟨C, hC, hs⟩ := exists_roundCircle_superset hn (S := {u₀, u₁, u₂})
    (by rintro _ (rfl | rfl | rfl); exacts [h0, h1, h2]) ⟨u₀, u₁, u₂, Set.Subset.rfl⟩
  exact ⟨C, hC, hs (Set.mem_insert _ _), hs (Set.mem_insert_of_mem _ (Set.mem_insert _ _)),
    hs (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))⟩

private lemma inter_dir_lt {m : ℕ} {P : AffineSubspace ℝ (Euc m)} {H : Submodule ℝ (Euc m)}
    (hns : ¬(P : Set (Euc m)) ⊆ H) {z : Euc m} (hz : z ∈ P ⊓ H.toAffineSubspace) :
    (P ⊓ H.toAffineSubspace).direction < P.direction := by
  refine lt_of_le_of_ne (AffineSubspace.direction_le inf_le_left) fun he => hns fun y hy => ?_
  have h1 := AffineSubspace.direction_le (s₁ := P ⊓ H.toAffineSubspace) (s₂ := H.toAffineSubspace)
    inf_le_right (he.symm ▸ AffineSubspace.vsub_mem_direction hy hz.1)
  rw [Submodule.toAffineSubspace_direction] at h1
  have h2 := H.add_mem h1 hz.2; rwa [vsub_eq_sub, sub_add_cancel] at h2

private lemma cover_inter_circle {n : ℕ} (hn : 1 ≤ n) {f : Sph n → Sph n}
    {P : AffineSubspace ℝ (Euc (n + 1))} {H : Submodule ℝ (Euc (n + 1))}
    (hfP : Module.finrank ℝ P.direction = 2) (hns : ¬(P : Set (Euc (n + 1))) ⊆ H) (p₀ : Sph n)
    (hout : ∀ x : Sph n, (x : Euc (n + 1)) ∈ (P : Set (Euc (n + 1))) ∩ Sph n →
      (x : Euc (n + 1)) ∉ H → f x = p₀) :
    ∃ C' : Set (Euc (n + 1)), IsRoundSphere n 2 C' ∧
      ∀ x : Sph n, (x : Euc (n + 1)) ∈ (P : Set (Euc (n + 1))) ∩ Sph n →
        (f x : Euc (n + 1)) ∈ C' := by
  have h3 : ∀ {a b c : Sph n}, (a : Euc (n + 1)) ∈ P → (a : Euc (n + 1)) ∈ H →
      (b : Euc (n + 1)) ∈ P → (b : Euc (n + 1)) ∈ H →
      (c : Euc (n + 1)) ∈ P → (c : Euc (n + 1)) ∈ H → a = b ∨ a = c ∨ b = c := by
    intro a b c ha haH hb hbH hc hcH
    have hlt := Submodule.finrank_lt_finrank_of_lt (inter_dir_lt hns ⟨ha, haH⟩)
    rcases finrank_le_one_inter_sph_subsingleton (P := P ⊓ H.toAffineSubspace)
      (by rw [hfP] at hlt; omega) ⟨⟨ha, haH⟩, a.2⟩ ⟨⟨hb, hbH⟩, b.2⟩ ⟨⟨hc, hcH⟩, c.2⟩ with e | e | e
    exacts [Or.inl (Subtype.ext e), Or.inr (Or.inl (Subtype.ext e)),
      Or.inr (Or.inr (Subtype.ext e))]
  obtain ⟨q₁, q₂, hcov⟩ : ∃ q₁ q₂ : Sph n, ∀ x : Sph n, (x : Euc (n + 1)) ∈ P →
      (x : Euc (n + 1)) ∈ H → f x = q₁ ∨ f x = q₂ := by
    by_cases h1 : ∃ x₁ : Sph n, (x₁ : Euc (n + 1)) ∈ P ∧ (x₁ : Euc (n + 1)) ∈ H
    · rcases h1 with ⟨x₁, hx₁, hx₁H⟩
      by_cases h2 : ∃ x₂ : Sph n, (x₂ : Euc (n + 1)) ∈ P ∧ (x₂ : Euc (n + 1)) ∈ H ∧ x₂ ≠ x₁
      · rcases h2 with ⟨x₂, hx₂, hx₂H, h21⟩
        refine ⟨f x₁, f x₂, fun x hx hxH => ?_⟩
        rcases h3 hx₁ hx₁H hx₂ hx₂H hx hxH with e | e | e
        · exact False.elim (h21 e.symm)
        · exact Or.inl (congr_arg f e.symm)
        · exact Or.inr (congr_arg f e.symm)
      · exact ⟨f x₁, f x₁, fun x hx hxH => Or.inl (congr_arg f (by
          by_contra hne; exact h2 ⟨x, hx, hxH, hne⟩))⟩
    · exact ⟨p₀, p₀, fun x hx hxH => False.elim (h1 ⟨x, hx, hxH⟩)⟩
  obtain ⟨C', hC', h0, h1, h2⟩ := exists_roundCircle_of_three hn p₀.2 q₁.2 q₂.2
  refine ⟨C', hC', fun x hx => ?_⟩
  by_cases hxH : (x : Euc (n + 1)) ∈ H
  · exact (hcov x hx.1 hxH).elim (fun e => e ▸ h1) (fun e => e ▸ h2)
  · exact hout x hx hxH ▸ h0

private lemma euc_sum_apply {m : ℕ} {ι : Type*} (s : Finset ι) (g : ι → Euc m) (i : Fin m) :
    (∑ a ∈ s, g a) i = ∑ a ∈ s, g a i :=
  map_sum (EuclideanSpace.proj i) g s

private lemma euc3_norm_sq (x : Euc 3) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma unitCircle_param_mem_sph {N : ℕ} {u₁ u₂ : Euc (N + 1)}
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (ho : inner ℝ u₁ u₂ = 0) (t : ℝ) :
    ((1 - t ^ 2) / (1 + t ^ 2)) • u₁ + (2 * t / (1 + t ^ 2)) • u₂ ∈ Sph N :=
  orth_comb_mem_sph hu₁ hu₂ ho (by
    have : 1 + t ^ 2 ≠ 0 := by positivity
    field_simp; ring)

private lemma unitCircle_param_inj {N : ℕ} {u₁ u₂ : Euc (N + 1)}
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (ho : inner ℝ u₁ u₂ = 0) {s t : ℝ}
    (h : ((1 - s ^ 2) / (1 + s ^ 2)) • u₁ + (2 * s / (1 + s ^ 2)) • u₂ =
         ((1 - t ^ 2) / (1 + t ^ 2)) • u₁ + (2 * t / (1 + t ^ 2)) • u₂) : s = t := by
  have hs1 : 1 + s ^ 2 ≠ 0 := by positivity
  have ht1 : 1 + t ^ 2 ≠ 0 := by positivity
  have ho' : inner ℝ u₂ u₁ = 0 := by rw [real_inner_comm]; exact ho
  have h1 := congr_arg (inner ℝ u₁) h; have h2 := congr_arg (inner ℝ u₂) h
  simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hu₁, hu₂, one_pow,
    mul_one, ho, ho', mul_zero, add_zero, zero_add] at h1 h2
  have hm1 := (div_eq_div_iff hs1 ht1).mp h1
  have hm2 := (div_eq_div_iff hs1 ht1).mp h2
  have hsq : s ^ 2 = t ^ 2 := by nlinarith only [hm1]
  rw [hsq] at hm2; nlinarith only [hm2, sq_nonneg t]

private lemma circle_plus_two_off_subspace_gp {N : ℕ}
    (W : Submodule ℝ (Euc (N + 1))) {w₁ w₂ : Euc (N + 1)}
    (hw₁ : ‖w₁‖ = 1) (hw₂ : ‖w₂‖ = 1) (ho : inner ℝ w₁ w₂ = 0)
    (hw₁W : w₁ ∈ W) (hw₂W : w₂ ∈ W)
    {q₁ q₂ : Sph N} (hq₁W : (q₁ : Euc (N + 1)) ∉ W) (hq₂W : (q₂ : Euc (N + 1)) ∉ W)
    (hq₁₂ : q₁ ≠ q₂) {h : Sph 2 → Sph N}
    (heq : ∀ c₀ c₁ : ℝ, c₀ ^ 2 + c₁ ^ 2 = 1 →
      ∃ x : Sph 2, (h x : Euc (N + 1)) = c₀ • w₁ + c₁ • w₂)
    (hq₁R : q₁ ∈ Set.range h) (hq₂R : q₂ ∈ Set.range h) :
    HasGeneralPositionRange 2 N h := by
  classical
  let V : Submodule ℝ (Euc (N + 1)) := Submodule.span ℝ {w₁, w₂}
  have hVW : V ≤ W := by rw [Submodule.span_le]; rintro _ (rfl | rfl) <;> assumption
  have hfV : Module.finrank ℝ V = 2 := finrank_span_orth_pair hw₁ hw₂ ho
  let γ : ℝ → Euc (N + 1) := fun t => ((1 - t ^ 2) / (1 + t ^ 2)) • w₁ + (2 * t / (1 + t ^ 2)) • w₂
  have hγV : ∀ t, γ t ∈ V := fun t =>
    V.add_mem (V.smul_mem _ (Submodule.subset_span (Set.mem_insert _ _)))
      (V.smul_mem _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
  have hγS : ∀ t, γ t ∈ Sph N := unitCircle_param_mem_sph hw₁ hw₂ ho
  have hγR : ∀ t, (⟨γ t, hγS t⟩ : Sph N) ∈ Set.range h := fun t => by
    have : 1 + t ^ 2 ≠ 0 := by positivity
    rcases heq ((1 - t ^ 2) / (1 + t ^ 2)) (2 * t / (1 + t ^ 2)) (by field_simp; ring) with ⟨x, hx⟩
    exact ⟨x, Subtype.ext hx⟩
  have hγi : Function.Injective γ := fun _ _ => unitCircle_param_inj hw₁ hw₂ ho
  have hq₁₂v : (q₁ : Euc (N + 1)) ≠ q₂ := fun e => hq₁₂ (Subtype.ext e)
  have h123 : ∀ {a b c : ℝ} {q : Euc (N + 1)}, a ≠ b → a ≠ c → b ≠ c → q ∉ W →
      ¬∃ C', IsRoundSphere N 2 C' ∧ γ a ∈ C' ∧ γ b ∈ C' ∧ γ c ∈ C' ∧ q ∈ C' :=
    fun {a b c _} ha hb hc hqW ⟨C', hC', h1, h2, h3, hqC⟩ => by
      have hVC := isRoundSphere_of_mem_pair V.toAffineSubspace (d := 2)
        (by rwa [Submodule.toAffineSubspace_direction]) (hγV a) (hγV b) (hγS a) (hγS b)
        (hγi.ne ha)
      rw [unique_roundCircle_of_three hC' hVC (hγi.ne ha) (hγi.ne hb) (hγi.ne hc) h1 h2 h3
        ⟨hγV a, hγS a⟩ ⟨hγV b, hγS b⟩ ⟨hγV c, hγS c⟩] at hqC
      exact hqW (hVW hqC.1)
  have havoid : ∀ s : ℝ, ∃ B : Finset ℝ, ∀ t, t ∉ B → t ≠ s →
      ¬∃ C', IsRoundSphere N 2 C' ∧ γ s ∈ C' ∧ γ t ∈ C' ∧
        (q₁ : Euc (N + 1)) ∈ C' ∧ (q₂ : Euc (N + 1)) ∈ C' := fun s => by
    by_cases hex : ∃ t₀, t₀ ≠ s ∧ ∃ C', IsRoundSphere N 2 C' ∧
        γ s ∈ C' ∧ γ t₀ ∈ C' ∧ (q₁ : Euc (N + 1)) ∈ C' ∧ (q₂ : Euc (N + 1)) ∈ C'
    · rcases hex with ⟨t₀, ht₀s, C₀, hC₀, hs₀, ht₀, h1₀, h2₀⟩
      refine ⟨{s, t₀}, fun t ht hts ⟨C₁, hC₁, hs₁, ht₁, h1₁, h2₁⟩ => ?_⟩
      have htt₀ : t ≠ t₀ := fun e => ht (by simp [e])
      have hceq := unique_roundCircle_of_three hC₀ hC₁
        (fun e => hq₁W (by rw [← e]; exact hVW (hγV s)))
        (fun e => hq₂W (by rw [← e]; exact hVW (hγV s))) hq₁₂v
        hs₀ h1₀ h2₀ hs₁ h1₁ h2₁
      exact h123 hts.symm ht₀s.symm htt₀ hq₁W ⟨C₀, hC₀, hs₀, hceq ▸ ht₁, ht₀, h1₀⟩
    · exact ⟨{s}, fun t _ hts hc => hex ⟨t, hts, hc⟩⟩
  obtain ⟨B₁, hB₁⟩ := havoid 0
  obtain ⟨s₂, hs₂⟩ := Infinite.exists_notMem_finset (insert (0 : ℝ) B₁)
  simp only [Finset.mem_insert, not_or] at hs₂
  obtain ⟨B₂, hB₂⟩ := havoid s₂
  obtain ⟨s₃, hs₃⟩ := Infinite.exists_notMem_finset (insert (0 : ℝ) (insert s₂ (B₁ ∪ B₂)))
  simp only [Finset.mem_insert, Finset.mem_union, not_or] at hs₃
  refine ⟨![⟨γ 0, hγS 0⟩, ⟨γ s₂, hγS s₂⟩, ⟨γ s₃, hγS s₃⟩, q₁, q₂], fun i j hij => ?_,
    fun i => by fin_cases i <;> first | exact hγR _ | exact hq₁R | exact hq₂R,
    fun i ⟨C', hC', hall⟩ => ?_⟩
  · have hv := congr_arg Subtype.val hij
    have hn1 : ∀ s, γ s ≠ q₁ := fun s e => hq₁W (e ▸ hVW (hγV s))
    have hn2 : ∀ s, γ s ≠ q₂ := fun s e => hq₂W (e ▸ hVW (hγV s))
    fin_cases i <;> fin_cases j <;> dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at hv
    all_goals first
      | rfl
      | exact False.elim (hs₂.1 (hγi hv)) | exact False.elim (hs₂.1 (hγi hv.symm))
      | exact False.elim (hs₃.1 (hγi hv)) | exact False.elim (hs₃.1 (hγi hv.symm))
      | exact False.elim (hs₃.2.1 (hγi hv)) | exact False.elim (hs₃.2.1 (hγi hv.symm))
      | exact False.elim (hn1 _ hv) | exact False.elim (hn1 _ hv.symm)
      | exact False.elim (hn2 _ hv) | exact False.elim (hn2 _ hv.symm)
      | exact False.elim (hq₁₂v hv) | exact False.elim (hq₁₂v hv.symm)
  · have g : ∀ j : Fin 5, j.val ≠ i.val → _ := fun j h => hall j (Fin.ne_of_val_ne h)
    fin_cases i
    · exact hB₂ s₃ hs₃.2.2.2 hs₃.2.1 ⟨C', hC', g 1 (by norm_num), g 2 (by norm_num),
        g 3 (by norm_num), g 4 (by norm_num)⟩
    · exact hB₁ s₃ hs₃.2.2.1 hs₃.1 ⟨C', hC', g 0 (by norm_num), g 2 (by norm_num),
        g 3 (by norm_num), g 4 (by norm_num)⟩
    · exact hB₁ s₂ hs₂.2 hs₂.1 ⟨C', hC', g 0 (by norm_num), g 1 (by norm_num),
        g 3 (by norm_num), g 4 (by norm_num)⟩
    · exact h123 (Ne.symm hs₂.1) (Ne.symm hs₃.1) (Ne.symm hs₃.2.1) hq₂W ⟨C', hC',
        g 0 (by norm_num), g 1 (by norm_num), g 2 (by norm_num), g 4 (by norm_num)⟩
    · exact h123 (Ne.symm hs₂.1) (Ne.symm hs₃.1) (Ne.symm hs₃.2.1) hq₁W ⟨C', hC',
        g 0 (by norm_num), g 1 (by norm_num), g 2 (by norm_num), g 3 (by norm_num)⟩

private lemma mobiusGen_chordal {m : ℕ} {g : Function.End (Sph m)} (hg : g ∈ MobiusGen m) :
    ∃ ω : Sph m → ℝ, (∀ x, 0 < ω x) ∧ ∀ x y : Sph m,
      ‖(g x : Euc (m + 1)) - (g y : Euc (m + 1))‖ ^ 2 =
        ω x * ω y * ‖(x : Euc (m + 1)) - (y : Euc (m + 1))‖ ^ 2 := by
  rcases hg with ⟨A, hA⟩ | ⟨c, hc, hinv⟩
  · exact ⟨fun _ => 1, fun _ => one_pos, fun x y => by
      rw [hA x, hA y, one_mul, one_mul, ← A.map_sub, A.norm_map]⟩
  · have hr : 0 < ‖c‖ ^ 2 - 1 := by nlinarith only [hc, norm_nonneg c]
    have hpos : ∀ x : Sph m, 0 < ‖(x : Euc (m + 1)) - c‖ ^ 2 := fun x =>
      sq_pos_of_pos (norm_pos_iff.mpr (orthInv_sub_ne_zero hc x.2))
    refine ⟨fun x => (‖c‖ ^ 2 - 1) / ‖(x : Euc (m + 1)) - c‖ ^ 2,
      fun x => div_pos hr (hpos x), fun x y => ?_⟩
    rw [hinv x, hinv y]
    have hu := (hpos x).ne'; have hv := (hpos y).ne'
    set r2 : ℝ := ‖c‖ ^ 2 - 1
    set u : Euc (m + 1) := (x : Euc (m + 1)) - c; set v : Euc (m + 1) := (y : Euc (m + 1)) - c
    have alg : ∀ {r a b t : ℝ}, a ≠ 0 → b ≠ 0 →
        (r / a) ^ 2 * a - 2 * ((r / a) * ((r / b) * t)) + (r / b) ^ 2 * b =
          (r / a) * (r / b) * (a - 2 * t + b) := fun ha hb => by field_simp; ring
    rw [show c + (r2 / ‖u‖ ^ 2) • u - (c + (r2 / ‖v‖ ^ 2) • v) =
        (r2 / ‖u‖ ^ 2) • u - (r2 / ‖v‖ ^ 2) • v by abel,
      show (x : Euc (m + 1)) - (y : Euc (m + 1)) = u - v by simp only [u, v]; abel,
      norm_sub_sq_real u v]
    have h1 : ‖(r2 / ‖u‖ ^ 2) • u - (r2 / ‖v‖ ^ 2) • v‖ ^ 2 =
        (r2 / ‖u‖ ^ 2) ^ 2 * ‖u‖ ^ 2 - 2 * ((r2 / ‖u‖ ^ 2) * ((r2 / ‖v‖ ^ 2) * inner ℝ u v)) +
          (r2 / ‖v‖ ^ 2) ^ 2 * ‖v‖ ^ 2 := by
      set au := r2 / ‖u‖ ^ 2; set av := r2 / ‖v‖ ^ 2
      rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow,
        mul_pow, sq_abs, sq_abs, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
    rw [h1]; exact alg hu hv

private lemma isMobius_chordal {m : ℕ} {f : Sph m → Sph m} (hf : IsMobius m f) :
    ∃ ω : Sph m → ℝ, (∀ x, 0 < ω x) ∧ ∀ x y : Sph m,
      ‖(f x : Euc (m + 1)) - (f y : Euc (m + 1))‖ ^ 2 =
        ω x * ω y * ‖(x : Euc (m + 1)) - (y : Euc (m + 1))‖ ^ 2 := by
  induction hf using Submonoid.closure_induction with
  | mem _ hg => exact mobiusGen_chordal hg
  | one => exact ⟨fun _ => 1, fun _ => one_pos, fun x y => by
      change ‖(x : Euc (m + 1)) - (y : Euc (m + 1))‖ ^ 2 = _; ring⟩
  | mul g₁ g₂ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨ω₁, hω₁, hc₁⟩; rcases ih₂ with ⟨ω₂, hω₂, hc₂⟩
    refine ⟨fun x => ω₁ (g₂ x) * ω₂ x, fun x => mul_pos (hω₁ _) (hω₂ _), fun x y => ?_⟩
    change ‖(g₁ (g₂ x) : Euc (m + 1)) - (g₁ (g₂ y) : Euc (m + 1))‖ ^ 2 = _; rw [hc₁, hc₂]; ring

private lemma mobius_emb_fixing_equator {N : ℕ} {h : Sph 2 → Sph N}
    (hh : IsMobiusEmbedding 2 N h) {w₁ w₂ : Euc (N + 1)}
    (hw₁ : ‖w₁‖ = 1) (hw₂ : ‖w₂‖ = 1) (h12 : inner ℝ w₁ w₂ = 0)
    (heq : ∀ x : Sph 2, (x : Euc 3) 2 = 0 →
      (h x : Euc (N + 1)) = (x : Euc 3) 0 • w₁ + (x : Euc 3) 1 • w₂) :
    let v : Euc (N + 1) := (h ⟨EuclideanSpace.single 2 1, stdBasis_mem_sph 2⟩ : Euc (N + 1))
    inner ℝ w₁ v = 0 ∧ inner ℝ w₂ v = 0 ∧
      ∀ x : Sph 2, (h x : Euc (N + 1)) =
        (x : Euc 3) 0 • w₁ + (x : Euc 3) 1 • w₂ + (x : Euc 3) 2 • v := by
  intro v; rcases hh with ⟨A, M, hM, hfg⟩; obtain ⟨ω₀, hω₀, hchM⟩ := isMobius_chordal hM
  let ω : Sph 2 → ℝ := fun x => ω₀ (isoEmbedSph A x)
  have hdist : ∀ {m : ℕ} (a b : Sph m), ‖(a : Euc (m + 1)) - (b : Euc (m + 1))‖ ^ 2 =
      2 - 2 * inner ℝ (a : Euc (m + 1)) (b : Euc (m + 1)) := fun a b => by
    rw [norm_sub_sq_real, sph_norm, sph_norm]; ring
  have hch : ∀ x y : Sph 2, 2 - 2 * inner ℝ (h x : Euc (N + 1)) (h y : Euc (N + 1)) =
      ω x * ω y * (2 - 2 * inner ℝ (x : Euc 3) (y : Euc 3)) := fun x y => by
    rw [← hdist, ← hdist, hfg x (isoEmbedSph A x) rfl, hfg y (isoEmbedSph A y) rfl, hchM]
    change _ * ‖A (x : Euc 3) - A (y : Euc 3)‖ ^ 2 = _; rw [← A.map_sub, A.norm_map]
  let p₀ : Sph 2 := ⟨EuclideanSpace.single 0 1, stdBasis_mem_sph 0⟩
  let q₀ : Sph 2 := ⟨-EuclideanSpace.single 0 1, neg_mem_sph (stdBasis_mem_sph 0)⟩
  let p₁ : Sph 2 := ⟨EuclideanSpace.single 1 1, stdBasis_mem_sph 1⟩
  let p₂ : Sph 2 := ⟨EuclideanSpace.single 2 1, stdBasis_mem_sph 2⟩
  have hp₀ : (h p₀ : Euc (N + 1)) = w₁ := by simpa [p₀] using heq p₀ (by simp [p₀])
  have hq₀ : (h q₀ : Euc (N + 1)) = -w₁ := by simpa [q₀] using heq q₀ (by simp [q₀])
  have hp₁ : (h p₁ : Euc (N + 1)) = w₂ := by simpa [p₁] using heq p₁ (by simp [p₁])
  have he01 : ω p₀ * ω q₀ = 1 := by
    have := hch p₀ q₀
    simp only [p₀, q₀, hp₀, hq₀, inner_neg_right, real_inner_self_eq_norm_sq, hw₁,
      PiLp.norm_single, norm_one, one_pow] at this
    linarith only [this]
  have he02 : ω p₀ * ω p₁ = 1 := by
    have := hch p₀ p₁
    simp only [p₀, p₁, hp₀, hp₁, h12, EuclideanSpace.inner_single_left, PiLp.single_apply,
      Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero] at this
    linarith only [this]
  have he12 : ω q₀ * ω p₁ = 1 := by
    have := hch q₀ p₁
    simp only [q₀, p₁, hq₀, hp₁, inner_neg_left, h12, EuclideanSpace.inner_single_left,
      PiLp.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, neg_zero] at this
    linarith only [this]
  have hωp1 : 0 < ω p₁ := hω₀ _
  have hωp0 : ω p₀ = 1 := by
    have hsq : ω p₀ ^ 2 = 1 := mul_right_cancel₀ hωp1.ne' (by
      calc ω p₀ ^ 2 * ω p₁ = ω p₀ * (ω p₀ * ω p₁) := by ring
        _ = (ω p₀ * ω q₀) * ω p₁ := by rw [he02, ← he12, mul_assoc]
        _ = 1 * ω p₁ := by rw [he01])
    nlinarith only [hsq, hω₀ (isoEmbedSph A p₀)]
  have hωq0 : ω q₀ = 1 := by nlinarith only [he01, hωp0]
  have hω1 : ∀ x : Sph 2, ω x = 1 := fun x => by
    have h1 := hch x p₀; have h2 := hch x q₀
    rw [hωp0, mul_one, hp₀] at h1
    rw [hωq0, mul_one, hq₀, inner_neg_right, show (q₀ : Euc 3) = -(p₀ : Euc 3) from rfl,
      inner_neg_right] at h2
    linarith only [h1, h2]
  have hin : ∀ x y : Sph 2,
      inner ℝ (h x : Euc (N + 1)) (h y : Euc (N + 1)) = inner ℝ (x : Euc 3) (y : Euc 3) :=
    fun x y => by have := hch x y; rw [hω1 x, hω1 y, one_mul, one_mul] at this; linarith only [this]
  have ho1 : inner ℝ w₁ v = 0 := by
    rw [← hp₀, hin p₀ p₂]; simp [p₀, p₂, EuclideanSpace.inner_single_left]
  have ho2 : inner ℝ w₂ v = 0 := by
    rw [← hp₁, hin p₁ p₂]; simp [p₁, p₂, EuclideanSpace.inner_single_left]
  refine ⟨ho1, ho2, fun x => ?_⟩
  have hxs : (x : Euc 3) 0 ^ 2 + (x : Euc 3) 1 ^ 2 + (x : Euc 3) 2 ^ 2 = 1 := by
    rw [← euc3_norm_sq, sph_norm, one_pow]
  set q : Euc (N + 1) := (x : Euc 3) 0 • w₁ + (x : Euc 3) 1 • w₂ + (x : Euc 3) 2 • v
  have hv : ‖v‖ = 1 := sph_norm (h p₂)
  have hq2 : ‖q‖ ^ 2 = 1 := by
    simp only [q, norm_add_sq_real, norm_smul, Real.norm_eq_abs, sq_abs, hw₁, hw₂, hv,
      mul_one, inner_add_left, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
      h12, ho1, ho2, mul_zero, add_zero]
    exact hxs
  have hxq : inner ℝ (h x : Euc (N + 1)) q = 1 := by
    have hi2 : inner ℝ (h x : Euc (N + 1)) v = (x : Euc 3) 2 := by
      rw [hin x p₂]; simp [p₂, EuclideanSpace.inner_single_right]
    simp only [q, inner_add_right, inner_smul_right, ← hp₀, ← hp₁, hin x p₀, hin x p₁, hi2,
      p₀, p₁, EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul]
    nlinarith only [hxs]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by
    rw [norm_sub_sq_real, sph_norm, one_pow, hxq, hq2]; ring)))

private lemma exists_orthonormal_pair_covering {m : ℕ} (hm : 2 ≤ m) (a b : Euc m) :
    ∃ u₁ u₂ : Euc m, ‖u₁‖ = 1 ∧ ‖u₂‖ = 1 ∧ inner ℝ u₁ u₂ = 0 ∧
      a ∈ Submodule.span ℝ ({u₁, u₂} : Set (Euc m)) ∧
      b ∈ Submodule.span ℝ ({u₁, u₂} : Set (Euc m)) := by
  let S : Submodule ℝ (Euc m) := Submodule.span ℝ {a, b}
  obtain ⟨Q, hSQ, hfQ⟩ := exists_affineSubspace_of_le S.toAffineSubspace ⟨0, S.zero_mem⟩
    (by rw [Submodule.toAffineSubspace_direction]; exact finrank_span_pair_le a b) hm
  have hSV : S ≤ Q.direction := fun z hz => by
    simpa only [vsub_eq_sub, sub_zero] using
      AffineSubspace.vsub_mem_direction (hSQ hz) (hSQ S.zero_mem)
  let ob := stdOrthonormalBasis ℝ Q.direction
  let ec : Fin 2 ≃ Fin (Module.finrank ℝ Q.direction) := finCongr hfQ.symm
  have h1 : ‖(ob (ec 0) : Euc m)‖ = 1 := ob.orthonormal.1 _
  have h2 : ‖(ob (ec 1) : Euc m)‖ = 1 := ob.orthonormal.1 _
  have ho : inner ℝ (ob (ec 0) : Euc m) (ob (ec 1) : Euc m) = 0 :=
    ob.orthonormal.2 fun h => Fin.zero_ne_one (ec.injective h)
  have hsp : Submodule.span ℝ ({(ob (ec 0) : Euc m), (ob (ec 1) : Euc m)} : Set (Euc m)) =
      Q.direction := Submodule.eq_of_le_of_finrank_eq
    (by rw [Submodule.span_le]; rintro _ (rfl | rfl) <;> exact (ob _).2)
    ((finrank_span_orth_pair h1 h2 ho).trans hfQ.symm)
  exact ⟨_, _, h1, h2, ho, hsp.symm ▸ hSV (Submodule.subset_span (Set.mem_insert _ _)),
    hsp.symm ▸ hSV (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))⟩

private noncomputable def sliceIso {k : ℕ} (u₁ u₂ : Euc (k + 1))
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (ho : inner ℝ u₁ u₂ = 0) :
    Euc 3 →ₗᵢ[ℝ] Euc (k + 2) where
  toFun a := splitVec (a 0 • u₁ + a 1 • u₂) (a 2)
  map_add' a b := by simp only [PiLp.add_apply, add_smul]; rw [← splitVec_add]; congr 1; abel
  map_smul' s a := by
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [← splitVec_smul, smul_add, smul_smul, smul_smul]
  norm_map' a := by
    change ‖splitVec (a 0 • u₁ + a 1 • u₂) (a 2)‖ = ‖a‖
    have hsq : ‖splitVec (a 0 • u₁ + a 1 • u₂) (a 2)‖ ^ 2 = ‖a‖ ^ 2 := by
      rw [norm_sq_splitVec, euc3_norm_sq, norm_add_sq_real, inner_smul_left, inner_smul_right,
        starRingEnd_apply, star_trivial, ho, mul_zero, mul_zero, mul_zero, add_zero, norm_smul,
        norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs,
        hu₁, hu₂, one_pow, mul_one, mul_one]
    nlinarith only [hsq, norm_nonneg (splitVec (a 0 • u₁ + a 1 • u₂) (a 2)), norm_nonneg a]

private lemma twoPoint_lift {k N : ℕ} (hk : 1 ≤ k) (hN : 2 ≤ N)
    {g : Sph (k + 1) → Sph N} (hg : IsWeaklyCirclePreserving (k + 1) N g)
    (B₀ : Euc (k + 1) →ₗᵢ[ℝ] Euc (N + 1))
    (heq : ∀ u : Sph k, g (isoEmbedSph (eqEmbed k) u) = isoEmbedSph B₀ u)
    {z₁ z₂ : Sph (k + 1)} (hz₁₂ : g z₁ ≠ g z₂)
    (hz₁W : (g z₁ : Euc (N + 1)) ∉ LinearMap.range B₀.toLinearMap)
    (hz₂W : (g z₂ : Euc (N + 1)) ∉ LinearMap.range B₀.toLinearMap) :
    IsMobiusEmbedding (k + 1) N g := by
  let W₀ : Submodule ℝ (Euc (N + 1)) := LinearMap.range B₀.toLinearMap
  let e₂ : Sph 2 := ⟨EuclideanSpace.single 2 1, stdBasis_mem_sph 2⟩
  let ne₂ : Sph 2 := ⟨-EuclideanSpace.single 2 1, neg_mem_sph (stdBasis_mem_sph 2)⟩
  let np : Sph (k + 1) := ⟨northPole (k + 1), northPole_mem_sph (k + 1)⟩
  let snp : Sph (k + 1) := ⟨-northPole (k + 1), neg_mem_sph (northPole_mem_sph (k + 1))⟩
  let v : Euc (N + 1) := (g np : Euc (N + 1))
  have hnp : ∀ (u₁ u₂ : Euc (k + 1)) h1 h2 ho,
      isoEmbedSph (sliceIso u₁ u₂ h1 h2 ho) e₂ = np := fun _ _ _ _ _ => Subtype.ext (by
    change splitVec _ _ = northPole (k + 1); simp [e₂, splitVec_northPole])
  have hsnp : ∀ (u₁ u₂ : Euc (k + 1)) h1 h2 ho,
      isoEmbedSph (sliceIso u₁ u₂ h1 h2 ho) ne₂ = snp := fun _ _ _ _ _ => Subtype.ext (by
    change splitVec _ _ = -northPole (k + 1)
    simp only [ne₂, PiLp.neg_apply, PiLp.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      neg_zero, zero_smul, add_zero, ← splitVec_northPole (k + 1)]
    simpa only [smul_zero, neg_mul, one_mul, neg_one_smul] using
      splitVec_smul (-1 : ℝ) (0 : Euc (k + 1)) 1)
  have hslice : ∀ (u₁ u₂ : Euc (k + 1)) (h1 : ‖u₁‖ = 1) (h2 : ‖u₂‖ = 1)
      (ho : inner ℝ u₁ u₂ = 0),
      (∃ w₁ w₂ : Sph 2, let h := g ∘ isoEmbedSph (sliceIso u₁ u₂ h1 h2 ho)
        (h w₁ : Euc (N + 1)) ∉ W₀ ∧ (h w₂ : Euc (N + 1)) ∉ W₀ ∧ h w₁ ≠ h w₂) →
      inner ℝ (B₀ u₁) v = 0 ∧ inner ℝ (B₀ u₂) v = 0 ∧
        ∀ a : Sph 2, (g (isoEmbedSph (sliceIso u₁ u₂ h1 h2 ho) a) : Euc (N + 1)) =
          (a : Euc 3) 0 • B₀ u₁ + (a : Euc 3) 1 • B₀ u₂ + (a : Euc 3) 2 • v := by
    intro u₁ u₂ h1 h2 ho ⟨w₁, w₂, hw1, hw2, hw12⟩
    let ι := sliceIso u₁ u₂ h1 h2 ho
    let h : Sph 2 → Sph N := g ∘ isoEmbedSph ι
    have hB1 : ‖B₀ u₁‖ = 1 := (B₀.norm_map u₁).trans h1
    have hB2 : ‖B₀ u₂‖ = 1 := (B₀.norm_map u₂).trans h2
    have hBo : inner ℝ (B₀ u₁) (B₀ u₂) = 0 := (B₀.inner_map_map u₁ u₂).trans ho
    have hheq : ∀ a : Sph 2, (a : Euc 3) 2 = 0 →
        (h a : Euc (N + 1)) = (a : Euc 3) 0 • B₀ u₁ + (a : Euc 3) 1 • B₀ u₂ := fun a ha2 => by
      have hcs := sph_norm_sq a
      rw [euc3_norm_sq, ha2, zero_pow two_ne_zero, add_zero] at hcs
      have huS : (a : Euc 3) 0 • u₁ + (a : Euc 3) 1 • u₂ ∈ Sph k := orth_comb_mem_sph h1 h2 ho hcs
      have hιa : isoEmbedSph ι a = isoEmbedSph (eqEmbed k) ⟨_, huS⟩ := Subtype.ext (by
        change splitVec _ ((a : Euc 3) 2) = splitVec _ 0; rw [ha2])
      change (g (isoEmbedSph ι a) : Euc (N + 1)) = _
      rw [hιa, heq ⟨_, huS⟩]; change B₀ _ = _; rw [B₀.map_add, B₀.map_smul, B₀.map_smul]
    have hgp : HasGeneralPositionRange 2 N h :=
      circle_plus_two_off_subspace_gp W₀ hB1 hB2 hBo ⟨u₁, rfl⟩ ⟨u₂, rfl⟩ hw1 hw2 hw12
        (fun c₀ c₁ hc => by
          have haS : c₀ • (EuclideanSpace.single 0 1 : Euc 3) +
              c₁ • EuclideanSpace.single 1 1 ∈ Sph 2 :=
            orth_comb_mem_sph (by simp) (by simp)
              (by simp [EuclideanSpace.inner_single_left]) hc
          exact ⟨⟨_, haS⟩, by simpa using hheq ⟨_, haS⟩ (by simp)⟩) ⟨w₁, rfl⟩ ⟨w₂, rfl⟩
    have hrig := mobius_emb_fixing_equator
      (weakly_circle_preserving_twoSphere N hN h (wcp_comp_isoEmbed hg ι) hgp) hB1 hB2 hBo hheq
    have hveq : (h e₂ : Euc (N + 1)) = v := by
      change (g (isoEmbedSph ι e₂) : Euc (N + 1)) = v; rw [hnp]
    dsimp only at hrig; rwa [hveq] at hrig
  have hlift : ∀ (u₁ u₂ : Euc (k + 1)) h1 h2 ho (z : Sph (k + 1)),
      headVec (z : Euc (k + 2)) ∈ Submodule.span ℝ ({u₁, u₂} : Set (Euc (k + 1))) →
      ∃ a : Sph 2, isoEmbedSph (sliceIso u₁ u₂ h1 h2 ho) a = z := by
    intro u₁ u₂ h1 h2 ho z hz; rcases Submodule.mem_span_pair.mp hz with ⟨c₀, c₁, hc⟩
    let a : Euc 3 := c₀ • EuclideanSpace.single 0 1 + c₁ • EuclideanSpace.single 1 1 +
      (z : Euc (k + 2)) (Fin.last (k + 1)) • EuclideanSpace.single 2 1
    have hιa : sliceIso u₁ u₂ h1 h2 ho a = z := by
      change splitVec _ _ = _; simp [a, hc, splitVec_head_last]
    exact ⟨⟨a, by rw [mem_sph_iff, ← (sliceIso u₁ u₂ h1 h2 ho).norm_map, hιa, sph_norm]⟩,
      Subtype.ext hιa⟩
  obtain ⟨u₁, u₂, hu₁, hu₂, ho, hz1s, hz2s⟩ :=
    exists_orthonormal_pair_covering (by omega) (headVec (z₁ : Euc (k + 2)))
      (headVec (z₂ : Euc (k + 2)))
  obtain ⟨a₁, ha₁⟩ := hlift u₁ u₂ hu₁ hu₂ ho z₁ hz1s
  obtain ⟨a₂, ha₂⟩ := hlift u₁ u₂ hu₁ hu₂ ho z₂ hz2s
  have h0 := hslice u₁ u₂ hu₁ hu₂ ho ⟨a₁, a₂,
    by dsimp only [Function.comp_apply]; rwa [ha₁],
    by dsimp only [Function.comp_apply]; rwa [ha₂], by simpa [ha₁, ha₂] using hz₁₂⟩
  have hvW : v ∉ W₀ := fun hvin => hz₁W (by
    have := h0.2.2 a₁; rw [ha₁] at this; rw [this]
    exact W₀.add_mem (W₀.add_mem (W₀.smul_mem _ ⟨u₁, rfl⟩) (W₀.smul_mem _ ⟨u₂, rfl⟩))
      (W₀.smul_mem _ hvin))
  have hsp_eq : (g snp : Euc (N + 1)) = -v := by
    have := h0.2.2 ne₂; rw [hsnp] at this; simpa [ne₂] using this
  have hpoles : ∀ (u₁' u₂' : Euc (k + 1)) (h1 : ‖u₁'‖ = 1) (h2 : ‖u₂'‖ = 1)
      (ho' : inner ℝ u₁' u₂' = 0),
      inner ℝ (B₀ u₁') v = 0 ∧ inner ℝ (B₀ u₂') v = 0 ∧
        ∀ a : Sph 2, (g (isoEmbedSph (sliceIso u₁' u₂' h1 h2 ho') a) : Euc (N + 1)) =
          (a : Euc 3) 0 • B₀ u₁' + (a : Euc 3) 1 • B₀ u₂' + (a : Euc 3) 2 • v :=
    fun u₁' u₂' h1 h2 ho' => hslice u₁' u₂' h1 h2 ho' ⟨e₂, ne₂,
      by dsimp only [Function.comp_apply]; rw [hnp]; exact hvW,
      by dsimp only [Function.comp_apply]; rw [hsnp, hsp_eq]
         exact fun h => hvW (by simpa using W₀.neg_mem h),
      fun he => sph_neg_ne (g np).2 (by
        have := congr_arg Subtype.val he
        dsimp only [Function.comp_apply] at this; rwa [hnp, hsnp, hsp_eq, eq_comm] at this)⟩
  have horth : ∀ u : Euc (k + 1), inner ℝ (B₀ u) v = 0 := fun u => by
    obtain ⟨u₁', u₂', h1, h2, ho', hus, _⟩ := exists_orthonormal_pair_covering (by omega) u 0
    rcases Submodule.mem_span_pair.mp hus with ⟨c₀, c₁, rfl⟩
    have hp := hpoles u₁' u₂' h1 h2 ho'
    simp [B₀.map_add, B₀.map_smul, inner_add_left, inner_smul_left, hp.1, hp.2.1]
  refine ⟨extendIsoWithUnit B₀ v (sph_norm _) horth, id, isMobius_id N,
    fun x y hy => Subtype.ext ?_⟩
  rw [id_eq, hy]
  obtain ⟨u₁', u₂', h1, h2, ho', hxs, _⟩ :=
    exists_orthonormal_pair_covering (by omega) (headVec (x : Euc (k + 2))) 0
  obtain ⟨a, ha⟩ := hlift u₁' u₂' h1 h2 ho' x hxs
  have hgx := (hpoles u₁' u₂' h1 h2 ho').2.2 a; rw [ha] at hgx
  have hav : splitVec ((a : Euc 3) 0 • u₁' + (a : Euc 3) 1 • u₂') ((a : Euc 3) 2) = x :=
    congr_arg Subtype.val ha
  rw [hgx]; change _ = B₀ (headVec (x : Euc (k + 2))) + (x : Euc (k + 2)) (Fin.last (k + 1)) • v
  rw [show headVec (x : Euc (k + 2)) = (a : Euc 3) 0 • u₁' + (a : Euc 3) 1 • u₂' by
      rw [← hav]; ext i; exact splitVec_castSucc _ _ i,
    show (x : Euc (k + 2)) (Fin.last (k + 1)) = (a : Euc 3) 2 by rw [← hav, splitVec_last],
    B₀.map_add, B₀.map_smul, B₀.map_smul]

private lemma exists_unit_orth_pair {m : ℕ} (hm : 3 ≤ m) (a b : Euc m) :
    ∃ d : Euc m, ‖d‖ = 1 ∧ inner ℝ a d = 0 ∧ inner ℝ b d = 0 := by
  let S : Submodule ℝ (Euc m) := Submodule.span ℝ {a, b}
  have hne : (Sᗮ : Submodule ℝ (Euc m)) ≠ ⊥ := fun hb => by
    have hs := Submodule.finrank_add_finrank_orthogonal S
    have hf : Module.finrank ℝ S ≤ 2 := finrank_span_pair_le a b
    rw [hb, finrank_bot ℝ _, finrank_euclideanSpace, Fintype.card_fin] at hs; omega
  obtain ⟨v, hvS, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨‖v‖⁻¹ • v, unit_smul_norm hv0,
    by rw [inner_smul_right, (Submodule.mem_orthogonal _ _).mp hvS a
        (Submodule.subset_span (Set.mem_insert _ _)), mul_zero],
    by rw [inner_smul_right, (Submodule.mem_orthogonal _ _).mp hvS b
        (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)), mul_zero]⟩

private lemma exists_unit_orth_le {m : ℕ} (hm : 3 ≤ m) (u v a : Euc m) :
    ∃ d : Euc m, ‖d‖ = 1 ∧ inner ℝ u d = 0 ∧ inner ℝ v d = 0 ∧ inner ℝ a d ≤ 0 := by
  obtain ⟨d, hd, hu, hv⟩ := exists_unit_orth_pair hm u v
  rcases le_total (inner ℝ a d) 0 with h | h
  · exact ⟨d, hd, hu, hv, h⟩
  · exact ⟨-d, by rwa [norm_neg], by rw [inner_neg_right, hu, neg_zero],
      by rw [inner_neg_right, hv, neg_zero], by rw [inner_neg_right]; linarith only [h]⟩

private lemma iso_preimage_norm {k N : ℕ} (B₀ : Euc (k + 1) →ₗᵢ[ℝ] Euc (N + 1))
    {a : Euc (k + 1)} {q : Sph N} (h : B₀ a = (q : Euc (N + 1))) : ‖a‖ = 1 :=
  (B₀.norm_map a).symm.trans (h.symm ▸ sph_norm q)

private lemma hemisphere_const {k n N : ℕ} (hk : 2 ≤ k)
    {g : Sph n → Sph N} (hg : IsWeaklyCirclePreserving n N g)
    (E : Euc (k + 1) →ₗᵢ[ℝ] Euc (n + 1)) (B₀ : Euc (k + 1) →ₗᵢ[ℝ] Euc (N + 1))
    (heq : ∀ u : Sph k, g (isoEmbedSph E u) = isoEmbedSph B₀ u)
    {e : Euc (n + 1)} (he : ‖e‖ = 1) (heO : ∀ u : Euc (k + 1), inner ℝ (E u) e = 0)
    (hone : ∀ x₁ x₂ : Sph n,
      (x₁ : Euc (n + 1)) ∈ LinearMap.range E.toLinearMap ⊔ Submodule.span ℝ {e} →
      (x₂ : Euc (n + 1)) ∈ LinearMap.range E.toLinearMap ⊔ Submodule.span ℝ {e} →
      (g x₁ : Euc (N + 1)) ∉ LinearMap.range B₀.toLinearMap →
      (g x₂ : Euc (N + 1)) ∉ LinearMap.range B₀.toLinearMap → g x₁ = g x₂) :
    ∀ (u : Euc (k + 1)) (t : ℝ), 0 < t → (hx : E u + t • e ∈ Sph n) →
      g ⟨E u + t • e, hx⟩ = g ⟨e, mem_sph_iff.mpr he⟩ := by
  let W₀ : Submodule ℝ (Euc (N + 1)) := LinearMap.range B₀.toLinearMap
  have heS : e ∈ Sph n := mem_sph_iff.mpr he
  have hnorm_ut : ∀ (u : Euc (k + 1)) (t : ℝ), E u + t • e ∈ Sph n → ‖u‖ ^ 2 + t ^ 2 = 1 :=
    fun u t hx => by
      have h1 : ‖E u + t • e‖ ^ 2 = 1 := by rw [mem_sph_iff.mp hx, one_pow]
      rwa [norm_add_sq_real, inner_smul_right, heO u, mul_zero, mul_zero, add_zero, E.norm_map,
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, he, one_pow, mul_one] at h1
  have hsec : ∀ (u : Euc (k + 1)) (t : ℝ), 0 < t → t < 1 → (hx : E u + t • e ∈ Sph n) →
      ∀ d : Euc (k + 1), ‖d‖ = 1 → inner ℝ ((1 / (1 - t)) • u) d ≤ 0 →
      let z := (1 / (1 - t)) • u
      let μ := 2 * (1 - inner ℝ z d) / ‖d - z‖ ^ 2
      let w := d - μ • (d - z)
      ‖w‖ = 1 ∧ w ≠ d ∧ 0 < μ ∧ μ ≠ 1 ∧ ∃ C', IsRoundSphere N 2 C' ∧
        B₀ d ∈ C' ∧ B₀ w ∈ C' ∧ (g ⟨e, heS⟩ : Euc (N + 1)) ∈ C' ∧
        (g ⟨E u + t • e, hx⟩ : Euc (N + 1)) ∈ C' := by
    intro u t ht0 ht1 hx d hd hzd
    have h1t : 0 < 1 - t := sub_pos.mpr ht1
    have husq : ‖u‖ ^ 2 = 1 - t ^ 2 := by have := hnorm_ut u t hx; linarith only [this]
    let z : Euc (k + 1) := (1 / (1 - t)) • u
    have hzs : 1 < ‖z‖ ^ 2 := by
      simp only [z, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, husq, one_div, inv_pow,
        ← div_eq_inv_mul, one_lt_div (sq_pos_of_pos h1t)]
      nlinarith only [ht0, ht1]
    have hdz : d - z ≠ 0 := sub_ne_zero.mpr fun h => by rw [← h, hd, one_pow] at hzs; linarith
    have hdzp : 0 < ‖d - z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hdz)
    let μ : ℝ := 2 * (1 - inner ℝ z d) / ‖d - z‖ ^ 2
    have hμ0 : 0 < μ := div_pos (by linarith only [hzd]) hdzp
    let w : Euc (k + 1) := d - μ • (d - z)
    have hdz_in : inner ℝ d z = inner ℝ z d := real_inner_comm z d
    have hwn : ‖w‖ = 1 := by
      have hsq : ‖w‖ ^ 2 = 1 := by
        dsimp only [w]
        rw [norm_sub_sq_real, inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq, hd,
          one_pow, hdz_in, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        have := hdzp.ne'; dsimp only [μ]; field_simp; ring
      nlinarith only [hsq, norm_nonneg w]
    have hwd : w ≠ d := fun h => hdz ((smul_eq_zero.mp (by
      simpa only [w, sub_sub_cancel] using sub_eq_zero.mpr h.symm)).resolve_left hμ0.ne')
    have hμ1 : μ ≠ 1 := fun h => by
      rw [div_eq_one_iff_eq hdzp.ne', norm_sub_sq_real, hd, one_pow, hdz_in] at h
      nlinarith only [h, hzs]
    let P := affineSpan ℝ ({e, E u + t • e, E d} : Set (Euc (n + 1)))
    have heP : e ∈ P := subset_affineSpan ℝ _ (Set.mem_insert _ _)
    have hxP : E u + t • e ∈ P :=
      subset_affineSpan ℝ _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    have hdP : E d ∈ P := subset_affineSpan ℝ _
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    have hEzP : E z ∈ P := by
      convert AffineMap.lineMap_mem (1 / (1 - t)) heP hxP using 1
      have := h1t.ne'; simp only [z, AffineMap.lineMap_apply_module', E.map_smul]; ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; field_simp; ring
    have hEwP : E w ∈ P := by
      convert AffineMap.lineMap_mem μ hdP hEzP using 1
      dsimp only [w]; rw [AffineMap.lineMap_apply_module', E.map_sub, E.map_smul, E.map_sub]
      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
    have hipe : ∀ v s, inner ℝ (E v + s • e) e = s := fun v s => by
      simp [inner_add_left, inner_smul_left, heO, he]
    have hex : e ≠ E u + t • e := fun h => by
      have := congr_arg (inner ℝ · e) h; simp [hipe u t, he] at this
      linarith only [this, ht1]
    have hfP : Module.finrank ℝ P.direction = 2 := le_antisymm (finrank_triple_direction_le _ _ _)
      (by
        by_contra hlt
        rcases finrank_le_one_inter_sph_subsingleton (P := P) (by omega) ⟨heP, heS⟩ ⟨hxP, hx⟩
          ⟨hdP, by rw [mem_sph_iff, E.norm_map, hd]⟩ with h | h | h
        · exact hex h
        · have := congr_arg (inner ℝ · e) h
          simp [heO, he] at this
        · have := congr_arg (inner ℝ · e) h; rw [hipe u t, heO] at this; linarith only [this, ht0])
    obtain ⟨C', hC', hmap⟩ := hg _ (isRoundSphere_of_mem_pair P hfP heP hxP heS hx hex)
    exact ⟨hwn, hwd, hμ0, hμ1, C', hC',
      by have := hmap (isoEmbedSph E ⟨d, mem_sph_iff.mpr hd⟩) ⟨hdP, (isoEmbedSph E _).2⟩
         rwa [heq ⟨d, mem_sph_iff.mpr hd⟩] at this,
      by have := hmap (isoEmbedSph E ⟨w, mem_sph_iff.mpr hwn⟩) ⟨hEwP, (isoEmbedSph E _).2⟩
         rwa [heq ⟨w, mem_sph_iff.mpr hwn⟩] at this,
      hmap ⟨e, heS⟩ ⟨heP, heS⟩, hmap ⟨_, hx⟩ ⟨hxP, hx⟩⟩
  have hnomix : ∀ (u : Euc (k + 1)) (t : ℝ), 0 < t → t < 1 → (hx : E u + t • e ∈ Sph n) →
      ∀ a : Euc (k + 1), ‖a‖ = 1 → ∀ {q : Euc (N + 1)}, q ∉ W₀ →
      ¬(((g ⟨e, heS⟩ : Euc (N + 1)) = B₀ a ∧ (g ⟨E u + t • e, hx⟩ : Euc (N + 1)) = q) ∨
        ((g ⟨e, heS⟩ : Euc (N + 1)) = q ∧ (g ⟨E u + t • e, hx⟩ : Euc (N + 1)) = B₀ a)) := by
    intro u t ht0 ht1 hx a ha q hqW hcs
    let z : Euc (k + 1) := (1 / (1 - t)) • u
    obtain ⟨d, hd, hzad, _, had⟩ := exists_unit_orth_le (by omega) (z - a) 0 a
    have hzd : inner ℝ z d = inner ℝ a d := by rw [inner_sub_left] at hzad; linarith only [hzad]
    obtain ⟨hwn, hwd, _, hμ1, C', ⟨P', hdP', rfl, _⟩, hdC, hwC, heC, hxC⟩ :=
      hsec u t ht0 ht1 hx d hd (hzd.trans_le had)
    let μ : ℝ := 2 * (1 - inner ℝ z d) / ‖d - z‖ ^ 2
    let w : Euc (k + 1) := d - μ • (d - z)
    have hda : d ≠ a := fun h => by rw [← h, real_inner_self_eq_norm_sq, hd] at had; norm_num at had
    have hwa : w ≠ a := fun h => by
      have hi := congr_arg (inner ℝ · d) h
      simp only [w, inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial,
        real_inner_self_eq_norm_sq, hd, one_pow, hzd] at hi
      exact hμ1 (by nlinarith only [hi, had])
    obtain ⟨haC, hqC⟩ : B₀ a ∈ P' ∧ q ∈ P' :=
      hcs.elim (fun ⟨h1, h2⟩ => ⟨h1 ▸ heC.1, h2 ▸ hxC.1⟩) (fun ⟨h1, h2⟩ => ⟨h2 ▸ hxC.1, h1 ▸ heC.1⟩)
    let Q := affineSpan ℝ ({B₀ d, B₀ w, B₀ a} : Set (Euc (N + 1)))
    have hQP : Q ≤ P' := by
      rw [affineSpan_le]; rintro _ (rfl | rfl | rfl); exacts [hdC.1, hwC.1, haC]
    have hfQ : Module.finrank ℝ Q.direction = 2 := le_antisymm
      ((Submodule.finrank_mono (AffineSubspace.direction_le hQP)).trans_eq hdP') (by
        by_contra hlt
        have hq1 : Module.finrank ℝ Q.direction ≤ 1 := by omega
        rw [direction_affineSpan, ← collinear_iff_finrank_le_one] at hq1
        rcases sph_collinear_nontrivial (by rw [mem_sph_iff, B₀.norm_map, hd])
          (by rw [mem_sph_iff, B₀.norm_map, hwn]) (by rw [mem_sph_iff, B₀.norm_map, ha]) hq1
          with h | h | h
        exacts [hwd.symm (B₀.injective h), hda (B₀.injective h), hwa (B₀.injective h)])
    have hQeq : Q = P' := by
      have hdQ : B₀ d ∈ Q := subset_affineSpan ℝ _ (Set.mem_insert _ _)
      rw [← AffineSubspace.mk'_eq hdQ, ← AffineSubspace.mk'_eq hdC.1,
        Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hQP) (hfQ.trans hdP'.symm)]
    have hQW : Q ≤ W₀.toAffineSubspace := by
      rw [affineSpan_le]; rintro _ (rfl | rfl | rfl); exacts [⟨d, rfl⟩, ⟨w, rfl⟩, ⟨a, rfl⟩]
    exact hqW (hQW (hQeq.symm ▸ hqC))
  have hcol : ∀ (u : Euc (k + 1)) (t : ℝ), 0 < t → t < 1 → (hx : E u + t • e ∈ Sph n) →
      ∀ {a b : Euc (k + 1)}, ‖a‖ = 1 → a ≠ b →
      (g ⟨e, heS⟩ : Euc (N + 1)) = B₀ a → (g ⟨E u + t • e, hx⟩ : Euc (N + 1)) = B₀ b →
      ∃ r : ℝ, r ≠ 0 ∧ r • (b - a) + a = (1 / (1 - t)) • u := by
    intro u t ht0 ht1 hx a b ha hab hge hgx
    let z : Euc (k + 1) := (1 / (1 - t)) • u
    have hex : ∃ r : ℝ, r • (b - a) + a = z := by
      by_contra hnot
      obtain ⟨d, hd, hbad, hzad, had⟩ := exists_unit_orth_le (by omega) (b - a) (z - a) a
      have hzd : inner ℝ z d ≤ 0 := by rw [inner_sub_left] at hzad; linarith only [hzad, had]
      obtain ⟨_, _, hμ0, _, _, ⟨P', hdP', rfl, _⟩, hdC, hwC, heC, hxC⟩ :=
        hsec u t ht0 ht1 hx d hd hzd
      rw [hge] at heC; rw [hgx] at hxC
      let μ : ℝ := 2 * (1 - inner ℝ z d) / ‖d - z‖ ^ 2
      have hv1 : B₀ (b - a) ∈ P'.direction := by
        rw [B₀.map_sub]; exact AffineSubspace.vsub_mem_direction hxC.1 heC.1
      have hv2 : B₀ (d - a) ∈ P'.direction := by
        rw [B₀.map_sub]; exact AffineSubspace.vsub_mem_direction hdC.1 heC.1
      have hwd : B₀ (d - z) ∈ P'.direction := by
        have hs := P'.direction.smul_mem μ⁻¹ (AffineSubspace.vsub_mem_direction hdC.1 hwC.1)
        rwa [vsub_eq_sub, B₀.map_sub, B₀.map_smul, sub_sub_cancel, inv_smul_smul₀ hμ0.ne'] at hs
      have hv3 : B₀ (z - a) ∈ P'.direction := by
        rw [show z - a = (d - a) - (d - z) by abel, B₀.map_sub]; exact P'.direction.sub_mem hv2 hwd
      refine not_li3_of_dir2 hdP' hv1 hv2 hv3
        (Fintype.linearIndependent_iff.mpr fun α hα j => ?_)
      rw [Fin.sum_univ_three] at hα
      have hp : α 0 • (b - a) + α 1 • (d - a) + α 2 • (z - a) = 0 :=
        B₀.injective (by simp only [map_add, map_smul, map_zero]; exact hα)
      have h10 : α 1 = 0 := by
        have hi := congr_arg (inner ℝ · d) hp
        simp only [inner_add_left, inner_smul_left, inner_sub_left, starRingEnd_apply, star_trivial,
          inner_zero_left, hbad, hzad, real_inner_self_eq_norm_sq, hd, one_pow] at hi
        nlinarith only [hi, had]
      rw [h10, zero_smul, add_zero] at hp
      have h20 : α 2 = 0 := by
        by_contra h2
        have hs := solve_smul h2 (eq_neg_of_add_eq_zero_right hp)
        rw [smul_neg, smul_smul, ← neg_smul] at hs
        exact hnot ⟨-((α 2)⁻¹ * α 0), (eq_add_of_sub_eq hs).symm⟩
      rw [h20, zero_smul, add_zero] at hp
      have h00 := (smul_eq_zero.mp hp).resolve_right (sub_ne_zero.mpr hab.symm)
      fin_cases j <;> assumption
    rcases hex with ⟨r, hr⟩
    refine ⟨r, fun h0 => ?_, hr⟩
    rw [h0, zero_smul, zero_add] at hr
    have hns : ‖z‖ ^ 2 = (1 + t) / (1 - t) := by
      have h1t : 1 - t ≠ 0 := (sub_pos.mpr ht1).ne'
      simp only [z, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        show ‖u‖ ^ 2 = 1 - t ^ 2 by have := hnorm_ut u t hx; linarith only [this]]
      field_simp; ring
    rw [← hr, ha, one_pow, eq_div_iff (sub_pos.mpr ht1).ne'] at hns; linarith only [hns, ht0]
  have hsame : ∀ (u₁ u₂ : Euc (k + 1)) (t : ℝ), 0 < t → u₁ ≠ u₂ →
      (hx₁ : E u₁ + t • e ∈ Sph n) → (hx₂ : E u₂ + t • e ∈ Sph n) →
      ∀ {a b : Euc (k + 1)}, a ≠ b →
      (g ⟨E u₁ + t • e, hx₁⟩ : Euc (N + 1)) = B₀ a →
      (g ⟨E u₂ + t • e, hx₂⟩ : Euc (N + 1)) = B₀ b →
      ∃ μ₀ : ℝ, b - a = μ₀ • (u₂ - u₁) := by
    intro u₁ u₂ t ht0 hu12 hx₁ hx₂ a b hab hg1 hg2; by_contra hnp
    have hdu : u₂ - u₁ ≠ 0 := sub_ne_zero.mpr hu12.symm
    let v₀ : Euc (k + 1) := ‖u₂ - u₁‖⁻¹ • (u₂ - u₁)
    have hv₀ : ‖v₀‖ = 1 := unit_smul_norm hdu
    obtain ⟨m, hm, hbam, hv₀m, ham⟩ := exists_unit_orth_le (by omega) (b - a) v₀ a
    let d₁ : Euc (k + 1) := (3 / 5 : ℝ) • v₀ + (4 / 5 : ℝ) • m
    let d₂ : Euc (k + 1) := (-(3 / 5 : ℝ)) • v₀ + (4 / 5 : ℝ) • m
    have hd1S : d₁ ∈ Sph k := orth_comb_mem_sph hv₀ hm hv₀m (by norm_num)
    have hd2S : d₂ ∈ Sph k := orth_comb_mem_sph hv₀ hm hv₀m (by norm_num)
    let P := affineSpan ℝ ({E u₁ + t • e, E u₂ + t • e, E d₁} : Set (Euc (n + 1)))
    have h1P : E u₁ + t • e ∈ P := subset_affineSpan ℝ _ (Set.mem_insert _ _)
    have h2P : E u₂ + t • e ∈ P :=
      subset_affineSpan ℝ _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    have hd1P : E d₁ ∈ P := subset_affineSpan ℝ _
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    have hdir : E (u₂ - u₁) ∈ P.direction := by
      simpa only [vsub_eq_sub, E.map_sub, add_sub_add_right_eq_sub] using
        AffineSubspace.vsub_mem_direction h2P h1P
    have hd2P : E d₂ ∈ P := by
      have hv0d : E v₀ ∈ P.direction := by rw [E.map_smul]; exact P.direction.smul_mem _ hdir
      convert AffineSubspace.vadd_mem_of_mem_direction
        (P.direction.smul_mem (-(6 / 5 : ℝ)) hv0d) hd1P using 1
      rw [vadd_eq_add, ← E.map_smul, ← E.map_add]; congr 1; ext i
      simp only [d₁, d₂, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hliP : LinearIndependent ℝ ![E (u₂ - u₁), E d₁ - (E u₁ + t • e)] := by
      rw [Fintype.linearIndependent_iff]; intro α hα j; rw [Fin.sum_univ_two] at hα
      have hi := congr_arg (inner ℝ · e) hα
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, inner_add_left, inner_smul_left,
        inner_sub_left, starRingEnd_apply, star_trivial, inner_zero_left, heO,
        real_inner_self_eq_norm_sq, he, one_pow, mul_one, mul_zero, zero_add, zero_sub] at hi
      have h10 : α 1 = 0 := (mul_eq_zero.mp (by linarith only [hi] : α 1 * t = 0)).resolve_right
        ht0.ne'
      rw [h10, zero_smul, add_zero] at hα
      have h00 := (smul_eq_zero.mp hα).resolve_right fun h =>
        hdu (E.injective (h.trans E.map_zero.symm))
      fin_cases j <;> assumption
    have hfP : Module.finrank ℝ P.direction = 2 := le_antisymm (finrank_triple_direction_le _ _ _)
      (by
        have hsp : Submodule.span ℝ (Set.range ![E (u₂ - u₁), E d₁ - (E u₁ + t • e)]) ≤
            P.direction := by
          rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; fin_cases j
          exacts [hdir, AffineSubspace.vsub_mem_direction hd1P h1P]
        simpa only [finrank_span_eq_card hliP, Fintype.card_fin] using Submodule.finrank_mono hsp)
    obtain ⟨_, ⟨P', hdP', rfl, _⟩, hmap⟩ := hg _ (isRoundSphere_of_mem_pair P hfP h1P h2P hx₁ hx₂
      fun h => hu12 (E.injective (add_right_cancel h)))
    have h1C : B₀ a ∈ P' := hg1 ▸ (hmap ⟨_, hx₁⟩ ⟨h1P, hx₁⟩).1
    have h2C : B₀ b ∈ P' := hg2 ▸ (hmap ⟨_, hx₂⟩ ⟨h2P, hx₂⟩).1
    have hd1C : B₀ d₁ ∈ P' := by
      have := (hmap (isoEmbedSph E ⟨d₁, hd1S⟩) ⟨hd1P, (isoEmbedSph E _).2⟩).1
      rwa [heq ⟨d₁, hd1S⟩] at this
    have hd2C : B₀ d₂ ∈ P' := by
      have := (hmap (isoEmbedSph E ⟨d₂, hd2S⟩) ⟨hd2P, (isoEmbedSph E _).2⟩).1
      rwa [heq ⟨d₂, hd2S⟩] at this
    have hv0P : B₀ v₀ ∈ P'.direction := by
      have hs := P'.direction.smul_mem (5 / 6 : ℝ) (AffineSubspace.vsub_mem_direction hd1C hd2C)
      convert hs using 1
      rw [vsub_eq_sub, ← B₀.map_sub, ← B₀.map_smul]; congr 1; ext i
      simp only [d₁, d₂, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    refine not_li3_of_dir2 (v₀ := B₀ (b - a)) (v₂ := B₀ (d₁ - a)) hdP'
      (by rw [B₀.map_sub]; exact AffineSubspace.vsub_mem_direction h2C h1C)
      hv0P (by rw [B₀.map_sub]; exact AffineSubspace.vsub_mem_direction hd1C h1C)
      (Fintype.linearIndependent_iff.mpr fun α hα j => ?_)
    rw [Fin.sum_univ_three] at hα
    have hp : α 0 • (b - a) + α 1 • v₀ + α 2 • (d₁ - a) = 0 :=
      B₀.injective (by simp only [map_add, map_smul, map_zero]; exact hα)
    have h20 : α 2 = 0 := by
      have hi := congr_arg (inner ℝ · m) hp
      simp only [d₁, inner_add_left, inner_sub_left, inner_smul_left, starRingEnd_apply,
        star_trivial, inner_zero_left, hbam, hv₀m, real_inner_self_eq_norm_sq, hm, one_pow] at hi
      nlinarith only [hi, ham]
    rw [h20, zero_smul, add_zero] at hp
    have h00 : α 0 = 0 := by
      by_contra h0
      have hs := solve_smul h0 (eq_neg_of_add_eq_zero_left hp)
      dsimp only [v₀] at hs; rw [smul_neg, smul_smul, smul_smul, ← neg_smul] at hs
      exact hnp ⟨_, hs⟩
    rw [h00, zero_smul, zero_add] at hp
    have h10 := (smul_eq_zero.mp hp).resolve_right fun h => by
      rw [h, norm_zero] at hv₀; norm_num at hv₀
    fin_cases j <;> assumption
  intro u t ht0 hx
  have hns := hnorm_ut u t hx
  by_cases ht1 : t = 1
  · have hu0 : u = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by rw [ht1] at hns; linarith))
    exact congr_arg g (Subtype.ext (by change E u + t • e = e; simp [hu0, ht1]))
  have hlt : t < 1 := lt_of_le_of_ne (by nlinarith only [hns, sq_nonneg ‖u‖, ht0]) ht1
  have h1t : 1 - t ≠ 0 := (sub_pos.mpr hlt).ne'
  by_cases hgeW : (g ⟨e, heS⟩ : Euc (N + 1)) ∈ W₀
  · rcases hgeW with ⟨a, ha⟩
    have han : ‖a‖ = 1 := iso_preimage_norm B₀ ha
    have hxW : ∀ (u' : Euc (k + 1)) (hx' : E u' + t • e ∈ Sph n),
        ∃ b, ‖b‖ = 1 ∧ (g ⟨E u' + t • e, hx'⟩ : Euc (N + 1)) = B₀ b := fun u' hx' => by
      by_cases hW : (g ⟨E u' + t • e, hx'⟩ : Euc (N + 1)) ∈ W₀
      · rcases hW with ⟨b, hb⟩; exact ⟨b, iso_preimage_norm B₀ hb, hb.symm⟩
      · exact False.elim (hnomix u' t ht0 hlt hx' a han hW (Or.inl ⟨ha.symm, rfl⟩))
    let s : ℝ := Real.sqrt (1 - t ^ 2)
    have hsp : 0 < s := Real.sqrt_pos.mpr (by nlinarith only [ht0, hlt])
    have hssq : s ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (by nlinarith only [ht0, hlt])
    have hmk : ∀ {m : Euc (k + 1)}, ‖m‖ = 1 → E (s • m) + t • e ∈ Sph n := fun hm => by
      rw [E.map_smul]
      exact orth_comb_mem_sph ((E.norm_map _).trans hm) he (heO _) (by linarith only [hssq])
    let κ : ℝ := 1 / (1 - t) * s
    have horth : ∀ (m : Euc (k + 1)) (hm : ‖m‖ = 1), inner ℝ a m = 0 →
        (g ⟨E (s • m) + t • e, hmk hm⟩ : Euc (N + 1)) = B₀ a := fun m hm ham => by
      obtain ⟨bm, hbm, hgbm⟩ := hxW (s • m) (hmk hm); by_contra hne
      have hba : a ≠ bm := fun h => hne (h ▸ hgbm)
      obtain ⟨r, _, hr⟩ := hcol (s • m) t ht0 hlt (hmk hm) han hba ha.symm hgbm
      rw [smul_smul] at hr
      have hrbm : r • bm = (r - 1) • a + κ • m := by
        rw [smul_sub] at hr; ext i
        have := congr_arg (fun y : Euc (k + 1) => y i) hr
        simp only [κ, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at this ⊢
        linarith only [this]
      have hrsq : r ^ 2 = (r - 1) ^ 2 + κ ^ 2 := by
        have h1 := congr_arg (fun y => ‖y‖ ^ 2) hrbm
        simpa only [norm_smul, norm_add_sq_real, inner_smul_left, inner_smul_right,
          starRingEnd_apply, star_trivial, Real.norm_eq_abs, mul_pow, sq_abs, hbm, han, hm, ham,
          one_pow, mul_one, mul_zero, add_zero] using h1
      have hκ2 : κ ^ 2 = (1 + t) / (1 - t) := by
        dsimp only [κ]; rw [mul_pow, hssq]; field_simp; ring
      have hrv : r = 1 / (1 - t) := by
        have h2r : 2 * r = 1 + (1 + t) / (1 - t) := by linarith only [hrsq, hκ2]
        field_simp at h2r ⊢; linarith only [h2r]
      have hbme : bm = t • a + s • m := by
        have := congr_arg ((1 - t) • ·) hrbm
        rw [hrv, smul_add, smul_smul, smul_smul, smul_smul] at this; dsimp only [κ] at this
        rwa [show (1 - t) * (1 / (1 - t)) = 1 by field_simp,
          show (1 - t) * (1 / (1 - t) - 1) = t by field_simp; ring,
          show (1 - t) * (1 / (1 - t) * s) = s by field_simp, one_smul] at this
      obtain ⟨ba, hban, hgba⟩ := hxW (s • a) (hmk han)
      have hbapm : ba = a ∨ ba = -a := by
        by_cases heqa : ba = a
        · exact Or.inl heqa
        · obtain ⟨r', hr'0, hr'⟩ := hcol (s • a) t ht0 hlt (hmk han) han (Ne.symm heqa) ha.symm hgba
          rw [smul_smul] at hr'
          have hlin : ba = (r'⁻¹ * (r' - 1 + κ)) • a := by
            have := solve_smul hr'0 (show r' • ba = (r' - 1 + κ) • a by
              ext i; have := congr_arg (fun y : Euc (k + 1) => y i) hr'
              simp only [κ, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at this ⊢
              linarith only [this])
            rwa [smul_smul] at this
          have hcs : (r'⁻¹ * (r' - 1 + κ)) ^ 2 = 1 := by
            have h1 : ‖ba‖ ^ 2 = 1 := by rw [hban, one_pow]
            simpa only [hlin, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, han, one_pow,
              mul_one] using h1
          rcases sq_eq_one_iff.mp hcs with c1 | c1
          · rw [c1, one_smul] at hlin; exact absurd hlin heqa
          · right; rwa [c1, neg_one_smul] at hlin
      have hma : s • m ≠ s • a := fun h => by
        rw [smul_right_injective _ hsp.ne' h, real_inner_self_eq_norm_sq, han] at ham
        norm_num at ham
      have hbmba : bm ≠ ba := fun h => hsp.ne' (by
        have hi := congr_arg (inner ℝ · m) h
        rcases hbapm with rfl | rfl <;>
          simpa [hbme, inner_add_left, inner_smul_left, ham, real_inner_self_eq_norm_sq,
            hm] using hi)
      obtain ⟨μ₀, hμ₀⟩ := hsame (s • m) (s • a) t ht0 hma (hmk hm) (hmk han) hbmba hgbm hgba
      have hi1 := congr_arg (inner ℝ a) hμ₀; have hi2 := congr_arg (inner ℝ m) hμ₀
      have hma0 : inner ℝ m a = 0 := by rw [real_inner_comm]; exact ham
      rcases hbapm with rfl | rfl <;>
        simp only [hbme, inner_sub_right, inner_neg_right, inner_add_right, inner_smul_right,
          real_inner_self_eq_norm_sq, han, hm, one_pow, mul_one, ham, hma0, mul_zero, add_zero,
          zero_add, neg_zero] at hi1 hi2
      · nlinarith only [hi1, hi2, hssq, ht0, hlt, hsp]
      · nlinarith only [hi1, hi2, hsp, ht0]
    obtain ⟨m, hm, ham, hum⟩ := exists_unit_orth_pair (by omega) a u
    obtain ⟨b, _, hgb⟩ := hxW u hx; apply Subtype.ext; rw [hgb, ← ha]; by_contra hne
    have hab : a ≠ b := fun h => hne (h ▸ rfl)
    obtain ⟨r, hr0, hr⟩ := hcol u t ht0 hlt hx han hab ha.symm hgb
    have hbm0 : inner ℝ (b - a) m = 0 := (mul_eq_zero.mp (by
      have hi := congr_arg (inner ℝ · m) hr
      simpa [inner_add_left, inner_smul_left, ham, hum] using hi)).resolve_left hr0
    have hsmu : s • m ≠ u := fun h => hsp.ne' (by
      have hi := congr_arg (inner ℝ · m) h
      simpa [inner_smul_left, real_inner_self_eq_norm_sq, hm, hum] using hi)
    obtain ⟨μ₀, hμ₀⟩ := hsame (s • m) u t ht0 hsmu (hmk hm) hx hab (horth m hm ham) hgb
    have hi := congr_arg (inner ℝ · m) hμ₀
    simp only [hbm0, inner_smul_left, inner_sub_left, starRingEnd_apply, star_trivial, hum,
      real_inner_self_eq_norm_sq, hm, one_pow, mul_one, zero_sub, mul_neg] at hi
    have hμ0 : μ₀ = 0 := (mul_eq_zero.mp (neg_eq_zero.mp hi.symm)).resolve_right hsp.ne'
    exact hab.symm (sub_eq_zero.mp (by rwa [hμ0, zero_smul] at hμ₀))
  · by_cases hgxW : (g ⟨E u + t • e, hx⟩ : Euc (N + 1)) ∈ W₀
    · rcases hgxW with ⟨b, hb⟩
      exact False.elim (hnomix u t ht0 hlt hx b (iso_preimage_norm B₀ hb) hgeW (Or.inr ⟨rfl,
        hb.symm⟩))
    · exact hone _ _
        (Submodule.add_mem _ (Submodule.mem_sup_left ⟨u, rfl⟩)
          (Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨t, rfl⟩)))
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self e)) hgxW hgeW

private lemma hemisphere_const_and_even {k n N : ℕ} (hk : 2 ≤ k)
    {g : Sph n → Sph N} (hg : IsWeaklyCirclePreserving n N g)
    (E : Euc (k + 1) →ₗᵢ[ℝ] Euc (n + 1)) (B₀ : Euc (k + 1) →ₗᵢ[ℝ] Euc (N + 1))
    (heq : ∀ u : Sph k, g (isoEmbedSph E u) = isoEmbedSph B₀ u)
    {e : Euc (n + 1)} (he : ‖e‖ = 1) (heO : ∀ u : Euc (k + 1), inner ℝ (E u) e = 0)
    (hone : ∀ x₁ x₂ : Sph n,
      (x₁ : Euc (n + 1)) ∈ LinearMap.range E.toLinearMap ⊔ Submodule.span ℝ {e} →
      (x₂ : Euc (n + 1)) ∈ LinearMap.range E.toLinearMap ⊔ Submodule.span ℝ {e} →
      (g x₁ : Euc (N + 1)) ∉ LinearMap.range B₀.toLinearMap →
      (g x₂ : Euc (N + 1)) ∉ LinearMap.range B₀.toLinearMap → g x₁ = g x₂) :
    (∀ (u : Euc (k + 1)) (t : ℝ), 0 < t → (hx : E u + t • e ∈ Sph n) →
      g ⟨E u + t • e, hx⟩ = g ⟨e, mem_sph_iff.mpr he⟩) ∧
    g ⟨-e, neg_mem_sph (mem_sph_iff.mpr he)⟩ = g ⟨e, mem_sph_iff.mpr he⟩ := by
  let W₀ : Submodule ℝ (Euc (N + 1)) := LinearMap.range B₀.toLinearMap
  have heS : e ∈ Sph n := mem_sph_iff.mpr he
  have hneS : -e ∈ Sph n := neg_mem_sph heS
  have heWe : e ∈ LinearMap.range E.toLinearMap ⊔ Submodule.span ℝ {e} :=
    Submodule.mem_sup_right (Submodule.mem_span_singleton_self e)
  have hconst := hemisphere_const hk hg E B₀ heq he heO hone
  refine ⟨hconst, ?_⟩
  have hmerid : ∀ d : Euc (k + 1), ‖d‖ = 1 → ∃ P' : AffineSubspace ℝ (Euc (N + 1)),
      Module.finrank ℝ P'.direction = 2 ∧ B₀ d ∈ P' ∧ -B₀ d ∈ P' ∧
      (g ⟨e, heS⟩ : Euc (N + 1)) ∈ P' ∧ (g ⟨-e, hneS⟩ : Euc (N + 1)) ∈ P' := fun d hd => by
    let M : Submodule ℝ (Euc (n + 1)) := Submodule.span ℝ {E d, e}
    have hfM : Module.finrank ℝ M = 2 := finrank_span_orth_pair ((E.norm_map d).trans hd) he (heO d)
    have hdM : E d ∈ M := Submodule.subset_span (Set.mem_insert _ _)
    have heM : e ∈ M := Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
    obtain ⟨_, ⟨P', hdP', rfl, _⟩, hmap⟩ := hg _ (isRoundSphere_of_mem_pair M.toAffineSubspace
      (by rwa [Submodule.toAffineSubspace_direction]) heM (M.neg_mem heM) heS hneS
      (sph_neg_ne heS).symm)
    have hdS : d ∈ Sph k := mem_sph_iff.mpr hd
    refine ⟨P', hdP', by
        have := (hmap (isoEmbedSph E ⟨d, hdS⟩) ⟨hdM, (isoEmbedSph E _).2⟩).1
        rwa [heq ⟨d, hdS⟩] at this, ?_,
      (hmap ⟨e, heS⟩ ⟨heM, heS⟩).1, (hmap ⟨-e, hneS⟩ ⟨M.neg_mem heM, hneS⟩).1⟩
    have hndM : E (-d) ∈ M := by rw [E.map_neg]; exact M.neg_mem hdM
    have := (hmap (isoEmbedSph E ⟨-d, neg_mem_sph hdS⟩) ⟨hndM, (isoEmbedSph E _).2⟩).1
    rw [heq ⟨-d, neg_mem_sph hdS⟩] at this; change B₀ (-d) ∈ P' at this; rwa [B₀.map_neg] at this
  have hnomix : ∀ a : Euc (k + 1), ‖a‖ = 1 → ∀ {q : Euc (N + 1)}, q ∉ W₀ →
      ∀ P' : AffineSubspace ℝ (Euc (N + 1)), Module.finrank ℝ P'.direction = 2 →
      ∀ d : Euc (k + 1), ‖d‖ = 1 → inner ℝ a d = 0 →
      B₀ d ∈ P' → -B₀ d ∈ P' → B₀ a ∈ P' → q ∈ P' → False := by
    intro a ha q hqW P' hdP' d hd had hdC hndC haC hqC
    let S : Submodule ℝ (Euc (N + 1)) := Submodule.span ℝ {B₀ d, B₀ a}
    have hSP : S ≤ P'.direction := by
      rw [Submodule.span_le]; rintro _ (rfl | rfl)
      exacts [mem_dir_of_anti hdC hndC hdC, mem_dir_of_anti hdC hndC haC]
    have hSeq : S = P'.direction := Submodule.eq_of_le_of_finrank_eq hSP
      ((finrank_span_orth_pair ((B₀.norm_map d).trans hd) ((B₀.norm_map a).trans ha)
        (by rw [B₀.inner_map_map, real_inner_comm]; exact had)).trans hdP'.symm)
    have hSW : S ≤ W₀ := by
      rw [Submodule.span_le]; rintro _ (rfl | rfl); exacts [⟨d, rfl⟩, ⟨a, rfl⟩]
    exact hqW (hSW (hSeq.symm ▸ mem_dir_of_anti hdC hndC hqC))
  by_cases hgeW : (g ⟨e, heS⟩ : Euc (N + 1)) ∈ W₀
  · rcases hgeW with ⟨a, ha⟩; have han := iso_preimage_norm B₀ ha
    by_cases hgnW : (g ⟨-e, hneS⟩ : Euc (N + 1)) ∈ W₀
    · rcases hgnW with ⟨b, hb⟩; have hbn := iso_preimage_norm B₀ hb
      apply Subtype.ext; rw [← ha, ← hb]; by_contra hne
      have hab : a ≠ b := fun h => hne (h ▸ rfl)
      obtain ⟨d₁, hd₁, had₁, hbd₁⟩ := exists_unit_orth_pair (by omega) a b
      obtain ⟨P', hdP', hdC, hndC, heC, hneC⟩ := hmerid d₁ hd₁
      have hba : b = -a := by
        have hdep := not_li3_of_dir2 hdP' (mem_dir_of_anti hdC hndC hdC)
          (mem_dir_of_anti hdC hndC (ha ▸ heC)) (mem_dir_of_anti hdC hndC (hb ▸ hneC))
        rw [Fintype.not_linearIndependent_iff] at hdep; rcases hdep with ⟨α, hα, j₀, hj₀⟩
        rw [Fin.sum_univ_three] at hα
        have hp : α 0 • d₁ + α 1 • a + α 2 • b = 0 :=
          B₀.injective (by simp only [map_add, map_smul, map_zero]; exact hα)
        have h00 : α 0 = 0 := by
          simpa [inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, hd₁, had₁, hbd₁] using
            congr_arg (inner ℝ · d₁) hp
        rw [h00, zero_smul, zero_add] at hp
        have h20 : α 2 ≠ 0 := fun h2 => by
          rw [h2, zero_smul, add_zero] at hp
          have h1 := (smul_eq_zero.mp hp).resolve_right fun h => by
            rw [h, norm_zero] at han; norm_num at han
          fin_cases j₀ <;> contradiction
        have hbl := solve_smul h20 (eq_neg_of_add_eq_zero_right hp)
        rw [smul_neg, smul_smul, ← neg_smul] at hbl
        have hcs : (-((α 2)⁻¹ * α 1)) ^ 2 = 1 := by
          have h1 : ‖b‖ ^ 2 = 1 := by rw [hbn, one_pow]
          simpa only [hbl, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, han, one_pow,
            mul_one] using h1
        rcases sq_eq_one_iff.mp hcs with c1 | c1
        · rw [c1, one_smul] at hbl; exact absurd hbl.symm hab
        · rwa [c1, neg_one_smul] at hbl
      obtain ⟨d₂, hd₂, had₂, hd12⟩ := exists_unit_orth_pair (by omega) a d₁
      let w₁ : Euc (k + 1) := (3 / 5 : ℝ) • d₁ + (4 / 5 : ℝ) • d₂
      let w₂ : Euc (k + 1) := (3 / 5 : ℝ) • d₁ + (-(4 / 5 : ℝ)) • d₂
      have hw1S : w₁ ∈ Sph k := orth_comb_mem_sph hd₁ hd₂ hd12 (by norm_num)
      have hw2S : w₂ ∈ Sph k := orth_comb_mem_sph hd₁ hd₂ hd12 (by norm_num)
      let q₁ : Euc (n + 1) := E ((3 / 5 : ℝ) • d₁) + (4 / 5 : ℝ) • e
      let q₂ : Euc (n + 1) := E ((3 / 5 : ℝ) • d₁) + (4 / 5 : ℝ) • (-e)
      have hq1S : q₁ ∈ Sph n := by
        simpa only [q₁, E.map_smul] using
          orth_comb_mem_sph ((E.norm_map d₁).trans hd₁) he (heO d₁) (by norm_num)
      have hq2S : q₂ ∈ Sph n := by
        simpa only [q₂, E.map_smul, smul_neg, ← neg_smul] using
          orth_comb_mem_sph ((E.norm_map d₁).trans hd₁) he (heO d₁) (by norm_num)
      let K : Submodule ℝ (Euc (n + 1)) := Submodule.span ℝ {E d₂, e}
      let P₂ := AffineSubspace.mk' (E ((3 / 5 : ℝ) • d₁)) K
      have hd2K : E d₂ ∈ K := Submodule.subset_span (Set.mem_insert _ _)
      have heK : e ∈ K := Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
      have hp1P : E w₁ ∈ P₂ := by
        change E w₁ -ᵥ _ ∈ K
        simp only [w₁, vsub_eq_sub, E.map_add, add_sub_cancel_left, E.map_smul]
        exact K.smul_mem _ hd2K
      have hp2P : E w₂ ∈ P₂ := by
        change E w₂ -ᵥ _ ∈ K
        simp only [w₂, vsub_eq_sub, E.map_add, add_sub_cancel_left, E.map_smul]
        exact K.smul_mem _ hd2K
      have hq1P : q₁ ∈ P₂ := by
        change q₁ -ᵥ _ ∈ K; simp only [q₁, vsub_eq_sub, add_sub_cancel_left]; exact K.smul_mem _ heK
      have hq2P : q₂ ∈ P₂ := by
        change q₂ -ᵥ _ ∈ K; simp only [q₂, vsub_eq_sub, add_sub_cancel_left, smul_neg]
        exact K.neg_mem (K.smul_mem _ heK)
      have hq12 : q₁ ≠ q₂ := fun h => by
        have := congr_arg (inner ℝ · e) h
        simp [q₁, q₂, inner_add_left, inner_smul_left, heO, he] at this
        norm_num at this
      obtain ⟨_, ⟨Q₂, hdQ₂, rfl, _⟩, hmap₂⟩ := hg _ (isRoundSphere_of_mem_pair P₂
        (by rw [AffineSubspace.direction_mk']
            exact finrank_span_orth_pair ((E.norm_map d₂).trans hd₂) he (heO d₂))
        hq1P hq2P hq1S hq2S hq12)
      have hspn : Submodule.span ℝ ({-e} : Set (Euc (n + 1))) = Submodule.span ℝ {e} :=
        le_antisymm (by rw [Submodule.span_le, Set.singleton_subset_iff]
                        exact Submodule.neg_mem _ (Submodule.mem_span_singleton_self e))
          (by rw [Submodule.span_le, Set.singleton_subset_iff]
              have h1 : -(-e) ∈ Submodule.span ℝ ({-e} : Set (Euc (n + 1))) :=
                Submodule.neg_mem _ (Submodule.mem_span_singleton_self (-e))
              rwa [neg_neg] at h1)
      have hgq2 : g ⟨q₂, hq2S⟩ = g ⟨-e, hneS⟩ := hemisphere_const hk hg E B₀ heq
        (by rwa [norm_neg]) (fun u => by rw [inner_neg_right, heO u, neg_zero]) (hspn.symm ▸ hone)
        ((3 / 5 : ℝ) • d₁) (4 / 5) (by norm_num) hq2S
      have k1 : B₀ a ∈ Q₂ := by
        have := (hmap₂ ⟨q₁, hq1S⟩ ⟨hq1P, hq1S⟩).1
        rwa [hconst _ (4 / 5) (by norm_num) hq1S, ← ha] at this
      have k2 : -B₀ a ∈ Q₂ := by
        have := (hmap₂ ⟨q₂, hq2S⟩ ⟨hq2P, hq2S⟩).1; rwa [hgq2, ← hb, hba, map_neg] at this
      have k3 : B₀ w₁ ∈ Q₂.direction := mem_dir_of_anti k1 k2
        (heq ⟨w₁, hw1S⟩ ▸ hmap₂ (isoEmbedSph E ⟨w₁, hw1S⟩) ⟨hp1P, (isoEmbedSph E ⟨w₁, hw1S⟩).2⟩).1
      have k4 : B₀ w₂ ∈ Q₂.direction := mem_dir_of_anti k1 k2
        (heq ⟨w₂, hw2S⟩ ▸ hmap₂ (isoEmbedSph E ⟨w₂, hw2S⟩) ⟨hp2P, (isoEmbedSph E ⟨w₂, hw2S⟩).2⟩).1
      have hd1Q : B₀ d₁ ∈ Q₂.direction := by
        convert Q₂.direction.smul_mem (5 / 6 : ℝ) (Q₂.direction.add_mem k3 k4) using 1
        rw [← B₀.map_add, ← B₀.map_smul]; congr 1; ext i
        simp only [w₁, w₂, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have hd2Q : B₀ d₂ ∈ Q₂.direction := by
        convert Q₂.direction.smul_mem (5 / 8 : ℝ) (Q₂.direction.sub_mem k3 k4) using 1
        rw [← B₀.map_sub, ← B₀.map_smul]; congr 1; ext i
        simp only [w₁, w₂, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      exact not_li3_of_dir2 hdQ₂ (mem_dir_of_anti k1 k2 k1) hd1Q hd2Q
        (orth_triple_linIndep ((B₀.norm_map a).trans han) ((B₀.norm_map d₁).trans hd₁)
          ((B₀.norm_map d₂).trans hd₂) ((B₀.inner_map_map _ _).trans had₁)
          ((B₀.inner_map_map _ _).trans had₂) ((B₀.inner_map_map _ _).trans hd12))
    · obtain ⟨d, hd, had, _⟩ := exists_unit_orth_pair (by omega) a 0
      obtain ⟨P', hdP', hdC, hndC, heC, hneC⟩ := hmerid d hd
      exact False.elim (hnomix a han hgnW P' hdP' d hd had hdC hndC (ha ▸ heC) hneC)
  · by_cases hgnW : (g ⟨-e, hneS⟩ : Euc (N + 1)) ∈ W₀
    · rcases hgnW with ⟨b, hb⟩
      obtain ⟨d, hd, hbd, _⟩ := exists_unit_orth_pair (by omega) b 0
      obtain ⟨P', hdP', hdC, hndC, heC, hneC⟩ := hmerid d hd
      exact False.elim (hnomix b (iso_preimage_norm B₀ hb) hgeW P' hdP' d hd hbd hdC hndC
        (hb ▸ hneC) heC)
    · exact hone _ _ (Submodule.neg_mem _ heWe) heWe hgnW hgeW

private lemma perp_pos_comb_two_colors {k n N : ℕ} (hk : 2 ≤ k)
    {g : Sph n → Sph N} (hg : IsWeaklyCirclePreserving n N g)
    (E : Euc (k + 1) →ₗᵢ[ℝ] Euc (n + 1)) (B₀ : Euc (k + 1) →ₗᵢ[ℝ] Euc (N + 1))
    (heq : ∀ u : Sph k, g (isoEmbedSph E u) = isoEmbedSph B₀ u)
    (hconst : ∀ (e : Euc (n + 1)) (he : ‖e‖ = 1), (∀ u, inner ℝ (E u) e = 0) →
      ∀ (u : Euc (k + 1)) (t : ℝ), 0 < t → (hx : E u + t • e ∈ Sph n) →
        g ⟨E u + t • e, hx⟩ = g ⟨e, mem_sph_iff.mpr he⟩)
    {u₁ u₂ u₃ : Euc (n + 1)} (h1 : ‖u₁‖ = 1) (h2 : ‖u₂‖ = 1) (h3 : ‖u₃‖ = 1)
    (ho3 : ∀ u, inner ℝ (E u) u₃ = 0) {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (h12 : g ⟨u₁, mem_sph_iff.mpr h1⟩ ≠ g ⟨u₂, mem_sph_iff.mpr h2⟩)
    (hcomb : u₃ = μ₁ • u₁ + μ₂ • u₂) :
    g ⟨u₃, mem_sph_iff.mpr h3⟩ = g ⟨u₁, mem_sph_iff.mpr h1⟩ ∨
    g ⟨u₃, mem_sph_iff.mpr h3⟩ = g ⟨u₂, mem_sph_iff.mpr h2⟩ := by
  by_contra hnot
  let r₁ : Euc (N + 1) := g ⟨u₁, mem_sph_iff.mpr h1⟩
  let r₂ : Euc (N + 1) := g ⟨u₂, mem_sph_iff.mpr h2⟩
  let r₃ : Euc (N + 1) := g ⟨u₃, mem_sph_iff.mpr h3⟩
  have h12v : r₁ ≠ r₂ := fun h => h12 (Subtype.ext h)
  have h13v : r₁ ≠ r₃ := fun h => hnot (Or.inl (Subtype.ext h.symm))
  have h23v : r₂ ≠ r₃ := fun h => hnot (Or.inr (Subtype.ext h.symm))
  have hkn : 1 ≤ n := by
    have := LinearMap.finrank_le_finrank_of_injective E.injective
    simp only [finrank_euclideanSpace, Fintype.card_fin] at this; omega
  have hball : ∀ w : Sph k, ∃ C', IsRoundSphere N 2 C' ∧
      r₁ ∈ C' ∧ r₂ ∈ C' ∧ r₃ ∈ C' ∧ B₀ w ∈ C' := fun w => by
    let M := μ₁ + μ₂
    have hMp : 0 < M := add_pos hμ₁ hμ₂
    let s := 2 * M / (M ^ 2 + 1)
    have hsp : 0 < s := div_pos (by linarith only [hMp]) (by positivity)
    let z₃ := E ((1 - s * M) • (w : Euc (k + 1))) + s • u₃
    have hz₃S : z₃ ∈ Sph n := by
      rw [show z₃ = (1 - s * M) • E w + s • u₃ by simp only [z₃, E.map_smul]]
      exact orth_comb_mem_sph ((E.norm_map w).trans (sph_norm w)) h3 (ho3 w)
        (by dsimp only [s]; field_simp; ring)
    let P := affineSpan ℝ ({E w, u₁, u₂} : Set (Euc (n + 1)))
    have hwP : E w ∈ P := subset_affineSpan ℝ _ (Set.mem_insert _ _)
    have h1P : u₁ ∈ P := subset_affineSpan ℝ _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    have h2P : u₂ ∈ P := subset_affineSpan ℝ _
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    have hz₃P : z₃ ∈ P := by
      convert AffineMap.lineMap_mem (s * M) hwP (AffineMap.lineMap_mem (μ₂ / M) h1P h2P) using 1
      have := hMp.ne'
      simp only [z₃, M, hcomb, AffineMap.lineMap_apply_module', E.map_smul, smul_add, smul_smul]
      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      field_simp; ring
    obtain ⟨C, hC, hsub⟩ := exists_roundCircle_of_subspace hkn P (finrank_triple_direction_le _ _ _)
      h1P (mem_sph_iff.mpr h1) h2P (mem_sph_iff.mpr h2) fun e => h12 (congr_arg g (Subtype.ext e))
    obtain ⟨C', hC', hmap⟩ := hg C hC
    exact ⟨C', hC', hmap _ (hsub ⟨h1P, mem_sph_iff.mpr h1⟩),
      hmap _ (hsub ⟨h2P, mem_sph_iff.mpr h2⟩),
      by dsimp only [r₃]; rw [← hconst u₃ h3 ho3 _ s hsp hz₃S]
         exact hmap ⟨z₃, hz₃S⟩ (hsub ⟨hz₃P, hz₃S⟩),
      by have := hmap (isoEmbedSph E w) (hsub ⟨hwP, (isoEmbedSph E w).2⟩); rwa [heq w] at this⟩
  let b : Fin 3 → Euc (k + 1) := fun j => EuclideanSpace.single ⟨j.val, by omega⟩ 1
  obtain ⟨C₀, hC₀, h01, h02, h03, hb0⟩ := hball ⟨b 0, stdBasis_mem_sph _⟩
  have hall : ∀ w : Sph k, B₀ w ∈ C₀ := fun w => by
    obtain ⟨Cw, hCw, w1, w2, w3, hw⟩ := hball w
    rwa [← unique_roundCircle_of_three hCw hC₀ h12v h13v h23v w1 w2 w3 h01 h02 h03]
  rcases hC₀ with ⟨Q, hdQ, rfl, _⟩
  have hnb0 : -B₀ (b 0) ∈ Q := by
    have := (hall ⟨-b 0, neg_mem_sph (stdBasis_mem_sph _)⟩).1; rwa [B₀.map_neg] at this
  have hbn : ∀ j, ‖B₀ (b j)‖ = 1 := fun j => by simp [b]
  have hbo : ∀ i j : Fin 3, i ≠ j → inner ℝ (B₀ (b i)) (B₀ (b j)) = 0 := fun i j hij => by
    rw [B₀.inner_map_map]
    simp [b, EuclideanSpace.inner_single_left, Fin.val_ne_of_ne hij.symm]
  exact not_li3_of_dir2 hdQ (mem_dir_of_anti hb0.1 hnb0 hb0.1)
    (mem_dir_of_anti hb0.1 hnb0 (hall ⟨b 1, stdBasis_mem_sph _⟩).1)
    (mem_dir_of_anti hb0.1 hnb0 (hall ⟨b 2, stdBasis_mem_sph _⟩).1)
    (orth_triple_linIndep (hbn 0) (hbn 1) (hbn 2) (hbo 0 1 (by omega))
      (hbo 0 2 (by omega)) (hbo 1 2 (by omega)))

private lemma projective_two_color_card_le {m : ℕ} (U : Submodule ℝ (Euc m)) {α : Type*}
    (col : {v : Euc m // v ∈ U ∧ ‖v‖ = 1} → α)
    (heven : ∀ v : {v : Euc m // v ∈ U ∧ ‖v‖ = 1},
      col ⟨-v.1, U.neg_mem v.2.1, by rw [norm_neg]; exact v.2.2⟩ = col v)
    (hcomb : ∀ (v₁ v₂ v₃ : {v : Euc m // v ∈ U ∧ ‖v‖ = 1}) (μ₁ μ₂ : ℝ),
      0 < μ₁ → 0 < μ₂ → col v₁ ≠ col v₂ → v₃.1 = μ₁ • v₁.1 + μ₂ • v₂.1 →
      col v₃ = col v₁ ∨ col v₃ = col v₂) :
    ∃ F : Finset α, F.card ≤ Module.finrank ℝ U ∧ ∀ v, col v ∈ F := by
  classical
  let d := Module.finrank ℝ U
  let mkU : ∀ (w : Euc m), w ∈ U → w ≠ 0 → {v : Euc m // v ∈ U ∧ ‖v‖ = 1} :=
    fun w hw h0 => ⟨‖w‖⁻¹ • w, U.smul_mem _ hw, unit_smul_norm h0⟩
  have hno : ¬∃ f : Fin (d + 1) → {v : Euc m // v ∈ U ∧ ‖v‖ = 1},
      Function.Injective (col ∘ f) := by
    rintro ⟨f, hinj⟩
    have hsm : ∀ (j : Fin (d + 1)) {s : ℝ} (hs : s ≠ 0) (hU : s • (f j).1 ∈ U)
        (h0 : s • (f j).1 ≠ 0), col (mkU (s • (f j).1) hU h0) = col (f j) := by
      intro j s hs hU h0
      have hn : ‖s • (f j).1‖ = |s| := by rw [norm_smul, Real.norm_eq_abs, (f j).2.2, mul_one]
      rcases lt_or_gt_of_ne hs with h | h
      · rw [← heven (f j)]; exact congr_arg col (Subtype.ext (by
          change ‖s • (f j).1‖⁻¹ • (s • (f j).1) = -(f j).1
          rw [hn, abs_of_neg h, smul_smul, inv_neg, neg_mul, inv_mul_cancel₀ hs, neg_one_smul]))
      · exact congr_arg col (Subtype.ext (by
          change ‖s • (f j).1‖⁻¹ • (s • (f j).1) = (f j).1
          rw [hn, abs_of_pos h, smul_smul, inv_mul_cancel₀ hs, one_smul]))
    have hsumU : ∀ (J : Finset (Fin (d + 1))) (c : Fin (d + 1) → ℝ),
        ∑ j ∈ J, c j • (f j).1 ∈ U := fun J c => U.sum_mem fun j _ => U.smul_mem _ (f j).2.1
    have hspan : ∀ (J : Finset (Fin (d + 1))) (c : Fin (d + 1) → ℝ),
        J.Nonempty → (∀ j ∈ J, c j ≠ 0) → (hw : ∑ j ∈ J, c j • (f j).1 ≠ 0) →
        ∃ j ∈ J, col (mkU _ (hsumU J c) hw) = col (f j) := by
      intro J; refine Finset.induction_on J (fun _ h => (Finset.not_nonempty_empty h).elim) ?_
      intro a J' haJ ih c _ hc hw
      have hca : c a ≠ 0 := hc a (Finset.mem_insert_self a J')
      let w' := ∑ j ∈ J', c j • (f j).1
      have hwe : ∑ j ∈ insert a J', c j • (f j).1 = c a • (f a).1 + w' := Finset.sum_insert haJ
      by_cases hw'0 : w' = 0
      · have he1 : ∑ j ∈ insert a J', c j • (f j).1 = c a • (f a).1 := by rw [hwe, hw'0, add_zero]
        refine ⟨a, Finset.mem_insert_self a J', ?_⟩
        rw [← hsm a hca (U.smul_mem _ (f a).2.1) (he1 ▸ hw)]
        exact congr_arg col (Subtype.ext (by dsimp only [mkU]; rw [he1]))
      · have hne : J'.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun e =>
          hw'0 (by simp [w', e])
        obtain ⟨b, hbJ, hcb⟩ := ih c hne (fun j hj => hc j (Finset.mem_insert_of_mem hj)) hw'0
        have hca0 : c a • (f a).1 ≠ 0 :=
          smul_ne_zero hca fun e => by have := (f a).2.2; simp [e] at this
        let va := mkU (c a • (f a).1) (U.smul_mem _ (f a).2.1) hca0
        have hcva : col va = col (f a) := hsm a hca (U.smul_mem _ (f a).2.1) hca0
        let vw' := mkU w' (hsumU J' c) hw'0
        set w := ∑ j ∈ insert a J', c j • (f j).1
        have hwp : 0 < ‖w‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hw)
        have hca_n : 0 < ‖c a • (f a).1‖ := norm_pos_iff.mpr
          (smul_ne_zero hca fun e => by have := (f a).2.2; simp [e] at this)
        have hcomb_w : (mkU w (hsumU _ c) hw).1 =
            (‖w‖⁻¹ * ‖c a • (f a).1‖) • va.1 + (‖w‖⁻¹ * ‖w'‖) • vw'.1 := by
          dsimp only [mkU, va, vw']
          have hs1 : (‖w‖⁻¹ * ‖c a • (f a).1‖) • (‖c a • (f a).1‖⁻¹ • (c a • (f a).1)) =
              ‖w‖⁻¹ • (c a • (f a).1) := by
            rw [smul_smul, mul_assoc, mul_inv_cancel₀ hca_n.ne', mul_one]
          have hs2 : (‖w‖⁻¹ * ‖w'‖) • (‖w'‖⁻¹ • w') = ‖w‖⁻¹ • w' := by
            rw [smul_smul, mul_assoc, mul_inv_cancel₀ (norm_pos_iff.mpr hw'0).ne', mul_one]
          rw [hs1, hs2, ← smul_add, ← hwe]
        rcases hcomb va vw' _ _ _ (mul_pos hwp hca_n) (mul_pos hwp (norm_pos_iff.mpr hw'0))
          (fun e => haJ ((hinj (hcva.symm.trans (e.trans hcb))) ▸ hbJ)) hcomb_w with h1 | h2
        exacts [⟨a, Finset.mem_insert_self a J', h1.trans hcva⟩,
          ⟨b, Finset.mem_insert_of_mem hbJ, h2.trans hcb⟩]
    have hdep : ¬LinearIndependent ℝ (fun i : Fin (d + 1) => (⟨(f i).1, (f i).2.1⟩ : U)) :=
      fun hli => by have := hli.fintype_card_le_finrank; rw [Fintype.card_fin] at this; omega
    rw [Fintype.not_linearIndependent_iff] at hdep; rcases hdep with ⟨α, hα, i₀, hi₀⟩
    have hsum : ∑ i, α i • (f i).1 = 0 := by
      simpa [AddSubmonoidClass.coe_finsetSum] using congr_arg Subtype.val hα
    let J := (Finset.univ.erase i₀).filter fun j => α j ≠ 0
    have hfi : (f i₀).1 = ∑ j ∈ J, (-(α i₀)⁻¹ * α j) • (f j).1 := by
      have hsp := Finset.add_sum_erase Finset.univ (fun i => α i • (f i).1) (Finset.mem_univ i₀)
      rw [hsum, ← Finset.sum_subset (Finset.filter_subset _ _) fun j hj hjn => by
        have : α j = 0 := by by_contra h; exact hjn (Finset.mem_filter.mpr ⟨hj, h⟩)
        rw [this, zero_smul]] at hsp
      have hs := solve_smul hi₀ (eq_neg_of_add_eq_zero_left hsp)
      rw [← Finset.sum_neg_distrib, Finset.smul_sum] at hs; rw [hs]
      exact Finset.sum_congr rfl fun j _ => by rw [smul_neg, smul_smul, ← neg_smul, neg_mul]
    have hfi0 : (f i₀).1 ≠ 0 := fun e => by have := (f i₀).2.2; simp [e] at this
    obtain ⟨j, hjJ, hcj⟩ := hspan J _ (Finset.nonempty_iff_ne_empty.mpr fun e =>
        hfi0 (by rw [hfi, e, Finset.sum_empty]))
      (fun j hj => mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hi₀)) (Finset.mem_filter.mp hj).2)
      (hfi ▸ hfi0)
    have hmk : mkU _ (hsumU J _) (hfi ▸ hfi0) = f i₀ := Subtype.ext (by
      dsimp only [mkU]; rw [← hfi, (f i₀).2.2, inv_one, one_smul])
    rw [hmk] at hcj; exact (Finset.mem_erase.mp (Finset.mem_filter.mp hjJ).1).1 (hinj hcj).symm
  have hle : ∀ t : Finset α, (t : Set α) ⊆ Set.range col → t.card ≤ d := fun t ht => by
    by_contra hgt
    obtain ⟨s, hst, hsc⟩ := Finset.exists_subset_card_eq (by omega : d + 1 ≤ t.card)
    let eqv : Fin (d + 1) ≃ s := (Fintype.equivFinOfCardEq (by simp [hsc])).symm
    choose f hf using fun i => ht (hst (eqv i).2)
    exact hno ⟨f, fun i j h => eqv.injective (Subtype.ext (by
      dsimp only [Function.comp_apply] at h; rwa [hf i, hf j] at h))⟩
  have hfin : (Set.range col).Finite := by
    by_contra hinf
    obtain ⟨t, ht, htc⟩ := Set.Infinite.exists_subset_card_eq hinf (d + 1)
    have := hle t ht; omega
  exact ⟨hfin.toFinset, hle _ fun _ h => hfin.mem_toFinset.mp h, fun v => hfin.mem_toFinset.mpr ⟨v,
    rfl⟩⟩

/-- Arbitrary-codimension classification of weakly circle-preserving maps between spheres:
for `1 < n <= N`, every map `f : S^n -> S^N` (with no regularity, injectivity, or surjectivity
hypothesis) carrying every round circle into some round circle and whose range contains `n + 3`
distinct points with no `n + 2` contained in a single round `(n - 1)`-sphere of `S^N` is a
Mobius embedding. -/
theorem weakly_circle_preserving_into_sphere (n N : ℕ) (hn : 1 < n) (hN : n ≤ N)
    (f : Sph n → Sph N) (hf : IsWeaklyCirclePreserving n N f)
    (hgp : HasGeneralPositionRange n N f) :
    IsMobiusEmbedding n N f := by
  classical
  obtain ⟨S₂, hS₂, q, hqi, hqm, hqgp⟩ := exists_twoSphere_circularGP n N hn hN f hf hgp
  obtain ⟨A₂, M₀, hM₀, hS₂eq⟩ := roundSphere_isometric_param (k := 2) hS₂
  let f' : Sph n → Sph N := f ∘ M₀
  have hf' := wcp_comp_mobius_left hf hM₀
  have hgp' := gp_comp_mobius_left hgp hM₀
  refine isMobiusEmbedding_comp_left hM₀ ?_
  have hbase : ∃ E : Euc 3 →ₗᵢ[ℝ] Euc (n + 1), IsMobiusEmbedding 2 N (f' ∘ isoEmbedSph E) := by
    refine ⟨A₂, weakly_circle_preserving_twoSphere N (by omega) _ (wcp_comp_isoEmbed hf' A₂)
      ⟨q, hqi, fun i => ?_, hqgp⟩⟩
    rcases hqm i with ⟨x, hxS, hfx⟩; rw [hS₂eq] at hxS; rcases hxS with ⟨y, ⟨⟨z, hz⟩, hyS⟩, hyx⟩
    have hzS : z ∈ Sph 2 := by rw [mem_sph_iff, ← A₂.norm_map, hz, mem_sph_iff.mp hyS]
    refine ⟨⟨z, hzS⟩, ?_⟩
    rw [show x = M₀ (isoEmbedSph A₂ ⟨z, hzS⟩) from
      Subtype.ext ((show y = isoEmbedSph A₂ ⟨z, hzS⟩ from Subtype.ext hz.symm) ▸ hyx.symm)] at hfx
    exact hfx
  have hstep : ∀ k, 2 ≤ k → k < n →
      (∃ E : Euc (k + 1) →ₗᵢ[ℝ] Euc (n + 1), IsMobiusEmbedding k N (f' ∘ isoEmbedSph E)) →
      ∃ E' : Euc (k + 2) →ₗᵢ[ℝ] Euc (n + 1),
        IsMobiusEmbedding (k + 1) N (f' ∘ isoEmbedSph E') := by
    intro k hk hkn ⟨E, hEmb⟩; obtain ⟨B₀, M, hM, hnorm⟩ := isMobiusEmbedding_normalize hEmb
    let g : Sph n → Sph N := M ∘ f'
    have hgeq : ∀ u : Sph k, g (isoEmbedSph E u) = isoEmbedSph B₀ u := hnorm
    have hg := wcp_comp_mobius_right hf' hM
    let W : Submodule ℝ (Euc (n + 1)) := LinearMap.range E.toLinearMap
    let W₀ : Submodule ℝ (Euc (N + 1)) := LinearMap.range B₀.toLinearMap
    have hhv : ∀ (u : Euc (k + 1)) (t : ℝ), headVec (splitVec u t) = u := fun u t => by
      ext i; exact splitVec_castSucc u t i
    by_cases htwo : ∃ (e : Euc (n + 1)) (he : ‖e‖ = 1) (ho : ∀ u, inner ℝ (E u) e = 0)
        (z₁ z₂ : Sph (k + 1)), let E' := extendIsoWithUnit E e he ho
        g (isoEmbedSph E' z₁) ≠ g (isoEmbedSph E' z₂) ∧
        (g (isoEmbedSph E' z₁) : Euc (N + 1)) ∉ W₀ ∧ (g (isoEmbedSph E' z₂) : Euc (N + 1)) ∉ W₀
    · rcases htwo with ⟨e, he, ho, z₁, z₂, hz12, hz1W, hz2W⟩
      let E' := extendIsoWithUnit E e he ho
      refine ⟨E', isMobiusEmbedding_comp_right hM
        (twoPoint_lift (by omega) (by omega) (wcp_comp_isoEmbed hg E') B₀ (fun u => ?_)
          hz12 hz1W hz2W)⟩
      dsimp only [Function.comp_apply]; rw [← hgeq u]; apply congr_arg g; apply Subtype.ext
      change E (headVec (splitVec (u : Euc (k + 1)) 0)) +
        (splitVec (u : Euc (k + 1)) 0) (Fin.last (k + 1)) • e = E u
      rw [hhv, splitVec_last, zero_smul, add_zero]
    · exfalso
      have hone : ∀ (e : Euc (n + 1)), ‖e‖ = 1 → (∀ u, inner ℝ (E u) e = 0) →
          ∀ x₁ x₂ : Sph n, (x₁ : Euc (n + 1)) ∈ W ⊔ Submodule.span ℝ {e} →
          (x₂ : Euc (n + 1)) ∈ W ⊔ Submodule.span ℝ {e} →
          (g x₁ : Euc (N + 1)) ∉ W₀ → (g x₂ : Euc (N + 1)) ∉ W₀ → g x₁ = g x₂ := by
        intro e he ho x₁ x₂ hx₁ hx₂ hg1 hg2; by_contra hne
        let E' := extendIsoWithUnit E e he ho
        have hpre : ∀ x : Sph n, (x : Euc (n + 1)) ∈ W ⊔ Submodule.span ℝ {e} →
            ∃ z : Sph (k + 1), isoEmbedSph E' z = x := fun x hx => by
          rcases Submodule.mem_sup.mp hx with ⟨_, ⟨u, rfl⟩, _, hte, hsum⟩
          rcases Submodule.mem_span_singleton.mp hte with ⟨t, rfl⟩
          have hE' : E' (splitVec u t) = x := by
            rw [← hsum]; change E (headVec (splitVec u t)) + (splitVec u t) _ • e = _
            rw [hhv, splitVec_last]; rfl
          exact ⟨⟨splitVec u t, by rw [mem_sph_iff, ← E'.norm_map, hE', sph_norm]⟩, Subtype.ext hE'⟩
        obtain ⟨z₁, rfl⟩ := hpre x₁ hx₁; obtain ⟨z₂, rfl⟩ := hpre x₂ hx₂
        exact htwo ⟨e, he, ho, z₁, z₂, hne, hg1, hg2⟩
      have hoiff : ∀ e, e ∈ Wᗮ ↔ ∀ u, inner ℝ (E u) e = 0 := fun e =>
        ⟨fun h u => (Submodule.mem_orthogonal W e).mp h _ ⟨u, rfl⟩,
         fun h => (Submodule.mem_orthogonal W e).mpr (by rintro _ ⟨u, rfl⟩; exact h u)⟩
      have hce := fun e : {v : Euc (n + 1) // v ∈ Wᗮ ∧ ‖v‖ = 1} =>
        hemisphere_const_and_even hk hg E B₀ hgeq e.2.2 ((hoiff _).mp e.2.1)
          (hone e.1 e.2.2 ((hoiff _).mp e.2.1))
      obtain ⟨F, hFc, hFm⟩ := projective_two_color_card_le Wᗮ
        (fun v => (g ⟨v.1, mem_sph_iff.mpr v.2.2⟩ : Euc (N + 1)))
        (fun v => congr_arg Subtype.val (hce v).2)
        (fun v₁ v₂ v₃ μ₁ μ₂ hμ₁ hμ₂ hcne hcomb =>
          (perp_pos_comb_two_colors hk hg E B₀ hgeq (fun e he ho => (hce ⟨e, (hoiff e).mpr ho,
            he⟩).1)
            v₁.2.2 v₂.2.2 v₃.2.2 ((hoiff _).mp v₃.2.1) hμ₁ hμ₂
            (fun h => hcne (congr_arg Subtype.val h)) hcomb).imp
            (congr_arg Subtype.val) (congr_arg Subtype.val))
      have hfWp : F.card ≤ n - k := hFc.trans (by
        have hs := Submodule.finrank_add_finrank_orthogonal W
        have hf : Module.finrank ℝ W = k + 1 := by
          simpa only [finrank_euclideanSpace, Fintype.card_fin] using
            LinearMap.finrank_range_of_inj E.injective
        rw [finrank_euclideanSpace, Fintype.card_fin, hf] at hs; omega)
      have hrng : ∀ x : Sph n, (g x : Euc (N + 1)) ∈ W₀ ∨ (g x : Euc (N + 1)) ∈ F := fun x => by
        rcases Submodule.starProjection_apply_mem W (x : Euc (n + 1)) with ⟨u, hu⟩
        let vx : Euc (n + 1) := x - W.starProjection x
        by_cases hv0 : vx = 0
        · left
          have hxe : (x : Euc (n + 1)) = E u := (sub_eq_zero.mp hv0).trans hu.symm
          have huS : u ∈ Sph k := by rw [mem_sph_iff, ← E.norm_map, ← hxe, sph_norm]
          rw [show x = isoEmbedSph E ⟨u, huS⟩ from Subtype.ext hxe, hgeq ⟨u, huS⟩]
          exact ⟨u, rfl⟩
        · right
          let ev : {v : Euc (n + 1) // v ∈ Wᗮ ∧ ‖v‖ = 1} :=
            ⟨‖vx‖⁻¹ • vx, Wᗮ.smul_mem _ (Submodule.sub_starProjection_mem_orthogonal _),
              unit_smul_norm hv0⟩
          have hxd : E u + ‖vx‖ • ev.1 = x := by
            dsimp only [ev, vx]
            have hu' : E u = W.starProjection x := hu
            rw [smul_inv_smul₀ (norm_pos_iff.mpr hv0).ne', hu', add_sub_cancel]
          have hgx := (hce ev).1 u ‖vx‖ (norm_pos_iff.mpr hv0) (hxd.symm ▸ x.2)
          rw [show (⟨E u + ‖vx‖ • ev.1, hxd.symm ▸ x.2⟩ : Sph n) = x from Subtype.ext hxd] at hgx
          exact congr_arg Subtype.val hgx ▸ hFm ev
      rcases gp_comp_mobius_right hgp' hM with ⟨p, hpi, hpr, hpno⟩
      let I := Finset.univ.filter fun i : Fin (n + 3) => (p i : Euc (N + 1)) ∉ W₀
      have hIF : I.card ≤ n - k := (le_trans (by
        rw [← Finset.card_image_of_injOn fun i _ j _ h => hpi (Subtype.ext h)]
        refine Finset.card_le_card fun _ hy => ?_
        rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
        rcases hpr i with ⟨x, hx⟩
        rw [← hx]
        have hni : (p i : Euc (N + 1)) ∉ W₀ := (Finset.mem_filter.mp hi).2
        exact (hrng x).resolve_left (by rwa [congr_arg Subtype.val hx])) hfWp)
      obtain ⟨i₀, hJc⟩ : ∃ i₀ : Fin (n + 3), (I.erase i₀).card ≤ n - k - 1 := by
        rcases I.eq_empty_or_nonempty with hIe | ⟨i₀, hi₀⟩
        · exact ⟨0, by simp [hIe]⟩
        · exact ⟨i₀, by rw [Finset.card_erase_of_mem hi₀]; omega⟩
      let S := (I.erase i₀).image fun j => (p j : Euc (N + 1))
      let U : Submodule ℝ (Euc (N + 1)) := W₀ ⊔ Submodule.span ℝ (S : Set (Euc (N + 1)))
      have hfU : Module.finrank ℝ U ≤ n := (finrank_sup_le' W₀ _).trans (by
        have hf0 : Module.finrank ℝ W₀ = k + 1 := by
          simpa only [finrank_euclideanSpace, Fintype.card_fin] using
            LinearMap.finrank_range_of_inj B₀.injective
        have hfs := (finrank_span_finset_le S).trans Finset.card_image_le
        rw [hf0]; exact (add_le_add_right hfs _).trans (by omega))
      obtain ⟨Q, hUQ, hfQ⟩ := exists_affineSubspace_of_le U.toAffineSubspace (d := n)
        ⟨0, U.zero_mem⟩ (by rwa [Submodule.toAffineSubspace_direction]) (by omega)
      have hallQ : ∀ j, j ≠ i₀ → (p j : Euc (N + 1)) ∈ Q := fun j hj => hUQ (by
        by_cases hjW : (p j : Euc (N + 1)) ∈ W₀
        · exact Submodule.mem_sup_left hjW
        · exact Submodule.mem_sup_right (Submodule.subset_span (Finset.mem_coe.mpr
            (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr
              ⟨hj, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjW⟩⟩)))))
      obtain ⟨j₁, hj₁, j₂, hj₂, h12⟩ := Finset.one_lt_card.mp (by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
        omega : 1 < (Finset.univ.erase i₀).card)
      exact hpno i₀ ⟨_, isRoundSphere_of_mem_pair Q hfQ (hallQ j₁ (Finset.mem_erase.mp hj₁).1)
        (hallQ j₂ (Finset.mem_erase.mp hj₂).1) (p j₁).2 (p j₂).2
        (fun h => h12 (hpi (Subtype.ext h))), fun j hj => ⟨hallQ j hj, (p j).2⟩⟩
  have hind : ∀ s, 2 + s ≤ n → ∃ E : Euc (2 + s + 1) →ₗᵢ[ℝ] Euc (n + 1),
      IsMobiusEmbedding (2 + s) N (f' ∘ isoEmbedSph E) := fun s => by
    induction s with
    | zero => exact fun _ => hbase
    | succ s ih => exact fun hs => hstep (2 + s) (by omega) (by omega) (ih (by omega))
  obtain ⟨En, hEn⟩ := hind (n - 2) (by omega)
  rcases (show ∀ m, m = n → ∀ Em : Euc (m + 1) →ₗᵢ[ℝ] Euc (n + 1),
      IsMobiusEmbedding m N (f' ∘ isoEmbedSph Em) → IsMobiusEmbedding n N f' from by
    rintro m rfl Em hEm
    let Eeq : Euc (m + 1) ≃ₗᵢ[ℝ] Euc (m + 1) :=
      { LinearEquiv.ofBijective Em.toLinearMap
          ⟨Em.injective, LinearMap.injective_iff_surjective.mp Em.injective⟩ with
        norm_map' := Em.norm_map }
    exact isMobiusEmbedding_comp_left (isMobius_linIso Eeq) hEm) (2 + (n - 2)) (by omega) En hEn
    with ⟨A, G, hG, hfg⟩
  exact ⟨A, G, hG, hfg⟩

/-- Resolution of MathOverflow question 117659: for every integer `n > 1`, every mapping
`f : S^n -> S^n` that maps every round circle into some round circle and whose range contains
`n + 3` distinct points with no `n + 2` contained in a single round `(n - 1)`-sphere is a
Mobius transformation of `S^n`. -/
theorem mathoverflow_117659 :
    ∀ (n : ℕ), 1 < n → ∀ (f : Sph n → Sph n),
      (∀ C : Set (EuclideanSpace ℝ (Fin (n + 1))), IsRoundSphere n 2 C →
        ∃ C' : Set (EuclideanSpace ℝ (Fin (n + 1))), IsRoundSphere n 2 C' ∧
          ∀ x : Sph n, (x : EuclideanSpace ℝ (Fin (n + 1))) ∈ C →
            ((f x : Sph n) : EuclideanSpace ℝ (Fin (n + 1))) ∈ C') →
      (∃ p : Fin (n + 3) → Sph n, Function.Injective p ∧ (∀ i, p i ∈ Set.range f) ∧
        ∀ i : Fin (n + 3), ¬ ∃ T : Set (EuclideanSpace ℝ (Fin (n + 1))), IsRoundSphere n n T ∧
          ∀ j : Fin (n + 3), j ≠ i → ((p j : Sph n) : EuclideanSpace ℝ (Fin (n + 1))) ∈ T) →
      IsMobius n f := fun n hn f hf hgp =>
  (isMobiusEmbedding_self_iff n f).mp
    (weakly_circle_preserving_into_sphere n n hn (le_refl n) f hf hgp)

private lemma exists_roundSphere_through {n d : ℕ} (hd : 2 ≤ d) (hdn : d ≤ n) (y : Sph n) :
    ∃ S' : Set (Euc (n + 1)), IsRoundSphere n d S' ∧ (y : Euc (n + 1)) ∈ S' := by
  obtain ⟨_, ⟨Rc, hfRc, rfl, z₁, hz₁, z₂, hz₂, h12⟩, h0, _, _⟩ :=
    exists_roundCircle_of_triple (by omega) y.2 (neg_mem_sph y.2) (sph_neg_ne y.2).symm y.2
  obtain ⟨Q, hQ, hfQ⟩ := exists_affineSubspace_of_le Rc (d := d) ⟨z₁, hz₁.1⟩
    (hfRc ▸ hd) (by omega)
  exact ⟨_, isRoundSphere_of_mem_pair Q hfQ (hQ hz₁.1) (hQ hz₂.1) hz₁.2 hz₂.2 h12, hQ h0.1, y.2⟩

/-- Weakly hypersphere-preserving maps on `S^n` (`n > 1`) under the same `(n + 3)`-point
general-position hypothesis are Mobius transformations. -/
theorem weakly_hypersphere_preserving_isMobius (n : ℕ) (hn : 1 < n) (f : Sph n → Sph n)
    (hf : IsWeaklyHyperspherePreserving n f) (hgp : HasGeneralPositionRange n n f) :
    IsMobius n f := by
  have hdesc : ∀ s, 2 ≤ n - s → ∀ S, IsRoundSphere n (n - s) S →
      ∃ S', IsRoundSphere n (n - s) S' ∧ ∀ x : Sph n, (x : Euc (n + 1)) ∈ S →
        (f x : Euc (n + 1)) ∈ S' := fun s => by
    induction s with
    | zero => intro _ S hS; simpa only [Nat.sub_zero] using hf S (by simpa using hS)
    | succ s ih =>
      rintro hs _ ⟨P, hfP, rfl, x₁, hx₁, x₂, hx₂, hx12⟩
      let d := n - (s + 1)
      change Module.finrank ℝ P.direction = d at hfP
      have ih' := (show n - s = d + 1 by omega) ▸ ih (by omega)
      obtain ⟨P₁, hPP₁, hfP₁⟩ := exists_affineSubspace_of_le P (d := d + 1) ⟨x₁, hx₁.1⟩
        (by rw [hfP]; omega) (by omega)
      obtain ⟨_, ⟨Q₁, hfQ₁, rfl, _⟩, hmap₁⟩ :=
        ih' _ (isRoundSphere_of_mem_pair P₁ hfP₁ (hPP₁ hx₁.1) (hPP₁ hx₂.1) hx₁.2 hx₂.2 hx12)
      rcases hgp with ⟨p, hpi, hpr, hpno⟩
      obtain ⟨i₀, hi₀⟩ : ∃ i₀, (p i₀ : Euc (n + 1)) ∉ Q₁ := by
        by_contra hall; have ha : ∀ i, (p i : Euc (n + 1)) ∈ Q₁ := fun i =>
          by_contra fun h => hall ⟨i, h⟩
        obtain ⟨Qn, hQn, hfQn⟩ := exists_affineSubspace_of_le Q₁ (d := n) ⟨p 1, ha 1⟩
          (by rw [hfQ₁]; omega) (by omega)
        exact hpno 0 ⟨_, isRoundSphere_of_mem_pair Qn hfQn (hQn (ha 1)) (hQn (ha 2))
          (p 1).2 (p 2).2 fun h => Fin.ne_of_val_ne
            (by norm_num : (1 : Fin (n + 3)).val ≠ 2) (hpi (Subtype.ext h)),
          fun j _ => ⟨hQn (ha j), (p j).2⟩⟩
      rcases hpr i₀ with ⟨x₀, hx₀⟩
      have hx₀P : (x₀ : Euc (n + 1)) ∉ P := fun h => hi₀ (hx₀ ▸ (hmap₁ x₀ ⟨hPP₁ h, x₀.2⟩).1)
      let D := P.direction ⊔ Submodule.span ℝ {(x₀ : Euc (n + 1)) - x₁}
      let P₂ := AffineSubspace.mk' x₁ D
      have hPP₂ : P ≤ P₂ :=
        fun z hz => Submodule.mem_sup_left (AffineSubspace.vsub_mem_direction hz hx₁.1)
      have hx₀P₂ : (x₀ : Euc (n + 1)) ∈ P₂ :=
        Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
      have hltD : P.direction < D := lt_of_le_of_ne le_sup_left fun he => hx₀P (by
        simpa only [vadd_eq_add, sub_add_cancel] using
          AffineSubspace.vadd_mem_of_mem_direction
            (show (x₀ : Euc (n + 1)) - x₁ ∈ P.direction from he.symm ▸ hx₀P₂) hx₁.1)
      have hfP₂ : Module.finrank ℝ P₂.direction = d + 1 := by
        rw [AffineSubspace.direction_mk']
        exact le_antisymm ((finrank_sup_le' _ _).trans
          (add_le_add hfP.le (finrank_span_singleton_le' _)))
          (hfP ▸ Submodule.finrank_lt_finrank_of_lt hltD)
      obtain ⟨_, ⟨Q₂, hfQ₂, rfl, _⟩, hmap₂⟩ :=
        ih' _ (isRoundSphere_of_mem_pair P₂ hfP₂ (hPP₂ hx₁.1) (hPP₂ hx₂.1) hx₁.2 hx₂.2 hx12)
      let R := Q₁ ⊓ Q₂
      have hsR : ∀ x : Sph n, (x : Euc (n + 1)) ∈ (P : Set (Euc (n + 1))) ∩ Sph n →
          (f x : Euc (n + 1)) ∈ R :=
        fun x hx => ⟨(hmap₁ x ⟨hPP₁ hx.1, hx.2⟩).1, (hmap₂ x ⟨hPP₂ hx.1, hx.2⟩).1⟩
      have h1R := hsR ⟨x₁, hx₁.2⟩ hx₁
      have hRlt : R.direction < Q₁.direction :=
        lt_of_le_of_ne (AffineSubspace.direction_le inf_le_left) fun he => hi₀ (by
          have hd2' := Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le inf_le_right)
            (by rw [he, hfQ₁, hfQ₂] : Module.finrank ℝ R.direction = Module.finrank ℝ Q₂.direction)
          have hQ : Q₁ = Q₂ := by
            rw [← AffineSubspace.mk'_eq h1R.1, ← AffineSubspace.mk'_eq h1R.2, ← he, hd2']
          exact hQ.symm ▸ hx₀ ▸ (hmap₂ x₀ ⟨hx₀P₂, x₀.2⟩).1)
      have hfR : Module.finrank ℝ R.direction ≤ d := by
        have := Submodule.finrank_lt_finrank_of_lt hRlt; omega
      by_cases hex : ∃ y : Sph n, (y : Euc (n + 1)) ∈ (P : Set (Euc (n + 1))) ∩ Sph n ∧
          (f y : Euc (n + 1)) ≠ f ⟨x₁, hx₁.2⟩
      · rcases hex with ⟨y, hy, hne⟩
        obtain ⟨Q, hRQ, hfQ⟩ := exists_affineSubspace_of_le R (d := d) ⟨_, h1R⟩ hfR (by omega)
        exact ⟨_, isRoundSphere_of_mem_pair Q hfQ (hRQ h1R) (hRQ (hsR y hy)) (f _).2 (f y).2
          hne.symm, fun x hx => ⟨hRQ (hsR x hx), (f x).2⟩⟩
      · obtain ⟨S', hS', h1S⟩ := exists_roundSphere_through hs (by omega) (f ⟨x₁, hx₁.2⟩)
        exact ⟨S', hS', fun x hx => (by_contra fun h => hex ⟨x, hx, h⟩ :
          (f x : Euc (n + 1)) = f ⟨x₁, hx₁.2⟩).symm ▸ h1S⟩
  exact mathoverflow_117659 n hn f (by
    simpa only [show n - (n - 2) = 2 by omega] using hdesc (n - 2) (by omega)) hgp

/-- Sharpness of the range cardinality threshold `n + 3`: for every integer `n > 1`, there exists
a non-Mobius map `f : S^n -> S^n` that is both weakly circle-preserving and weakly
hypersphere-preserving and whose range consists of exactly `n + 2` points not contained in any
single round `(n - 1)`-sphere. -/
theorem sharpness_n_plus_two (n : ℕ) (hn : 1 < n) :
    ∃ f : Sph n → Sph n,
      IsWeaklyCirclePreserving n n f ∧
      IsWeaklyHyperspherePreserving n f ∧
      (∃ p : Fin (n + 2) → Sph n, Function.Injective p ∧
        Set.range f = Set.range p ∧
        ¬ ∃ T : Set (EuclideanSpace ℝ (Fin (n + 1))), IsRoundSphere n n T ∧
          ∀ j : Fin (n + 2), ((p j : Sph n) : EuclideanSpace ℝ (Fin (n + 1))) ∈ T) ∧
      ¬ IsMobius n f := by
  classical
  let eB : Fin (n + 1) → Euc (n + 1) := fun i => EuclideanSpace.single i 1
  let p : Fin (n + 2) → Sph n := fun j =>
    if h : j.val < n + 1 then ⟨eB ⟨j.val, h⟩, stdBasis_mem_sph _⟩
    else ⟨-eB 0, neg_mem_sph (stdBasis_mem_sph 0)⟩
  let nz : Sph n → Finset (Fin n) :=
    fun x => Finset.univ.filter fun k => (x : Euc (n + 1)) k.succ ≠ 0
  let f : Sph n → Sph n := fun x =>
    if h : (nz x).Nonempty then p ⟨((nz x).max' h).val + 1, by omega⟩
    else if 0 < (x : Euc (n + 1)) 0 then p 0 else p (Fin.last (n + 1))
  have hpi : Function.Injective p := fun i j h => by
    have hv := congr_arg Subtype.val h; dsimp only [p] at hv
    by_cases hi : i.val < n + 1 <;> by_cases hj : j.val < n + 1
    · rw [dif_pos hi, dif_pos hj] at hv; apply Fin.ext; by_contra hne
      simpa [eB, hne] using congr_arg (fun z : Euc (n + 1) => z ⟨i.val, hi⟩) hv
    · rw [dif_pos hi, dif_neg hj] at hv
      have h1 := congr_arg (fun z : Euc (n + 1) => z ⟨i.val, hi⟩) hv
      simp only [eB, PiLp.neg_apply, PiLp.single_apply, ↓reduceIte] at h1
      split_ifs at h1 <;> linarith
    · rw [dif_neg hi, dif_pos hj] at hv
      have h1 := congr_arg (fun z : Euc (n + 1) => z ⟨j.val, hj⟩) hv
      simp only [eB, PiLp.neg_apply, PiLp.single_apply, ↓reduceIte] at h1
      split_ifs at h1 <;> linarith
    · exact Fin.ext (by omega)
  let V : ℕ → Submodule ℝ (Euc (n + 1)) := fun m =>
    { carrier := {x | ∀ i : Fin (n + 1), m < i.val → x i = 0}
      add_mem' := fun ha hb i hi => by rw [PiLp.add_apply, ha i hi, hb i hi, add_zero]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun _ _ ha i hi => by rw [PiLp.smul_apply, smul_eq_mul, ha i hi, mul_zero] }
  have hfv : ∀ (k : Fin n) (x : Sph n), (x : Euc (n + 1)) ∈ V (k.val + 1) →
      (x : Euc (n + 1)) ∉ V k.val → f x = p ⟨k.val + 1, by omega⟩ := fun k x h1 h2 => by
    have hkm : k ∈ nz x := Finset.mem_filter.mpr ⟨Finset.mem_univ k, fun h0 => h2 fun i hi =>
      if he : i = k.succ then he ▸ h0
      else h1 i (by have := Fin.val_ne_of_ne he; simp only [Fin.val_succ] at this; omega)⟩
    have hmx : (nz x).max' ⟨k, hkm⟩ = k := le_antisymm
      (Finset.max'_le _ _ _ fun l hl => by_contra fun hgt =>
        (Finset.mem_filter.mp hl).2 (h1 l.succ (by simp only [Fin.val_succ]; omega)))
      (Finset.le_max' _ k hkm)
    dsimp only [f]; rw [dif_pos ⟨k, hkm⟩]; exact congr_arg p (Fin.ext (by simp [hmx]))
  have hfeB : ∀ k : Fin n, f ⟨eB k.succ, stdBasis_mem_sph _⟩ = p ⟨k.val + 1, by omega⟩ :=
    fun k => hfv k _ (fun i hi => by
      simp [eB, Fin.ne_of_val_ne (by simp; omega : i.val ≠ k.succ.val)])
      fun hV => by simpa [eB] using hV k.succ (by simp)
  have hf0 : f ⟨eB 0, stdBasis_mem_sph 0⟩ = p 0 := by
    have he : ¬(nz ⟨eB 0, stdBasis_mem_sph 0⟩).Nonempty := fun ⟨k, hk⟩ =>
      (Finset.mem_filter.mp hk).2 (by simp [eB])
    dsimp only [f]; rw [dif_neg he, if_pos (by simp [eB])]
  have hfL : f ⟨-eB 0, neg_mem_sph (stdBasis_mem_sph 0)⟩ = p (Fin.last (n + 1)) := by
    have he : ¬(nz ⟨-eB 0, neg_mem_sph (stdBasis_mem_sph 0)⟩).Nonempty := fun ⟨k, hk⟩ =>
      (Finset.mem_filter.mp hk).2 (by simp [eB])
    dsimp only [f]; rw [dif_neg he, if_neg (by simp [eB])]
  have hrng : Set.range f = Set.range p := Set.Subset.antisymm
    (by rintro _ ⟨x, rfl⟩; dsimp only [f]; split_ifs <;> exact ⟨_, rfl⟩)
    (by
      rintro _ ⟨j, rfl⟩
      by_cases hj0 : j.val = 0
      · exact ⟨_, hf0.trans (congr_arg p (Fin.ext hj0.symm))⟩
      · by_cases hjl : j.val < n + 1
        · exact ⟨_, (hfeB ⟨j.val - 1, by omega⟩).trans (congr_arg p (Fin.ext (by dsimp; omega)))⟩
        · exact ⟨_, hfL.trans (congr_arg p (Fin.ext (by simp; omega)))⟩)
  have hV0s : ∀ x : Euc (n + 1), x ∈ V 0 → x = x 0 • eB 0 := fun x hx => by
    ext i; by_cases hi : i = 0
    · subst hi; simp [eB]
    · simp [eB, hi, hx i (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hi))]
  have hpre0L : ∀ (x : Sph n) (s : ℝ),
      (s = 1 ∧ f x = p 0 ∨ s = -1 ∧ f x = p (Fin.last (n + 1))) → (x : Euc (n + 1)) = s • eB 0 := by
    intro x s hsf
    have hem : ¬(nz x).Nonempty := fun h => by
      dsimp only [f] at hsf; rw [dif_pos h] at hsf
      rcases hsf with ⟨_, e⟩ | ⟨_, e⟩ <;>
        (have hv := congr_arg Fin.val (hpi e); simp only [Fin.val_zero, Fin.val_last] at hv; omega)
    have hxV : (x : Euc (n + 1)) ∈ V 0 := fun i hi => by_contra fun hne =>
      hem ⟨⟨i.val - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (show (⟨i.val - 1, by omega⟩ : Fin n).succ = i from Fin.ext (by simp; omega)).symm ▸ hne⟩⟩
    have hxe := hV0s x hxV
    have hcs : (x : Euc (n + 1)) 0 ^ 2 = 1 := by
      have h1 : ‖(x : Euc (n + 1))‖ ^ 2 = 1 := by rw [sph_norm, one_pow]
      rw [hxe, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, PiLp.norm_single, norm_one,
        one_pow, mul_one] at h1
      exact h1
    dsimp only [f] at hsf; rw [dif_neg hem] at hsf
    have hxs : (x : Euc (n + 1)) 0 = s := by
      rcases hsf with ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> split_ifs at e with hp
      · nlinarith only [hcs, hp]
      · exact absurd (congr_arg Fin.val (hpi e)) (by simp)
      · exact absurd (congr_arg Fin.val (hpi e)) (by simp)
      · nlinarith only [hcs, hp]
    rwa [← hxs]
  have hwcp : IsWeaklyCirclePreserving n n f := by
    rintro _ ⟨P, hfP, rfl, x₁, hx₁, _⟩
    have hex : ∃ m ≤ n, (P : Set (Euc (n + 1))) ⊆ V m := ⟨n, le_rfl, fun _ _ _ hi => by omega⟩
    obtain ⟨hmn, hPm⟩ := Nat.find_spec hex
    have hm0 : Nat.find hex ≠ 0 := fun h0 => by
      have hdir : P.direction ≤ Submodule.span ℝ {eB 0} := fun v hv =>
        Submodule.mem_span_singleton.mpr ⟨v 0, (hV0s v (by
          have hP0 : (P : Set (Euc (n + 1))) ⊆ V 0 := h0 ▸ hPm
          have hs := (V 0).sub_mem (hP0 (AffineSubspace.vadd_mem_of_mem_direction hv hx₁.1))
            (hP0 hx₁.1)
          rwa [vadd_eq_add, add_sub_cancel_right] at hs)).symm⟩
      have := (Submodule.finrank_mono hdir).trans (finrank_span_singleton_le' (eB 0)); omega
    let k : Fin n := ⟨Nat.find hex - 1, by omega⟩
    exact cover_inter_circle (by
        omega) hfP (fun h => Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hm0) zero_lt_one)
        ⟨Nat.sub_le_of_le_add (by omega), h⟩)
      (p ⟨k.val + 1, by omega⟩) fun x hx hxV =>
      hfv k x ((show k.val + 1 = Nat.find hex by dsimp only [k]; omega) ▸ hPm hx.1) hxV
  have hwhp : IsWeaklyHyperspherePreserving n f := by
    rintro _ ⟨P, hfP, rfl, _⟩
    obtain ⟨j₀, hj₀⟩ : ∃ j₀, ∀ x : Sph n,
        (x : Euc (n + 1)) ∈ (P : Set (Euc (n + 1))) ∩ Sph n → f x ≠ p j₀ := by
      by_contra hall
      have hg : ∀ j, ∃ x : Sph n, (x : Euc (n + 1)) ∈ (P : Set (Euc (n + 1))) ∩ Sph n ∧
          f x = p j := fun j => by_contra fun h => hall ⟨j, fun x hx e => h ⟨x, hx, e⟩⟩
      obtain ⟨x₀, hx₀, e₀⟩ := hg 0; obtain ⟨xL, hxL, eL⟩ := hg (Fin.last (n + 1))
      have he0 : eB 0 ∈ P := by
        have h1 := hpre0L x₀ 1 (Or.inl ⟨rfl, e₀⟩); rw [one_smul] at h1; exact h1 ▸ hx₀.1
      have hne0 : -eB 0 ∈ P := by
        have h1 := hpre0L xL (-1) (Or.inr ⟨rfl, eL⟩); rw [neg_one_smul] at h1; exact h1 ▸ hxL.1
      have hst : ∀ m ≤ n, m + 1 ≤
          Module.finrank ℝ (P.direction ⊓ V m : Submodule ℝ (Euc (n + 1))) := fun m => by
        induction m with
        | zero =>
          refine fun _ => Nat.succ_le_of_lt (Module.finrank_pos_iff_exists_ne_zero.mpr
            ⟨⟨eB 0, mem_dir_of_anti he0 hne0 he0, fun i hi => by
              simp [eB, Fin.ne_of_val_ne (by
                  rw [Fin.val_zero]; omega : i.val ≠ (0 : Fin (n + 1)).val)]⟩,
            fun h => by
              simpa [eB] using congr_arg (fun z : ↥(P.direction ⊓ V 0) => (z : Euc (n + 1)) 0) h⟩)
        | succ m ih =>
          intro hm; obtain ⟨xm, hxm, em⟩ := hg ⟨m + 1, by omega⟩
          have hem : (nz xm).Nonempty := by_contra fun he => by
            dsimp only [f] at em; rw [dif_neg he] at em
            split_ifs at em <;>
              (have hv := congr_arg Fin.val (hpi em)
               simp only [Fin.val_zero, Fin.val_last] at hv; omega)
          dsimp only [f] at em; rw [dif_pos hem] at em
          have hkm : ((nz xm).max' hem).val = m := by
            have hv := congr_arg Fin.val (hpi em); dsimp only at hv; omega
          have hv1 : (xm : Euc (n + 1)) ∈ V (m + 1) := fun i hi => by_contra fun hne => by
            let l : Fin n := ⟨i.val - 1, by omega⟩
            have hle := Finset.le_max' (nz xm) l (Finset.mem_filter.mpr ⟨Finset.mem_univ l,
              (show l.succ = i from Fin.ext (by simp [l]; omega)).symm ▸ hne⟩)
            rw [Fin.le_def, hkm] at hle; dsimp only [l] at hle; omega
          have hv2 : (xm : Euc (n + 1)) ∉ V m := fun hV =>
            (Finset.mem_filter.mp (Finset.max'_mem _ hem)).2
              (hV ((nz xm).max' hem).succ (by simp [hkm]))
          have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne
            (inf_le_inf_left P.direction fun _ hz i hi => hz i (by omega) :
              (P.direction ⊓ V m : Submodule ℝ (Euc (n + 1))) ≤ P.direction ⊓ V (m + 1))
            fun he => hv2 ((he.symm ▸ ⟨mem_dir_of_anti he0 hne0 hxm.1, hv1⟩ :
              (xm : Euc (n + 1)) ∈ P.direction ⊓ V m).2))
          have h0 : m + 1 ≤ Module.finrank ℝ ↥(P.direction ⊓ V m) := ih (by omega)
          exact Nat.succ_le_of_lt (lt_of_le_of_lt h0 hlt)
      have hle : n + 1 ≤ Module.finrank ℝ P.direction :=
        (hst n le_rfl).trans (Submodule.finrank_mono (inf_le_left (b := V n)))
      omega
    let S := (Finset.univ.erase j₀).image fun j => (p j : Euc (n + 1))
    have hSc : S.card = n + 1 := by
      rw [Finset.card_image_of_injective _ fun _ _ h => hpi (Subtype.ext h),
        Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨s₁, hs₁, s₂, hs₂, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    let A := affineSpan ℝ (S : Set (Euc (n + 1)))
    have hfA : Module.finrank ℝ A.direction ≤ n := (Submodule.finrank_mono (show A.direction ≤
        Submodule.span ℝ ((S.erase s₁).image (· - s₁) : Set (Euc (n + 1))) by
      rw [direction_affineSpan, vectorSpan_eq_span_vsub_set_right ℝ (Finset.mem_coe.mpr hs₁),
        Submodule.span_le]
      rintro _ ⟨s, hs, rfl⟩
      by_cases he : s = s₁
      · subst he; simp
      · exact Submodule.subset_span (Finset.mem_coe.mpr
          (Finset.mem_image.mpr ⟨s, Finset.mem_erase.mpr ⟨he, hs⟩, rfl⟩)))).trans
      ((finrank_span_finset_le _).trans (Finset.card_image_le.trans
        (by rw [Finset.card_erase_of_mem hs₁, hSc]; rfl)))
    obtain ⟨Q, hAQ, hfQ⟩ := exists_affineSubspace_of_le A (d := n)
      ⟨s₁, subset_affineSpan ℝ _ (Finset.mem_coe.mpr hs₁)⟩ hfA (by omega)
    have hSS : ∀ s ∈ S, s ∈ Sph n := fun s hs => by
      rcases Finset.mem_image.mp hs with ⟨j, _, rfl⟩; exact (p j).2
    refine ⟨_, isRoundSphere_of_mem_pair Q hfQ (hAQ (subset_affineSpan ℝ _ (Finset.mem_coe.mpr
      hs₁)))
      (hAQ (subset_affineSpan ℝ _ (Finset.mem_coe.mpr hs₂))) (hSS _ hs₁) (hSS _ hs₂) h12,
      fun x hx => ⟨hAQ (subset_affineSpan ℝ _ ?_), (f x).2⟩⟩
    obtain ⟨j, hj⟩ : f x ∈ Set.range p := hrng ▸ ⟨x, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨j, Finset.mem_erase.mpr ⟨fun e => hj₀ x hx (e ▸ hj.symm), Finset.mem_univ j⟩,
        congr_arg Subtype.val hj⟩)
  have hnoT : ¬∃ T, IsRoundSphere n n T ∧ ∀ j : Fin (n + 2), (p j : Euc (n + 1)) ∈ T := by
    rintro ⟨_, ⟨P, hfP, rfl, _⟩, hall⟩
    have hpl : ∀ i : Fin (n + 1), eB i ∈ P := fun i => by
      have h1 := (hall ⟨i.val, by omega⟩).1; rwa [show p ⟨i.val, _⟩ = _ from dif_pos i.2] at h1
    have hne0 : -eB 0 ∈ P := by
      have h1 := (hall (Fin.last (n + 1))).1
      rwa [show p (Fin.last (n + 1)) = _ from dif_neg (by simp)] at h1
    have htop : P.direction = ⊤ := Submodule.eq_top_iff'.mpr fun x => by
      rw [show x = ∑ i, x i • eB i by ext j; simp [euc_sum_apply, eB]]
      exact P.direction.sum_mem fun i _ => P.direction.smul_mem _ (mem_dir_of_anti (hpl 0) hne0 (hpl
        i))
    rw [htop, finrank_top, finrank_euclideanSpace, Fintype.card_fin] at hfP; omega
  have hnotM : ¬IsMobius n f := fun hM => by
    let k0 : Fin n := ⟨0, by omega⟩
    let y : Euc (n + 1) := (3 / 5 : ℝ) • eB 0 + (4 / 5 : ℝ) • eB k0.succ
    have h01 : (0 : Fin (n + 1)) ≠ k0.succ := (Fin.succ_ne_zero k0).symm
    have hyS : y ∈ Sph n := orth_comb_mem_sph (by simp [eB]) (by simp [eB])
      (by simp [eB, EuclideanSpace.inner_single_left, h01]) (by norm_num)
    have hfy : f ⟨y, hyS⟩ = p ⟨1, by omega⟩ := hfv k0 ⟨y, hyS⟩
      (fun i hi => by
        have hi0 : i ≠ 0 := Fin.ne_of_val_ne (by rw [Fin.val_zero]; simp only [k0] at hi; omega)
        have hi1 : i ≠ k0.succ := Fin.ne_of_val_ne (by simp only [k0, Fin.val_succ] at hi ⊢; omega)
        simp [y, eB, hi0, hi1])
      fun hV => by have := hV k0.succ (by simp [k0]); simp [y, eB, h01.symm] at this
    have := congr_arg (fun z : Sph n => (z : Euc (n + 1)) 0)
      ((isMobius_bijective hM).1 ((hfeB k0).trans hfy.symm))
    simp [y, eB, h01] at this; norm_num at this
  exact ⟨f, hwcp, hwhp, ⟨p, hpi, hrng, hnoT⟩, hnotM⟩

/-- Sharpness of the universal `(n + 2)`-point non-cosphericality condition: for every integer
`n > 1`, there exists a non-Mobius map `f : S^n -> S^n` with infinite range that is both weakly
circle-preserving and weakly hypersphere-preserving, and whose range contains `n + 3` distinct
points among which exactly one `(n + 2)`-element subfamily lies in a round `(n - 1)`-sphere while
all remaining `n + 2` subfamilies of size `n + 2` are in general position. -/
theorem sharpness_cospherical_subfamily (n : ℕ) (hn : 1 < n) :
    ∃ f : Sph n → Sph n,
      IsWeaklyCirclePreserving n n f ∧
      IsWeaklyHyperspherePreserving n f ∧
      (Set.range f).Infinite ∧
      (∃ p : Fin (n + 3) → Sph n, Function.Injective p ∧ (∀ i, p i ∈ Set.range f) ∧
        ∃ i₀ : Fin (n + 3),
          (∃ T : Set (EuclideanSpace ℝ (Fin (n + 1))), IsRoundSphere n n T ∧
            ∀ j : Fin (n + 3), j ≠ i₀ →
              ((p j : Sph n) : EuclideanSpace ℝ (Fin (n + 1))) ∈ T) ∧
          ∀ i : Fin (n + 3), i ≠ i₀ →
            ¬ ∃ T : Set (EuclideanSpace ℝ (Fin (n + 1))), IsRoundSphere n n T ∧
              ∀ j : Fin (n + 3), j ≠ i →
                ((p j : Sph n) : EuclideanSpace ℝ (Fin (n + 1))) ∈ T) ∧
      ¬ IsMobius n f := by
  classical
  let np : Sph n := ⟨northPole n, northPole_mem_sph n⟩
  let f : Sph n → Sph n := fun x => if (x : Euc (n + 1)) (Fin.last n) = 0 then x else np
  let pr : Euc (n + 1) →ₗ[ℝ] ℝ := (EuclideanSpace.proj (Fin.last n)).toLinearMap
  let H : Submodule ℝ (Euc (n + 1)) := LinearMap.ker pr
  have hmH : ∀ x : Euc (n + 1), x ∈ H ↔ x (Fin.last n) = 0 := fun _ => Iff.rfl
  have hfH : Module.finrank ℝ H = n := by
    have hr := LinearMap.finrank_range_add_finrank_ker pr
    have h1 : Module.finrank ℝ (LinearMap.range pr) = 1 := le_antisymm
      ((Submodule.finrank_le _).trans (by rw [Module.finrank_self]))
      (Nat.succ_le_of_lt (Module.finrank_pos_iff_exists_ne_zero.mpr
        ⟨⟨1, northPole n, by simp [pr, northPole]⟩,
          fun h => one_ne_zero (congr_arg Subtype.val h)⟩))
    rw [h1, finrank_euclideanSpace, Fintype.card_fin] at hr
    change Module.finrank ℝ ↥(LinearMap.ker pr) = n; omega
  have hwcp : IsWeaklyCirclePreserving n n f := by
    rintro _ ⟨P, hfP, rfl, hnt⟩
    by_cases hPH : (P : Set (Euc (n + 1))) ⊆ H
    · exact ⟨_, ⟨P, hfP, rfl, hnt⟩, fun x hx => by
        dsimp only [f]; rw [if_pos ((hmH x).mp (hPH hx.1))]; exact hx⟩
    · exact cover_inter_circle (by omega) hfP hPH np fun x _ hxH => if_neg hxH
  have hwhp : IsWeaklyHyperspherePreserving n f := by
    rintro _ ⟨P, hfP, rfl, hnt⟩
    by_cases hPH : (P : Set (Euc (n + 1))) ⊆ H
    · exact ⟨_, ⟨P, hfP, rfl, hnt⟩, fun x hx => by
        dsimp only [f]; rw [if_pos ((hmH x).mp (hPH hx.1))]; exact hx⟩
    · let R := P ⊓ H.toAffineSubspace
      by_cases hRS : ∃ y, y ∈ (R : Set (Euc (n + 1))) ∩ Sph n
      · rcases hRS with ⟨y, hyR, hyS⟩
        have hlt := Submodule.finrank_lt_finrank_of_lt (inter_dir_lt hPH hyR)
        let D := R.direction ⊔ Submodule.span ℝ {northPole n - y}
        have hRle : Module.finrank ℝ R.direction ≤ n - 1 := by
          change Module.finrank ℝ R.direction < _ at hlt; rw [hfP] at hlt; omega
        have hfD : Module.finrank ℝ D ≤ n := (finrank_sup_le' _ _).trans
          ((add_le_add hRle (finrank_span_singleton_le' _)).trans (by omega))
        obtain ⟨Q, hQ, hfQ⟩ := exists_affineSubspace_of_le (AffineSubspace.mk' y D) (d := n)
          ⟨y, AffineSubspace.self_mem_mk' y D⟩ (by rwa [AffineSubspace.direction_mk']) (by omega)
        have hRQ : ∀ z ∈ R, z ∈ Q := fun z hz =>
          hQ (Submodule.mem_sup_left (AffineSubspace.vsub_mem_direction hz hyR))
        have hnpQ : northPole n ∈ Q :=
          hQ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
        have hynp : y ≠ northPole n := fun h => by
          have : y (Fin.last n) = 0 := hyR.2; simp [h, northPole] at this
        refine ⟨_, isRoundSphere_of_mem_pair Q hfQ (hRQ y hyR) hnpQ hyS np.2 hynp, fun x hx => ?_⟩
        dsimp only [f]; split_ifs with h0
        exacts [⟨hRQ x ⟨hx.1, h0⟩, hx.2⟩, ⟨hnpQ, np.2⟩]
      · obtain ⟨S', hS', hnpS⟩ := exists_roundSphere_through (by omega) le_rfl np
        refine ⟨S', hS', fun x hx => ?_⟩
        dsimp only [f]; split_ifs with h0
        exacts [(hRS ⟨x, ⟨hx.1, h0⟩, hx.2⟩).elim, hnpS]
  have hinf : (Set.range f).Infinite := by
    let u₁ : Euc (n + 1) := EuclideanSpace.single ⟨0, by omega⟩ 1
    let u₂ : Euc (n + 1) := EuclideanSpace.single ⟨1, by omega⟩ 1
    have h1 : ‖u₁‖ = 1 := by simp [u₁]
    have h2 : ‖u₂‖ = 1 := by simp [u₂]
    have ho : inner ℝ u₁ u₂ = 0 := by simp [u₁, u₂, EuclideanSpace.inner_single_left]
    refine Set.infinite_of_injective_forall_mem (f := fun t : ℝ =>
      (⟨_, unitCircle_param_mem_sph h1 h2 ho t⟩ : Sph n))
      (fun _ _ h => unitCircle_param_inj h1 h2 ho (congr_arg Subtype.val h)) fun t => ⟨_, if_pos ?_⟩
    simp [u₁, u₂, Fin.ext_iff, show n ≠ 0 by omega, show n ≠ 1 by omega]
  have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsq1 : 1 < Real.sqrt n := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by exact_mod_cast hn)
  have hsqp : 0 < Real.sqrt n := by linarith only [hsq1]
  let w : Euc (n + 1) := (Real.sqrt n)⁻¹ • ∑ k : Fin n, EuclideanSpace.single k.castSucc (1 : ℝ)
  have hwa : ∀ k : Fin n, w k.castSucc = (Real.sqrt n)⁻¹ := fun k => by simp [w, euc_sum_apply]
  have hwl : w (Fin.last n) = 0 := by simp [w, euc_sum_apply, (Fin.castSucc_lt_last _).ne']
  have hwS : w ∈ Sph n := by
    rw [mem_sph_iff]
    have hsq : ‖w‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Fin.sum_univ_castSucc, hwl, norm_zero]
      simp only [hwa, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hnp.le, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp; ring
    nlinarith only [hsq, norm_nonneg w]
  let p : Fin (n + 3) → Sph n := fun i =>
    if hi : i.val < n then ⟨EuclideanSpace.single (⟨i.val, hi⟩ : Fin n).castSucc 1,
      stdBasis_mem_sph _⟩
    else if i.val = n then ⟨w, hwS⟩ else if i.val = n + 1 then ⟨-w, neg_mem_sph hwS⟩ else np
  have hpl : ∀ j : Fin (n + 3), j.val < n + 2 → (p j : Euc (n + 1)) (Fin.last n) = 0 :=
    fun j hj => by
    dsimp only [p]; split_ifs
    · simp only [PiLp.single_apply, (Fin.castSucc_lt_last _).ne', ↓reduceIte]
    · exact hwl
    · simp [hwl]
    · omega
  have hew : ∀ (k : Fin n) (s : ℝ), (EuclideanSpace.single k.castSucc 1 : Euc (n + 1)) ≠ s • w :=
    fun k s h => by
      let k' : Fin n := if k.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have hne : k' ≠ k := by
        dsimp only [k']; split_ifs with hk0 <;> exact Fin.ne_of_val_ne (by dsimp; omega)
      have h1 := congr_arg (fun z : Euc (n + 1) => z k.castSucc) h
      have h2 := congr_arg (fun z : Euc (n + 1) => z k'.castSucc) h
      simp only [PiLp.single_apply, Fin.castSucc_inj, hne, ↓reduceIte, PiLp.smul_apply, hwa,
        smul_eq_mul] at h1 h2
      linarith only [h1, h2]
  have hpi : Function.Injective p := fun i j h => by
    have hv := congr_arg Subtype.val h
    have hsum : ∀ a : Fin (n + 3), a.val = n + 2 → (p a : Euc (n + 1)) (Fin.last n) = 1 :=
      fun a ha => by
        dsimp only [p]; rw [dif_neg (by omega), if_neg (by omega), if_neg (by omega)]
        simp [np, northPole]
    by_cases hi2 : i.val = n + 2 <;> by_cases hj2 : j.val = n + 2
    · exact Fin.ext (hi2.trans hj2.symm)
    · have := hsum i hi2; rw [hv, hpl j (by omega)] at this; norm_num at this
    · have := hsum j hj2; rw [← hv, hpl i (by omega)] at this; norm_num at this
    · have hwnw : w ≠ -w := fun e => by
        have := congr_arg (fun z : Euc (n + 1) => z (⟨0, by omega⟩ : Fin n).castSucc) e
        simp only [PiLp.neg_apply, hwa] at this; linarith only [this, inv_pos.mpr hsqp]
      dsimp only [p] at hv
      by_cases a1 : i.val < n <;> by_cases b1 : j.val < n
      · rw [dif_pos a1, dif_pos b1] at hv; apply Fin.ext; by_contra hne
        simpa [hne] using congr_arg (fun z : Euc (n + 1) => z (⟨i.val, a1⟩ : Fin n).castSucc) hv
      · rw [dif_pos a1, dif_neg b1] at hv; split_ifs at hv
        exacts [(hew _ 1 (by simpa only [one_smul] using hv)).elim,
          (hew _ (-1) (by simpa only [neg_one_smul] using hv)).elim, by omega]
      · rw [dif_neg a1, dif_pos b1] at hv; split_ifs at hv
        exacts [(hew _ 1 (by simpa only [one_smul] using hv.symm)).elim,
          (hew _ (-1) (by simpa only [neg_one_smul] using hv.symm)).elim, by omega]
      · rw [dif_neg a1, dif_neg b1] at hv; split_ifs at hv <;>
          first | exact Fin.ext (by omega) | exact (hwnw hv).elim | exact (hwnw hv.symm).elim
  let i₀ : Fin (n + 3) := Fin.last (n + 2)
  have hpi0 : p i₀ = np := by
    dsimp only [p, i₀]; rw [dif_neg (by simp), if_neg (by simp), if_neg (by simp)]
  have hpr : ∀ i, p i ∈ Set.range f := fun i =>
    if hi : i.val < n + 2 then ⟨p i, if_pos (hpl i hi)⟩
    else ⟨np, (if_neg (by simp [np, northPole])).trans
      ((congr_arg p (Fin.ext (by simp [i₀]; omega) : i = i₀)).trans hpi0).symm⟩
  have haH : ∀ j, j ≠ i₀ → (p j : Euc (n + 1)) ∈ H := fun j hj =>
    (hmH _).mpr (hpl j (by have := Fin.val_ne_of_ne hj; simp [i₀] at this; omega))
  have hcosph : ∃ T, IsRoundSphere n n T ∧ ∀ j, j ≠ i₀ → (p j : Euc (n + 1)) ∈ T :=
    ⟨_, isRoundSphere_of_mem_pair H.toAffineSubspace (by rwa [Submodule.toAffineSubspace_direction])
      (haH 0 (Fin.ne_of_val_ne (by simp [i₀]))) (haH 1 (Fin.ne_of_val_ne (by simp [i₀])))
      (p 0).2 (p 1).2 (fun h => Fin.zero_ne_one (hpi (Subtype.ext h))),
      fun j hj => ⟨haH j hj, (p j).2⟩⟩
  have hother : ∀ i, i ≠ i₀ → ¬∃ T, IsRoundSphere n n T ∧
      ∀ j, j ≠ i → (p j : Euc (n + 1)) ∈ T := by
    rintro i hi ⟨_, ⟨P, hfP, rfl, _⟩, hall⟩
    have hnb : (P.directionᗮ : Submodule ℝ (Euc (n + 1))) ≠ ⊥ := fun hb => by
      have hs := Submodule.finrank_add_finrank_orthogonal P.direction
      rw [hfP, hb, finrank_bot ℝ _, finrank_euclideanSpace, Fintype.card_fin] at hs; omega
    obtain ⟨a, haO, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hnb
    have hnpP : northPole n ∈ P := by have h1 := (hall i₀ hi.symm).1; rwa [hpi0] at h1
    set c : ℝ := a (Fin.last n)
    have hcst : ∀ j, j ≠ i → inner ℝ a (p j : Euc (n + 1)) = c := fun j hj => by
      have ho := (Submodule.mem_orthogonal P.direction a).mp haO _
        (AffineSubspace.vsub_mem_direction (hall j hj).1 hnpP)
      rw [real_inner_comm, vsub_eq_sub, inner_sub_right, northPole,
        EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul] at ho
      linarith only [ho]
    have hak : ∀ k : Fin n, k.val ≠ i.val → a k.castSucc = c := fun k hk => by
      have h1 := hcst ⟨k.val, by omega⟩ (Fin.ne_of_val_ne hk)
      have hpk : (p ⟨k.val, by omega⟩ : Euc (n + 1)) =
          EuclideanSpace.single k.castSucc 1 := by dsimp only [p]; rw [dif_pos k.2]
      rwa [hpk, EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul] at h1
    have haw : inner ℝ a w = (Real.sqrt n)⁻¹ * ∑ k : Fin n, a k.castSucc := by
      simp [w, inner_smul_right, inner_sum, EuclideanSpace.inner_single_right]
    have hpjw : (p ⟨n, by omega⟩ : Euc (n + 1)) = w := by
      dsimp only [p]; rw [dif_neg (by omega), if_pos rfl]
    have hpjnw : (p ⟨n + 1, by omega⟩ : Euc (n + 1)) = -w := by
      dsimp [p]; rw [dif_neg (by omega), if_neg (by omega), if_pos rfl]
    have hilt : i.val < n + 2 := by have := Fin.val_ne_of_ne hi; simp [i₀] at this; omega
    by_cases hin : i.val < n
    · have h1 : inner ℝ a w = c := hpjw ▸ hcst ⟨n, by omega⟩ (Fin.ne_of_val_ne (by dsimp; omega))
      have h2 : -inner ℝ a w = c := by
        simpa [hpjnw] using hcst ⟨n + 1, by omega⟩ (Fin.ne_of_val_ne (by dsimp; omega))
      have hc0 : c = 0 := by linarith only [h1, h2]
      have hs0 := (mul_eq_zero.mp (haw.symm.trans (h1.trans hc0))).resolve_left
        (inv_pos.mpr hsqp).ne'
      let ki : Fin n := ⟨i.val, hin⟩
      have hki : a ki.castSucc = 0 := by
        have hsp := Finset.add_sum_erase Finset.univ (fun k : Fin n => a k.castSucc)
          (Finset.mem_univ ki)
        rwa [hs0, Finset.sum_eq_zero fun k hk =>
          (hak k (Fin.val_ne_of_ne (Finset.mem_erase.mp hk).1)).trans hc0, add_zero] at hsp
      exact ha0 (by ext m; exact Fin.lastCases hc0 (fun k =>
        if hk : k = ki then hk ▸ hki else (hak k (Fin.val_ne_of_ne hk)).trans hc0) m)
    · have hsum : inner ℝ a w = Real.sqrt n * c := by
        rw [haw, Finset.sum_congr rfl fun k _ => hak k (by omega), Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have := hsqp.ne'; field_simp; rw [Real.sq_sqrt hnp.le]
      have hc0 : c = 0 := by
        by_cases hie : i.val = n
        · have := hcst ⟨n + 1, by omega⟩ (Fin.ne_of_val_ne (by dsimp; omega))
          rw [hpjnw, inner_neg_right, hsum] at this; nlinarith only [this, hsqp]
        · have := hcst ⟨n, by omega⟩ (Fin.ne_of_val_ne (by dsimp; omega))
          rw [hpjw, hsum] at this; nlinarith only [this, hsq1]
      exact ha0 (by ext m; exact Fin.lastCases hc0 (fun k => (hak k (by omega)).trans hc0) m)
  have hnotM : ¬IsMobius n f := fun hM => sph_neg_ne np.2 (congr_arg Subtype.val
    ((isMobius_bijective hM).1 ((if_neg (by simp [northPole]) :
      f ⟨-northPole n, neg_mem_sph np.2⟩ = np).trans
      (if_neg (by simp [np, northPole]) : f np = np).symm)))
  exact ⟨f, hwcp, hwhp, hinf, ⟨p, hpi, hpr, i₀, hcosph, hother⟩, hnotM⟩

end Mathoverflow117659

theorem solution :
    ∀ (n : ℕ), 1 < n → ∀ (f : Sph n → Sph n),
      (∀ C : Set (EuclideanSpace ℝ (Fin (n + 1))), IsRoundSphere n 2 C →
        ∃ C' : Set (EuclideanSpace ℝ (Fin (n + 1))), IsRoundSphere n 2 C' ∧
          ∀ x : Sph n, (x : EuclideanSpace ℝ (Fin (n + 1))) ∈ C →
            ((f x : Sph n) : EuclideanSpace ℝ (Fin (n + 1))) ∈ C') →
      (∃ p : Fin (n + 3) → Sph n, Function.Injective p ∧ (∀ i, p i ∈ Set.range f) ∧
        ∀ i : Fin (n + 3), ¬ ∃ T : Set (EuclideanSpace ℝ (Fin (n + 1))), IsRoundSphere n n T ∧
          ∀ j : Fin (n + 3), j ≠ i → ((p j : Sph n) : EuclideanSpace ℝ (Fin (n + 1))) ∈ T) →
      IsMobius n f := Mathoverflow117659.mathoverflow_117659
