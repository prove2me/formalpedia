-- Prove2me | solution 1 for NeebLieExt.lemma_II_4
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T14:16:30.256757+00:00
-- url     : https://prove2.me/submissions/ef04b5e3-8aac-4ddd-a44e-2901efb7f12a

import Mathlib
import Definitions.hex_76.hex_73.Def_NeebLieExt_IsTopLieAlgebra
import Definitions.hex_ea.hex_54.Def_NeebLieExt_twistedBracket
import Definitions.hex_f7.hex_2a.Def_NeebLieExt_IsFactorSystem
import Definitions.hex_20.hex_3d.Def_NeebLieExt_IsTopSplitExt
import Definitions.hex_66.hex_b1.Def_NeebLieExt_ExtEquivModel

universe u v w

open NeebLieExt

namespace P2M_ea86c0d1

section alg

variable {K : Type*} [CommRing K] {n : Type*} [LieRing n] [LieAlgebra K n]
  {g : Type*} [LieRing g] [LieAlgebra K g]

theorem jac_g (x y z : g) : ⁅⁅x, y⁆, z⁆ - ⁅⁅x, z⁆, y⁆ + ⁅⁅y, z⁆, x⁆ = 0 := by
  linear_combination (norm := abel) -leibniz_lie x y z + lie_skew ⁅x, z⁆ y - lie_skew ⁅y, z⁆ x

theorem anti_of {ω : g → g → n} (h1 : ∀ x, IsLinearMap K (ω x))
    (h2 : ∀ y, IsLinearMap K (fun x => ω x y)) (h3 : ∀ x, ω x x = 0) (a b : g) :
    ω b a = -ω a b := by
  have hAR : ∀ x y y', ω x (y + y') = ω x y + ω x y' := fun x => (h1 x).map_add
  have hAL : ∀ x x' y, ω (x + x') y = ω x y + ω x' y := fun x x' y => (h2 y).map_add x x'
  have e := h3 (a + b)
  simp only [hAR, hAL, h3, zero_add, add_zero] at e
  linear_combination (norm := abel) e

theorem tB_linR (S : g →ₗ[K] LieDerivation K n n) (ω : g → g → n)
    (h1 : ∀ x, IsLinearMap K (ω x)) (p : n × g) : IsLinearMap K (twistedBracket S ω p) := by
  obtain ⟨a, x⟩ := p
  have hAR : ∀ x y y', ω x (y + y') = ω x y + ω x y' := fun x => (h1 x).map_add
  have hSR : ∀ (c : K) x y, ω x (c • y) = c • ω x y := fun c x y => (h1 x).map_smul c y
  constructor
  · rintro ⟨b, y⟩ ⟨b', y'⟩
    ext
    · simp only [twistedBracket, Prod.mk_add_mk, Prod.fst_add, lie_add, map_add, hAR,
        LieDerivation.add_apply]
      abel
    · simp only [twistedBracket, Prod.mk_add_mk, Prod.snd_add, lie_add]
  · rintro c ⟨b, y⟩
    ext
    · simp only [twistedBracket, Prod.smul_mk, Prod.smul_fst, lie_smul, map_smul, hSR,
        LieDerivation.smul_apply, smul_add, smul_sub]
    · simp only [twistedBracket, Prod.smul_mk, Prod.smul_snd, lie_smul]

theorem tB_linL (S : g →ₗ[K] LieDerivation K n n) (ω : g → g → n)
    (h2 : ∀ y, IsLinearMap K (fun x => ω x y)) (p' : n × g) :
    IsLinearMap K (fun p => twistedBracket S ω p p') := by
  obtain ⟨b, y⟩ := p'
  have hAL : ∀ x x' y, ω (x + x') y = ω x y + ω x' y := fun x x' y => (h2 y).map_add x x'
  have hSL : ∀ (c : K) x y, ω (c • x) y = c • ω x y := fun c x y => (h2 y).map_smul c x
  constructor
  · rintro ⟨a, x⟩ ⟨a', x'⟩
    ext
    · simp only [twistedBracket, Prod.mk_add_mk, Prod.fst_add, add_lie, map_add, hAL,
        LieDerivation.add_apply]
      abel
    · simp only [twistedBracket, Prod.mk_add_mk, Prod.snd_add, add_lie]
  · rintro c ⟨a, x⟩
    ext
    · simp only [twistedBracket, Prod.smul_mk, Prod.smul_fst, smul_lie, map_smul, hSL,
        LieDerivation.smul_apply, smul_add, smul_sub]
    · simp only [twistedBracket, Prod.smul_mk, Prod.smul_snd, smul_lie]

theorem tB_jacobi (S : g →ₗ[K] LieDerivation K n n) (ω : g → g → n)
    (hanti : ∀ a b, ω b a = -ω a b)
    (hc : ∀ a b v, S a (S b v) - S b (S a v) - S ⁅a, b⁆ v = ⁅ω a b, v⁆)
    (hd : ∀ x y z, S x (ω y z) - S y (ω x z) + S z (ω x y) - ω ⁅x, y⁆ z + ω ⁅x, z⁆ y -
      ω ⁅y, z⁆ x = 0)
    (p p' p'' : n × g) :
    twistedBracket S ω p (twistedBracket S ω p' p'') =
      twistedBracket S ω (twistedBracket S ω p p') p'' +
        twistedBracket S ω p' (twistedBracket S ω p p'') := by
  obtain ⟨a, x⟩ := p
  obtain ⟨b, y⟩ := p'
  obtain ⟨c, z⟩ := p''
  ext
  · simp only [twistedBracket, Prod.fst_add, map_add, map_sub, lie_add, lie_sub, add_lie, sub_lie,
      LieDerivation.apply_lie_eq_sub]
    linear_combination (norm := abel) leibniz_lie a b c + lie_skew c (S x b) - lie_skew c (S y a) +
      hc x y c - hc x z b + hc y z a - lie_skew a (ω y z) + lie_skew b (ω x z) + hd x y z +
      hanti ⁅y, z⁆ x - hanti ⁅x, z⁆ y
  · simp only [twistedBracket, Prod.snd_add]
    exact leibniz_lie x y z

theorem partA [TopologicalSpace n] [TopologicalSpace g] [IsTopologicalAddGroup n]
    [IsTopLieAlgebra n] [IsTopLieAlgebra g]
    (S : g →ₗ[K] LieDerivation K n n) (ω : g → g → n) (hfs : IsFactorSystem S ω) :
      (∀ p : n × g, IsLinearMap K (twistedBracket S ω p)) ∧
      (∀ p' : n × g, IsLinearMap K (fun p => twistedBracket S ω p p')) ∧
      (∀ p : n × g, twistedBracket S ω p p = 0) ∧
      (∀ p p' p'' : n × g, twistedBracket S ω p (twistedBracket S ω p' p'') =
        twistedBracket S ω (twistedBracket S ω p p') p'' +
          twistedBracket S ω p' (twistedBracket S ω p p'')) ∧
      Continuous (fun pp : (n × g) × (n × g) => twistedBracket S ω pp.1 pp.2) ∧
      (∀ a b : n, twistedBracket S ω (a, 0) (b, 0) = (⁅a, b⁆, 0)) ∧
      (∀ p p' : n × g, (twistedBracket S ω p p').2 = ⁅p.2, p'.2⁆) := by
  obtain ⟨hS, ⟨h1, h2, h3, h4⟩, hc, hd⟩ := hfs
  have hS' : Continuous fun p : g × n => S p.1 p.2 := hS
  have hanti : ∀ a b, ω b a = -ω a b := anti_of h1 h2 h3
  have hc' : ∀ a b v, S a (S b v) - S b (S a v) - S ⁅a, b⁆ v = ⁅ω a b, v⁆ := hc
  have hd' : ∀ x y z, S x (ω y z) - S y (ω x z) + S z (ω x y) - ω ⁅x, y⁆ z + ω ⁅x, z⁆ y -
      ω ⁅y, z⁆ x = 0 := hd
  refine ⟨fun p => tB_linR S ω h1 p, fun p' => tB_linL S ω h2 p', fun p => ?_,
    fun p p' p'' => tB_jacobi S ω hanti hc' hd' p p' p'', ?_, fun a b => ?_, fun p p' => rfl⟩
  · obtain ⟨a, x⟩ := p
    ext <;> simp [twistedBracket, h3 x]
  · have hbn := IsTopLieAlgebra.continuous_bracket (L := n)
    have hbg := IsTopLieAlgebra.continuous_bracket (L := g)
    have c11 : Continuous fun pp : (n × g) × (n × g) => pp.1.1 := continuous_fst.fst
    have c12 : Continuous fun pp : (n × g) × (n × g) => pp.1.2 := continuous_fst.snd
    have c21 : Continuous fun pp : (n × g) × (n × g) => pp.2.1 := continuous_snd.fst
    have c22 : Continuous fun pp : (n × g) × (n × g) => pp.2.2 := continuous_snd.snd
    unfold twistedBracket
    exact ((((hbn.comp (c11.prodMk c21)).add (hS'.comp (c12.prodMk c21))).sub
      (hS'.comp (c22.prodMk c11))).add (h4.comp (c12.prodMk c22))).prodMk
      (hbg.comp (c12.prodMk c22))
  · simp [twistedBracket, h3, LieDerivation.zero_apply]

end alg

section partB

variable {K : Type*} [CommRing K] {n : Type*} [LieRing n] [LieAlgebra K n]
  {g : Type*} [LieRing g] [LieAlgebra K g] {E : Type*} [LieRing E] [LieAlgebra K E]
  [TopologicalSpace g] [TopologicalSpace E]

/-- The derivation `m ↦ π ⁅σ x, ι m⁆` of `n`. -/
def derOf (ι : n →ₗ⁅K⁆ E) (σ : g →L[K] E) (π : E →ₗ[K] n) (hinj : Function.Injective ι)
    (hS : ∀ x m, ι (π ⁅σ x, ι m⁆) = ⁅σ x, ι m⁆) (x : g) : LieDerivation K n n where
  toFun m := π ⁅σ x, ι m⁆
  map_add' a b := by simp only [map_add, lie_add]
  map_smul' c a := by simp only [map_smul, lie_smul, RingHom.id_apply]
  leibniz' a b := by
    show π ⁅σ x, ι ⁅a, b⁆⁆ = ⁅a, π ⁅σ x, ι b⁆⁆ - ⁅b, π ⁅σ x, ι a⁆⁆
    apply hinj
    rw [hS x ⁅a, b⁆]
    simp only [map_sub, LieHom.map_lie]
    rw [hS x b, hS x a]
    linear_combination (norm := abel) leibniz_lie (σ x) (ι a) (ι b) - lie_skew ⁅σ x, ι a⁆ (ι b)

theorem derOf_apply (ι : n →ₗ⁅K⁆ E) (σ : g →L[K] E) (π : E →ₗ[K] n)
    (hinj : Function.Injective ι) (hS : ∀ x m, ι (π ⁅σ x, ι m⁆) = ⁅σ x, ι m⁆) (x : g) (m : n) :
    derOf ι σ π hinj hS x m = π ⁅σ x, ι m⁆ := rfl

/-- The linear map `x ↦ (m ↦ π ⁅σ x, ι m⁆)`. -/
def SOf (ι : n →ₗ⁅K⁆ E) (σ : g →L[K] E) (π : E →ₗ[K] n) (hinj : Function.Injective ι)
    (hS : ∀ x m, ι (π ⁅σ x, ι m⁆) = ⁅σ x, ι m⁆) : g →ₗ[K] LieDerivation K n n where
  toFun x := derOf ι σ π hinj hS x
  map_add' x y := by
    ext m
    simp only [derOf_apply, LieDerivation.add_apply, map_add, add_lie]
  map_smul' c x := by
    ext m
    simp only [derOf_apply, LieDerivation.smul_apply, map_smul, smul_lie, RingHom.id_apply]

/-- The cocycle `(x, y) ↦ π (⁅σ x, σ y⁆ - σ ⁅x, y⁆)`. -/
def omegaOf (σ : g →L[K] E) (π : E →ₗ[K] n) (x y : g) : n := π (⁅σ x, σ y⁆ - σ ⁅x, y⁆)

end partB

theorem partB {K : Type*} [CommRing K] {n g E : Type*}
    [LieRing n] [LieAlgebra K n] [TopologicalSpace n]
    [LieRing g] [LieAlgebra K g] [TopologicalSpace g] [IsTopLieAlgebra g]
    [LieRing E] [LieAlgebra K E] [TopologicalSpace E] [IsTopologicalAddGroup E] [IsTopLieAlgebra E]
    (ι : n →ₗ⁅K⁆ E) (q : E →ₗ⁅K⁆ g) (hext : IsTopSplitExt ι q) :
    ∃ (S : g →ₗ[K] LieDerivation K n n) (ω : g → g → n),
      IsFactorSystem S ω ∧ ExtEquivModel ι q S ω := by
  obtain ⟨hιc, hqc, hinj, hker, σ, hσ, hH⟩ := hext
  let H := IsHomeomorph.homeomorph _ hH
  have hHap : ∀ p, H p = ι p.1 + σ p.2 := fun p => rfl
  have hsym : ∀ e, ι (H.symm e).1 + σ (H.symm e).2 = e := fun e =>
    (hHap (H.symm e)).symm.trans (H.apply_symm_apply e)
  have hsym2 : ∀ p, H.symm (ι p.1 + σ p.2) = p := fun p =>
    (congrArg H.symm (hHap p).symm).trans (H.symm_apply_apply p)
  have hadd : ∀ e e', H.symm (e + e') = H.symm e + H.symm e' := by
    intro e e'
    apply H.injective
    rw [H.apply_symm_apply, hHap]
    simp only [Prod.fst_add, Prod.snd_add, map_add]
    linear_combination (norm := abel) -hsym e - hsym e'
  have hsmul : ∀ (c : K) e, H.symm (c • e) = c • H.symm e := by
    intro c e
    apply H.injective
    rw [H.apply_symm_apply, hHap]
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul]
    rw [← smul_add, hsym]
  let πL : E →ₗ[K] n :=
    { toFun := fun e => (H.symm e).1
      map_add' := fun e e' => by simp only [hadd, Prod.fst_add]
      map_smul' := fun c e => by simp only [hsmul, Prod.smul_fst, RingHom.id_apply] }
  have hπap : ∀ e, πL e = (H.symm e).1 := fun e => rfl
  have hπc : Continuous πL := continuous_fst.comp H.symm.continuous
  have hπι : ∀ a, πL (ι a) = a := by
    intro a
    have h := hsym2 (a, 0)
    simp only [map_zero, add_zero] at h
    rw [hπap, h]
  have hqι : ∀ a, q (ι a) = 0 := fun a => (hker (ι a)).mpr ⟨a, rfl⟩
  have hιπ : ∀ e, q e = 0 → ι (πL e) = e := by
    intro e he
    obtain ⟨a, rfl⟩ := (hker e).mp he
    rw [hπι]
  have hSι : ∀ x m, ι (πL ⁅σ x, ι m⁆) = ⁅σ x, ι m⁆ := fun x m =>
    hιπ _ (by rw [LieHom.map_lie, hqι, lie_zero])
  have hιS : ∀ x m, ι (SOf ι σ πL hinj hSι x m) = ⁅σ x, ι m⁆ := fun x m => hSι x m
  have hιω : ∀ x y, ι (omegaOf σ πL x y) = ⁅σ x, σ y⁆ - σ ⁅x, y⁆ := fun x y =>
    hιπ (⁅σ x, σ y⁆ - σ ⁅x, y⁆) (by simp only [map_sub, LieHom.map_lie, hσ, sub_self])
  have jacσ : ∀ x y z : g, σ ⁅⁅x, y⁆, z⁆ - σ ⁅⁅x, z⁆, y⁆ + σ ⁅⁅y, z⁆, x⁆ = 0 := by
    intro x y z
    have h : σ (⁅⁅x, y⁆, z⁆ - ⁅⁅x, z⁆, y⁆ + ⁅⁅y, z⁆, x⁆) = 0 := by rw [jac_g, map_zero]
    simpa only [map_add, map_sub] using h
  have hbE := IsTopLieAlgebra.continuous_bracket (L := E)
  have hbg := IsTopLieAlgebra.continuous_bracket (L := g)
  refine ⟨SOf ι σ πL hinj hSι, omegaOf σ πL, ⟨?_, ⟨fun x => ⟨fun y y' => ?_, fun c y => ?_⟩,
    fun y => ⟨fun x x' => ?_, fun c x => ?_⟩, fun x => ?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · show Continuous fun p : g × n => SOf ι σ πL hinj hSι p.1 p.2
    exact hπc.comp (hbE.comp ((σ.continuous.comp continuous_fst).prodMk
      (hιc.comp continuous_snd)))
  · simp only [omegaOf, map_add, map_sub, lie_add]
    abel
  · simp only [omegaOf, map_smul, map_sub, lie_smul, smul_sub]
  · simp only [omegaOf, map_add, map_sub, add_lie]
    abel
  · simp only [omegaOf, map_smul, map_sub, smul_lie, smul_sub]
  · simp [omegaOf]
  · show Continuous fun p : g × g => πL (⁅σ p.1, σ p.2⁆ - σ ⁅p.1, p.2⁆)
    exact hπc.comp ((hbE.comp ((σ.continuous.comp continuous_fst).prodMk
      (σ.continuous.comp continuous_snd))).sub (σ.continuous.comp hbg))
  · intro x y m
    apply hinj
    simp only [curv, map_sub, hιS, LieHom.map_lie, hιω, sub_lie]
    linear_combination (norm := abel) leibniz_lie (σ x) (σ y) (ι m)
  · intro x y z
    apply hinj
    simp only [dS2, map_add, map_sub, map_zero, hιS, hιω, lie_sub]
    linear_combination (norm := abel) leibniz_lie (σ x) (σ y) (σ z) - lie_skew (σ z) ⁅σ x, σ y⁆ +
      lie_skew (σ x) (σ ⁅y, z⁆) - lie_skew (σ y) (σ ⁅x, z⁆) + lie_skew (σ z) (σ ⁅x, y⁆) +
      jacσ x y z
  · let Φ : (n × g) →L[K] E :=
      { toFun := fun p => ι p.1 + σ p.2
        map_add' := fun p p' => by
          simp only [Prod.fst_add, Prod.snd_add, map_add]
          abel
        map_smul' := fun c p => by
          simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_add, RingHom.id_apply]
        cont := hH.continuous }
    have hΦ : ∀ p, Φ p = ι p.1 + σ p.2 := fun p => rfl
    refine ⟨Φ, fun a => ?_, fun p => ?_, fun p p' => ?_⟩
    · rw [hΦ]
      simp
    · rw [hΦ, map_add, hqι, hσ, zero_add]
    · obtain ⟨a, x⟩ := p
      obtain ⟨b, y⟩ := p'
      simp only [hΦ]
      simp only [twistedBracket, map_add, map_sub, LieHom.map_lie, hιS, hιω, add_lie, lie_add]
      linear_combination (norm := abel) lie_skew (ι a) (σ y)

end P2M_ea86c0d1

open P2M_ea86c0d1 in
theorem solution {K : Type*} [Field K] [TopologicalSpace K] [IsTopologicalDivisionRing K] [CharZero K] {n : Type u} [LieRing n] [LieAlgebra K n] [TopologicalSpace n] [IsTopologicalAddGroup n] [ContinuousSMul K n] [T2Space n] [IsTopLieAlgebra n] {g : Type v} [LieRing g] [LieAlgebra K g] [TopologicalSpace g] [IsTopologicalAddGroup g] [ContinuousSMul K g] [T2Space g] [IsTopLieAlgebra g] :
    (∀ (S : g →ₗ[K] LieDerivation K n n) (ω : g → g → n), IsFactorSystem S ω →
      (∀ p : n × g, IsLinearMap K (twistedBracket S ω p)) ∧
      (∀ p' : n × g, IsLinearMap K (fun p => twistedBracket S ω p p')) ∧
      (∀ p : n × g, twistedBracket S ω p p = 0) ∧
      (∀ p p' p'' : n × g, twistedBracket S ω p (twistedBracket S ω p' p'') =
        twistedBracket S ω (twistedBracket S ω p p') p'' +
          twistedBracket S ω p' (twistedBracket S ω p p'')) ∧
      Continuous (fun pp : (n × g) × (n × g) => twistedBracket S ω pp.1 pp.2) ∧
      (∀ a b : n, twistedBracket S ω (a, 0) (b, 0) = (⁅a, b⁆, 0)) ∧
      (∀ p p' : n × g, (twistedBracket S ω p p').2 = ⁅p.2, p'.2⁆)) ∧
    (∀ (E : Type w) [LieRing E] [LieAlgebra K E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul K E] [IsTopLieAlgebra E] (ι : n →ₗ⁅K⁆ E) (q : E →ₗ⁅K⁆ g),
      IsTopSplitExt ι q → ∃ (S : g →ₗ[K] LieDerivation K n n) (ω : g → g → n), IsFactorSystem S ω ∧ ExtEquivModel ι q S ω) := by
  refine ⟨fun S ω hfs => partA S ω hfs, ?_⟩
  intro E _ _ _ _ _ _ ι q hext
  exact partB ι q hext
