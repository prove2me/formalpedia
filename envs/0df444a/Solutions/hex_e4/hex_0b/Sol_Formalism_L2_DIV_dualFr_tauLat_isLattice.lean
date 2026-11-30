-- Prove2me | solution 1 for Formalism.L2.DIV.dualFr_tauLat_isLattice
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T08:09:40.016283+00:00
-- url     : https://prove2.me/submissions/7e125cf7-4c1d-45b3-90ef-92cb9bd507fd

import Definitions.hex_9d.hex_91.Def_Formalism_LocalToGlobal_Columns_CoefModAt
import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Mathlib.Tactic
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
set_option maxHeartbeats 1000000

section
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions

section
variable {E F K : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Field K] [NumberField K] {n : ℕ}

theorem aux_f_mem (φ : E →+* K) (S : Set (Fin n → E)) {x : Fin n → E} (hx : x ∈ Submodule.span (𝓞 E) S) :
    du_f φ x ∈ Submodule.span (𝓞 K) (du_f φ '' S) := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero =>
    have : du_f φ (0 : Fin n → E) = 0 := by funext a; simp [du_f]
    rw [this]; exact zero_mem _
  | add x y _ _ hx hy =>
    have : du_f φ (x + y) = du_f φ x + du_f φ y := by funext a; simp [du_f]
    rw [this]; exact add_mem hx hy
  | smul r x _ hx =>
    have hr : IsIntegral ℤ (φ (r : E)) := (RingOfIntegers.isIntegral_coe r).map φ.toIntAlgHom
    have : du_f φ (r • x) = (⟨φ (r : E), hr⟩ : 𝓞 K) • du_f φ x := by
      funext a
      show φ ((r • x) a) = _
      rw [Pi.smul_apply, Pi.smul_apply, Algebra.smul_def, Algebra.smul_def, map_mul]
      rfl
    rw [this]; exact Submodule.smul_mem _ _ hx

theorem aux_tl_span (φ : E →+* K) (S : Set (Fin n → E)) :
    du_tl φ (Submodule.span (𝓞 E) S) = Submodule.span (𝓞 K) (du_f φ '' S) := by
  unfold du_tl
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    exact aux_f_mem φ S hx
  · exact Submodule.span_mono (Set.image_mono Submodule.subset_span)

theorem aux_tl_comp (ψ : F →+* K) (φ : E →+* F) (L : Submodule (𝓞 E) (Fin n → E)) :
    du_tl ψ (du_tl φ L) = du_tl (ψ.comp φ) L := by
  have h1 : du_tl φ L = Submodule.span (𝓞 F) (du_f φ '' (L : Set (Fin n → E))) := rfl
  rw [h1, aux_tl_span]
  unfold du_tl
  rw [Set.image_image]
  rfl

theorem aux_tl_lattice (φ : E →+* K) (L : Submodule (𝓞 E) (Fin n → E)) (hL : Submodule.IsLattice E L) :
    Submodule.IsLattice K (du_tl φ L) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨s, hs⟩ := hL.fg
    rw [← hs, aux_tl_span]
    exact Submodule.fg_span (s.finite_toSet.image _)
  · rw [eq_top_iff]
    intro y _
    have hbase : ∀ i : Fin n, (Pi.single i 1 : Fin n → K) ∈ Submodule.span K (du_tl φ L : Set (Fin n → K)) := by
      intro i
      have hi : (Pi.single i 1 : Fin n → E) ∈ Submodule.span E (L : Set (Fin n → E)) := by
        rw [hL.span_eq_top]; exact Submodule.mem_top
      have key : ∀ z ∈ Submodule.span E (L : Set (Fin n → E)),
          du_f φ z ∈ Submodule.span K (du_tl φ L : Set (Fin n → K)) := by
        intro z hz
        induction hz using Submodule.span_induction with
        | mem z hz => exact Submodule.subset_span (Submodule.subset_span ⟨z, hz, rfl⟩)
        | zero =>
          have : du_f φ (0 : Fin n → E) = 0 := by funext a; simp [du_f]
          rw [this]; exact zero_mem _
        | add x y _ _ hx hy =>
          have : du_f φ (x + y) = du_f φ x + du_f φ y := by funext a; simp [du_f]
          rw [this]; exact add_mem hx hy
        | smul r x _ hx =>
          have : du_f φ (r • x) = φ r • du_f φ x := by funext a; simp [du_f]
          rw [this]; exact Submodule.smul_mem _ _ hx
      have h := key _ hi
      have : du_f φ (Pi.single i 1 : Fin n → E) = Pi.single i 1 := by
        funext a
        simp only [du_f, Pi.single_apply]
        split_ifs <;> simp
      rwa [this] at h
    have hy : y = ∑ i, y i • (Pi.single i 1 : Fin n → K) := by
      funext a
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hy]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (hbase i))

theorem aux_gLat_lattice (g : GL (Fin n) K) (M : Submodule (𝓞 K) (Fin n → K)) (hM : Submodule.IsLattice K M) :
    Submodule.IsLattice K (gLat g M) := by
  refine ⟨hM.fg.map _, ?_⟩
  have h1 : (gLat g M : Set (Fin n → K)) = Matrix.mulVecLin (g : Matrix (Fin n) (Fin n) K) '' (M : Set (Fin n → K)) := rfl
  rw [h1, Submodule.span_image, hM.span_eq_top, Submodule.map_top, LinearMap.range_eq_top]
  intro y
  refine ⟨((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ y, ?_⟩
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]

theorem aux_one (c : K) : c ∈ (1 : Submodule (𝓞 K) K) ↔ ∃ r : 𝓞 K, (r : K) = c := by
  rw [Submodule.one_eq_range]
  rfl

theorem aux_DB (M : Submodule (𝓞 K) (Fin n → K)) (hM : Submodule.IsLattice K M) :
    ∃ (m : ℕ) (x φ : Fin m → Fin n → K), (∀ i, x i ∈ M) ∧ (∀ i, φ i ∈ dualFr M) ∧
      ∀ a b, ∑ i, x i a * φ i b = if a = b then 1 else 0 := by
  classical
  have hfin : Module.Finite (𝓞 K) M := Module.Finite.iff_fg.mpr hM.fg
  have htf : Module.IsTorsionFree (𝓞 K) (Fin n → K) := by infer_instance
  have htfM : Module.IsTorsionFree (𝓞 K) M := by infer_instance
  have hflat : Module.Flat (𝓞 K) M := by
    first
      | infer_instance
      | exact (IsDedekindDomain.flat_iff_torsion_eq_bot (𝓞 K) M).mpr (Submodule.isTorsionFree_iff_torsion_eq_bot.mp htfM)
      | (rw [IsDedekindDomain.flat_iff_torsion_eq_bot]; exact Submodule.torsion_eq_bot)
  have hfp : Module.FinitePresentation (𝓞 K) M := Module.finitePresentation_of_finite (𝓞 K) M
  have : Module.Projective (𝓞 K) M := Module.Flat.projective_of_finitePresentation
  obtain ⟨m, f, g, _, _, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective (𝓞 K) M
  let x : Fin m → M := fun i => f (Pi.single i 1)
  let co : Fin m → (M →ₗ[𝓞 K] 𝓞 K) := fun i => (LinearMap.proj i).comp g
  have recon : ∀ y : M, y = ∑ i, co i y • x i := by
    intro y
    have h1 : f (g y) = y := LinearMap.congr_fun hfg y
    have h2 : g y = ∑ i, (g y i) • (Pi.single i 1 : Fin m → 𝓞 K) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [← h1, h2]
    rw [map_sum]
    exact Finset.sum_congr rfl (fun i _ => by rw [map_smul]; rfl)
  obtain ⟨T, hTM, hTli⟩ : ∃ b : Module.Basis (Fin n) K (Fin n → K), (∀ j, b j ∈ M) ∧ True := by
    have hsp : Submodule.span K (M : Set (Fin n → K)) = ⊤ := hM.span_eq_top
    let B := Module.Basis.ofSpan (K := K) (V := Fin n → K) (s := (M : Set (Fin n → K))) (by rw [hsp])
    have hrange : Set.range B ⊆ (M : Set (Fin n → K)) := by
      rintro _ ⟨i, rfl⟩
      have hs := Module.Basis.ofSpan_subset (K := K) (V := Fin n → K) (s := (M : Set (Fin n → K))) (by rw [hsp])
      exact hs ⟨i, rfl⟩
    let e := B.indexEquiv (Pi.basisFun K (Fin n))
    refine ⟨B.reindex e, fun j => ?_, trivial⟩
    rw [Module.Basis.reindex_apply]
    exact hrange ⟨_, rfl⟩
  have hcoord : ∀ i : Fin m, ∃ φ : Fin n → K, ∀ y : M, φ ⬝ᵥ (y : Fin n → K) = (co i y : K) := by
    intro i
    let L : (Fin n → K) →ₗ[K] K := T.constr K (fun j => (co i ⟨T j, hTM j⟩ : K))
    have hL : ∀ y : M, L (y : Fin n → K) = (co i y : K) := by
      intro y
      have hden : ∃ d : 𝓞 K, d ≠ 0 ∧ ∃ c : Fin n → 𝓞 K, d • (y : Fin n → K) = ∑ j, c j • T j := by
        obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (𝓞 K))
          (fun j => T.repr (y : Fin n → K) j)
        choose c hc using hd
        refine ⟨d, nonZeroDivisors.ne_zero d.2, c, ?_⟩
        conv_lhs => rw [← T.sum_repr (y : Fin n → K)]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [← algebraMap_smul K (c j), hc j, smul_assoc]
      obtain ⟨d, hd0, c, hc⟩ := hden
      have hcM : d • y = ∑ j, c j • (⟨T j, hTM j⟩ : M) := by
        apply Subtype.ext
        rw [Submodule.coe_smul, hc, AddSubmonoidClass.coe_finset_sum]
        rfl
      have h1 := congrArg (fun z : M => (co i z : K)) hcM
      simp only [map_smul, map_sum, smul_eq_mul] at h1
      have h2 : L (d • (y : Fin n → K)) = L (∑ j, c j • T j) := by rw [hc]
      rw [← algebraMap_smul K d, map_smul, map_sum] at h2
      have h3 : ∀ j, L (c j • T j) = (c j : K) * (co i ⟨T j, hTM j⟩ : K) := by
        intro j
        rw [← algebraMap_smul K (c j), map_smul, smul_eq_mul]
        simp only [L, Module.Basis.constr_basis]
      rw [Finset.sum_congr rfl (fun j _ => h3 j), smul_eq_mul] at h2
      have h4 : (algebraMap (𝓞 K) K d) * (co i y : K) = ∑ j, (c j : K) * (co i ⟨T j, hTM j⟩ : K) := by
        have := h1
        push_cast at this
        exact this
      have hdK : algebraMap (𝓞 K) K d ≠ 0 := fun h => hd0 (RingOfIntegers.coe_injective (by rw [map_zero]; exact h))
      exact mul_left_cancel₀ hdK (h2.trans h4.symm)
    refine ⟨fun a => L (Pi.single a 1), fun y => ?_⟩
    rw [← hL y]
    have hy : (y : Fin n → K) = ∑ a, (y : Fin n → K) a • (Pi.single a 1 : Fin n → K) := by
      funext b
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hy]
    rw [map_sum]
    exact Finset.sum_congr rfl (fun a _ => by rw [map_smul, smul_eq_mul, mul_comm])
  choose φ hφ using hcoord
  refine ⟨m, fun i => (x i : Fin n → K), φ, fun i => (x i).2, fun i y hy => ?_, fun a b => ?_⟩
  · rw [aux_one]
    exact ⟨co i ⟨y, hy⟩, (hφ i ⟨y, hy⟩).symm⟩
  · have hid : ∀ v : Fin n → K, v = ∑ i, (φ i ⬝ᵥ v) • (x i : Fin n → K) := by
      have key : (LinearMap.id : (Fin n → K) →ₗ[K] (Fin n → K))
          = ∑ i, (T.constr K (fun j => φ i ⬝ᵥ T j)).smulRight (x i : Fin n → K) := by
        refine T.ext (fun j => ?_)
        rw [LinearMap.id_apply, LinearMap.sum_apply]
        simp only [LinearMap.smulRight_apply, Module.Basis.constr_basis]
        have h := congrArg (Subtype.val : M → (Fin n → K)) (recon ⟨T j, hTM j⟩)
        rw [AddSubmonoidClass.coe_finset_sum] at h
        refine h.trans (Finset.sum_congr rfl (fun i _ => ?_))
        rw [hφ i ⟨T j, hTM j⟩, algebraMap_smul]
        rfl
      intro v
      have hc : ∀ i, T.constr K (fun j => φ i ⬝ᵥ T j) v = φ i ⬝ᵥ v := by
        intro i
        have hg : ∀ w : Fin n → K, (∑ a, φ i a • LinearMap.proj (R := K) (φ := fun _ : Fin n => K) a) w = φ i ⬝ᵥ w := by
          intro w
          simp [LinearMap.sum_apply, dotProduct]
        have : T.constr K (fun j => φ i ⬝ᵥ T j) = ∑ a, φ i a • LinearMap.proj (R := K) (φ := fun _ : Fin n => K) a := by
          refine T.ext (fun j => ?_)
          rw [Module.Basis.constr_basis, hg]
        rw [this, hg]
      have h := LinearMap.congr_fun key v
      rw [LinearMap.id_apply, LinearMap.sum_apply] at h
      refine h.trans (Finset.sum_congr rfl (fun i _ => ?_))
      rw [LinearMap.smulRight_apply, hc]
    have h := congrFun (hid (Pi.single b 1)) a
    rw [Pi.single_apply, Finset.sum_apply] at h
    rw [h]
    exact Finset.sum_congr rfl (fun i _ => by rw [dotProduct_single, mul_one, Pi.smul_apply, smul_eq_mul, mul_comm])

theorem aux_dual_rec (M : Submodule (𝓞 K) (Fin n → K)) {m : ℕ} (x φ : Fin m → Fin n → K)
    (h : ∀ a b, ∑ i, x i a * φ i b = if a = b then 1 else 0) (ψ : Fin n → K) :
    ψ = ∑ i, (ψ ⬝ᵥ x i) • φ i := by
  funext b
  rw [Finset.sum_apply]
  have : ∑ i, ((ψ ⬝ᵥ x i) • φ i) b = ∑ a, ψ a * ∑ i, x i a * φ i b := by
    simp only [Pi.smul_apply, smul_eq_mul, dotProduct, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun i _ => mul_assoc _ _ _))
  rw [this]
  simp only [h, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem aux_dual_lattice (M : Submodule (𝓞 K) (Fin n → K)) (hM : Submodule.IsLattice K M) :
    Submodule.IsLattice K (dualFr M) := by
  classical
  obtain ⟨m, x, φ, hx, hφ, hid⟩ := aux_DB M hM
  have hspanD : dualFr M = Submodule.span (𝓞 K) (Set.range φ) := by
    apply le_antisymm
    · intro ψ hψ
      rw [aux_dual_rec M x φ hid ψ]
      refine Submodule.sum_mem _ (fun i _ => ?_)
      obtain ⟨r, hr⟩ := (aux_one _).mp (hψ _ (hx i))
      rw [← hr, algebraMap_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact hφ i
  refine ⟨by rw [hspanD]; exact Submodule.fg_span (Set.finite_range _), ?_⟩
  rw [eq_top_iff]
  intro v _
  have hv : v = ∑ i, (v ⬝ᵥ x i) • φ i := aux_dual_rec M x φ hid v
  rw [hv]
  exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (hφ i)))

theorem aux_dual_tl (ψ0 : E →+* K) (L : Submodule (𝓞 E) (Fin n → E)) (hL : Submodule.IsLattice E L) :
    dualFr (du_tl ψ0 L) = du_tl ψ0 (dualFr L) := by
  classical
  obtain ⟨m, x, φ, hx, hφ, hid⟩ := aux_DB L hL
  have hdot : ∀ a b : Fin n → E, du_f ψ0 a ⬝ᵥ du_f ψ0 b = ψ0 (a ⬝ᵥ b) := by
    intro a b
    simp only [dotProduct, du_f, map_sum, map_mul]
  have hint : ∀ r : 𝓞 E, ∃ s : 𝓞 K, (s : K) = ψ0 (r : E) := fun r =>
    ⟨⟨ψ0 (r : E), (RingOfIntegers.isIntegral_coe r).map ψ0.toIntAlgHom⟩, rfl⟩
  apply le_antisymm
  · intro χ hχ
    have hid' : ∀ a b, ∑ i, du_f ψ0 (x i) a * du_f ψ0 (φ i) b = if a = b then 1 else 0 := by
      intro a b
      have := congrArg ψ0 (hid a b)
      rw [map_sum] at this
      simp only [du_f]
      simp only [map_mul] at this
      rw [this]
      split_ifs <;> simp
    rw [aux_dual_rec (du_tl ψ0 L) (fun i => du_f ψ0 (x i)) (fun i => du_f ψ0 (φ i)) hid' χ]
    refine Submodule.sum_mem _ (fun i _ => ?_)
    have hmem : du_f ψ0 (x i) ∈ du_tl ψ0 L := Submodule.subset_span ⟨x i, hx i, rfl⟩
    obtain ⟨r, hr⟩ := (aux_one _).mp (hχ _ hmem)
    rw [← hr, algebraMap_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨φ i, hφ i, rfl⟩)
  · unfold du_tl
    rw [Submodule.span_le]
    rintro _ ⟨a, ha, rfl⟩ y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨b, hb, rfl⟩ := hy
      rw [hdot, aux_one]
      obtain ⟨r, hr⟩ := (aux_one _).mp (ha b hb)
      obtain ⟨s, hs⟩ := hint r
      exact ⟨s, hs.trans (by rw [hr])⟩
    | zero => rw [dotProduct_zero]; exact zero_mem _
    | add p q _ _ hp hq => rw [dotProduct_add]; exact add_mem hp hq
    | smul r p _ hp => rw [dotProduct_smul]; exact Submodule.smul_mem _ _ hp
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] {ι : Type} [Fintype ι] {n : ℕ}
  (emb : ι → E →+* K) (lam : ι → DomWeight n)
theorem _root_.solution (τ : ι) (L : Submodule (𝓞 E) (Fin n → E)) (hL : Submodule.IsLattice E L) :
    Submodule.IsLattice K (dualFr (tauLat emb τ L))  := by
  have h : tauLat emb τ L = du_tl (emb τ) L := rfl
  rw [h]
  exact aux_dual_lattice _ (aux_tl_lattice (emb τ) L hL)

