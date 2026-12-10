-- Prove2me | solution 1 for FiniteEnergyPlane.contDiffOn_family_of_deriv_sequence_of_totallyReal_boundary
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-10T11:31:11.158115+00:00
-- url     : https://prove2.me/submissions/270774ac-d104-4869-9b42-261d11231d59
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting
import Mathlib.Analysis.Calculus.Deriv.Basic
import Theorems.hex_26.hex_0c.Thm_FiniteEnergyPlane_isJHolomorphicOn_tangent_of_family
import Theorems.hex_44.hex_65.Thm_FiniteEnergyPlane_exists_velocity_mem_range_fderiv_of_mem_image
import Theorems.hex_c7.hex_8f.Thm_FiniteEnergyPlane_tangentMap_injective_immersion_totallyReal
import Theorems.hex_98.hex_2c.Thm_FiniteEnergyPlane_hasDerivAt_fderivWithin_slice
import Theorems.hex_30.hex_e5.Thm_FiniteEnergyPlane_contDiffOn_prod_of_deriv_slices
import Theorems.hex_de.hex_8a.Thm_FiniteEnergyPlane_continuousOn_iteratedFDerivWithin_family_of_totallyReal_boundary
import Theorems.hex_86.hex_2c.Thm_JHolomorphic_isAlmostComplexOn_tangent
import Theorems.hex_78.hex_1d.Thm_FiniteEnergyPlane_contDiffOn_closedBall_of_totallyReal_boundary
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Normed.Operator.Prod



set_option autoImplicit false
namespace FiniteEnergyPlane
open Metric Filter Topology
open scoped ContDiff

universe u₁ u₂

set_option maxHeartbeats 1000000 in
theorem contDiffOn_family_of_deriv_sequence_of_totallyReal_boundary_aux {E : Type u₁} {F : Type u₂}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (J : E → E →L[ℝ] E) (O : Set E) (hJ : JHolomorphic.IsAlmostComplexOn J O)
    (f : F → E) (U : Set F) (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hfinj : Set.InjOn f U)
    (hfimm : ∀ y ∈ U, Function.Injective (fderiv ℝ f y))
    (K : Set F) (hK : IsCompact K) (hKU : K ⊆ U)
    (htr : ∀ y ∈ K, IsCompl (LinearMap.range (fderiv ℝ f y : F →ₗ[ℝ] E))
      ((LinearMap.range (fderiv ℝ f y : F →ₗ[ℝ] E)).map (J (f y) : E →ₗ[ℝ] E)))
    (I : Set ℝ) (hI : IsOpen I) (w : ℕ → ℝ × ℂ → E)
    (hw : ∀ k, ContinuousOn (w k) (I ×ˢ closedBall 0 1))
    (hw1 : ∀ k, ∀ τ ∈ I, ContDiffOn ℝ 1 (fun z => w k (τ, z)) (closedBall 0 1))
    (hw' : ∀ k, ContinuousOn (fun p : ℝ × ℂ =>
      fderivWithin ℝ (fun z => w k (p.1, z)) (closedBall 0 1) p.2) (I ×ˢ closedBall 0 1))
    (hder : ∀ k, ∀ p ∈ I ×ˢ closedBall (0 : ℂ) 1,
      HasDerivAt (fun τ => w k (τ, p.2)) (w (k + 1) p) p.1)
    (hmaps : Set.MapsTo (w 0) (I ×ˢ closedBall 0 1) O)
    (hhol : ∀ τ ∈ I, JHolomorphic.IsJHolomorphicOn J (ball 0 1) (fun z => w 0 (τ, z)))
    (hbd : ∀ τ ∈ I, ∀ z ∈ sphere (0 : ℂ) 1, w 0 (τ, z) ∈ f '' K) (n : ℕ) :
    ContDiffOn ℝ n (w 0) (I ×ˢ closedBall 0 1) := by
  have hDc : Convex ℝ (closedBall (0 : ℂ) 1) := convex_closedBall _ _
  have hDi : (interior (closedBall (0 : ℂ) 1)).Nonempty := by
    rw [interior_closedBall _ one_ne_zero]; exact ⟨0, by simp⟩
  have hDu : UniqueDiffOn ℝ (closedBall (0 : ℂ) 1) := uniqueDiffOn_convex hDc hDi
  have key : ∀ k : ℕ, ∀ (E : Type u₁) (F : Type u₂)
      [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      (J : E → E →L[ℝ] E) (O : Set E) (_ : JHolomorphic.IsAlmostComplexOn J O)
      (f : F → E) (U : Set F) (_ : IsOpen U) (_ : ContDiffOn ℝ ∞ f U) (_ : Set.InjOn f U)
      (_ : ∀ y ∈ U, Function.Injective (fderiv ℝ f y))
      (K : Set F) (_ : IsCompact K) (_ : K ⊆ U)
      (_ : ∀ y ∈ K, IsCompl (LinearMap.range (fderiv ℝ f y : F →ₗ[ℝ] E))
        ((LinearMap.range (fderiv ℝ f y : F →ₗ[ℝ] E)).map (J (f y) : E →ₗ[ℝ] E)))
      (I : Set ℝ) (_ : IsOpen I) (w : ℕ → ℝ × ℂ → E)
      (_ : ∀ k, ContinuousOn (w k) (I ×ˢ closedBall 0 1))
      (_ : ∀ k, ∀ τ ∈ I, ContDiffOn ℝ 1 (fun z => w k (τ, z)) (closedBall 0 1))
      (_ : ∀ k, ContinuousOn (fun p : ℝ × ℂ =>
        fderivWithin ℝ (fun z => w k (p.1, z)) (closedBall 0 1) p.2) (I ×ˢ closedBall 0 1))
      (_ : ∀ k, ∀ p ∈ I ×ˢ closedBall (0 : ℂ) 1,
        HasDerivAt (fun τ => w k (τ, p.2)) (w (k + 1) p) p.1)
      (_ : Set.MapsTo (w 0) (I ×ˢ closedBall 0 1) O)
      (_ : ∀ τ ∈ I, JHolomorphic.IsJHolomorphicOn J (ball 0 1) (fun z => w 0 (τ, z)))
      (_ : ∀ τ ∈ I, ∀ z ∈ sphere (0 : ℂ) 1, w 0 (τ, z) ∈ f '' K),
      (∀ τ ∈ I, ContDiffOn ℝ ∞ (fun z => w k (τ, z)) (closedBall 0 1)) ∧
      ∀ a : ℕ, ContinuousOn (fun p : ℝ × ℂ =>
        iteratedFDerivWithin ℝ a (fun z => w k (p.1, z)) (closedBall 0 1) p.2)
        (I ×ˢ closedBall 0 1) := by
    intro k
    induction k with
    | zero =>
      intro E F _ _ _ _ _ _ J O hJ f U hU hf hfinj hfimm K hK hKU htr I hI w hw hw1 hw' hder
        hmaps hhol hbd
      exact ⟨fun τ hτ => contDiffOn_closedBall_of_totallyReal_boundary J O hJ f U hU hf hfinj hfimm
          K hK hKU htr _ (hw1 0 τ hτ) (hhol τ hτ) (fun z hz => hmaps (Set.mk_mem_prod hτ hz))
          (hbd τ hτ),
        continuousOn_iteratedFDerivWithin_family_of_totallyReal_boundary J O hJ f U hU hf hfinj
          hfimm K hK hKU htr I (w 0) (hw 0) (hw1 0) (hw' 0) hmaps hhol hbd⟩
    | succ k ih =>
      intro E F _ _ _ _ _ _ J O hJ f U hU hf hfinj hfimm K hK hKU htr I hI w hw hw1 hw' hder
        hmaps hhol hbd
      -- local statement near each parameter
      have hloc : ∀ τ₀ ∈ I, ∃ I' : Set ℝ, IsOpen I' ∧ τ₀ ∈ I' ∧ I' ⊆ I ∧
          (∀ τ ∈ I', ContDiffOn ℝ ∞ (fun z => w (k + 1) (τ, z)) (closedBall 0 1)) ∧
          ∀ a : ℕ, ContinuousOn (fun p : ℝ × ℂ =>
            iteratedFDerivWithin ℝ a (fun z => w (k + 1) (p.1, z)) (closedBall 0 1) p.2)
            (I' ×ˢ closedBall 0 1) := by
        intro τ₀ hτ₀
        obtain ⟨r, hr, hrI⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hI.mem_nhds hτ₀)
        have hcpt : IsCompact (closedBall τ₀ r ×ˢ closedBall (0 : ℂ) 1) :=
          (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
        have hsub : closedBall τ₀ r ×ˢ closedBall (0 : ℂ) 1 ⊆ I ×ˢ closedBall 0 1 :=
          Set.prod_mono hrI subset_rfl
        set K₀ : Set E := w 0 '' (closedBall τ₀ r ×ˢ closedBall (0 : ℂ) 1) with hK₀
        have hK₀c : IsCompact K₀ := hcpt.image_of_continuousOn ((hw 0).mono hsub)
        have hK₀O : K₀ ⊆ O := by
          rintro _ ⟨p, hp, rfl⟩; exact hmaps (hsub hp)
        obtain ⟨M, hM⟩ := hcpt.exists_bound_of_continuousOn ((hw 1).mono hsub)
        obtain ⟨C, hC⟩ := exists_velocity_mem_range_fderiv_of_mem_image f U hU hf hfinj hfimm K hK
          hKU
        obtain ⟨t1, t2, t3, t4⟩ := tangentMap_injective_immersion_totallyReal f U hU hf hfinj hfimm
        set K₁ : Set F := K ∩ f ⁻¹' K₀ with hK₁
        have hK₁c : IsCompact K₁ :=
          hK.of_isClosed_subset ((hf.continuousOn.mono hKU).preimage_isClosed_of_isClosed
            hK.isClosed hK₀c.isClosed) Set.inter_subset_left
        have hballI : ball τ₀ r ⊆ I := ball_subset_closedBall.trans hrI
        have hbsub : ball τ₀ r ×ˢ closedBall (0 : ℂ) 1 ⊆ I ×ˢ closedBall 0 1 :=
          Set.prod_mono hballI subset_rfl
        have hfdW : ∀ j, ∀ τ ∈ I, ∀ z ∈ closedBall (0 : ℂ) 1,
            fderivWithin ℝ (fun z => (w j (τ, z), w (j + 1) (τ, z))) (closedBall 0 1) z =
              (fderivWithin ℝ (fun z => w j (τ, z)) (closedBall 0 1) z).prod
                (fderivWithin ℝ (fun z => w (j + 1) (τ, z)) (closedBall 0 1) z) := by
          intro j τ hτ z hz
          exact (((hw1 j τ hτ).differentiableOn (by simp) z hz).hasFDerivWithinAt.prodMk
            ((hw1 (j + 1) τ hτ).differentiableOn (by simp) z hz).hasFDerivWithinAt).fderivWithin
            (hDu z hz)
        have H := ih (E × E) (F × F) _ (O ×ˢ Set.univ) (JHolomorphic.isAlmostComplexOn_tangent J O hJ)
          (fun p : F × F => (f p.1, fderiv ℝ f p.1 p.2)) (U ×ˢ Set.univ) (hU.prod isOpen_univ)
          t1 t2 t3 (K₁ ×ˢ closedBall 0 (|C| * M)) (hK₁c.prod (isCompact_closedBall _ _))
          (Set.prod_mono (Set.inter_subset_left.trans hKU) (Set.subset_univ _))
          (by
            rintro p hp
            have hfO : f p.1 ∈ O := hK₀O hp.1.2
            refine t4 J p ⟨hKU hp.1.1, Set.mem_univ _⟩ ?_ (htr p.1 hp.1.1)
            intro a b hab
            have h2 := fun x => DFunLike.congr_fun (hJ.2.2 (f p.1) hfO) x
            have ha := h2 a
            have hb := h2 b
            simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply,
              ContinuousLinearMap.id_apply] at ha hb
            rw [hab, hb] at ha
            exact (neg_injective ha).symm)
          (ball τ₀ r) isOpen_ball (fun j p => (w j p, w (j + 1) p))
          (fun j => ((hw j).mono hbsub).prodMk ((hw (j + 1)).mono hbsub))
          (fun j τ hτ => (hw1 j τ (hballI hτ)).prodMk (hw1 (j + 1) τ (hballI hτ)))
          (fun j => by
            refine ContinuousOn.congr (f := fun p : ℝ × ℂ =>
              (fderivWithin ℝ (fun z => w j (p.1, z)) (closedBall 0 1) p.2).prod
                (fderivWithin ℝ (fun z => w (j + 1) (p.1, z)) (closedBall 0 1) p.2)) ?_
              (fun p hp => hfdW j p.1 (hballI hp.1) p.2 hp.2)
            exact (ContinuousLinearMap.prodₗᵢ (𝕜 := ℝ) (E := ℂ) (F := E) (G := E) ℝ).continuous.comp_continuousOn
              (((hw' j).mono hbsub).prodMk ((hw' (j + 1)).mono hbsub)))
          (fun j p hp => (hder j p (hbsub hp)).prodMk (hder (j + 1) p (hbsub hp)))
          (fun p hp => ⟨hmaps (hbsub hp), Set.mem_univ _⟩)
          (by
            intro τ hτ
            have hτI := hballI hτ
            refine isJHolomorphicOn_tangent_of_family J O hJ (ball 0 1) (w 0)
              (fun z => w 1 (τ, z)) τ ?_ ?_ ?_ ?_ ?_
            · filter_upwards [hI.mem_nhds hτI] with s hs using hhol s hs
            · exact fun z hz => hmaps ⟨hτI, ball_subset_closedBall hz⟩
            · exact fun z hz => ((hw1 1 τ hτI).differentiableOn (by simp) z
                (ball_subset_closedBall hz)).differentiableAt (closedBall_mem_nhds_of_mem hz)
            · exact fun z hz => hder 0 (τ, z) ⟨hτI, ball_subset_closedBall hz⟩
            · intro z hz
              have h := hasDerivAt_fderivWithin_slice hI hDc hDi (w 0) (w 1)
                (fun s hs => (hw1 0 s hs).differentiableOn (by simp))
                (fun s hs => (hw1 1 s hs).differentiableOn (by simp)) (hw 1) (hw' 1) (hder 0)
                (τ, z) ⟨hτI, ball_subset_closedBall hz⟩
              simpa only [fderivWithin_of_mem_nhds (closedBall_mem_nhds_of_mem hz)] using h)
          (by
            intro τ hτ z hz
            have hτI := hballI hτ
            have hzD := sphere_subset_closedBall hz
            obtain ⟨y, hyK, η, hy, hη, hηC⟩ := hC (fun s => w 0 (s, z)) (w 1 (τ, z)) τ
              (hder 0 (τ, z) ⟨hτI, hzD⟩)
              (by filter_upwards [hI.mem_nhds hτI] with s hs using hbd s hs z hz)
            refine ⟨(y, η), ⟨⟨hyK, ?_⟩, ?_⟩, ?_⟩
            · show f y ∈ K₀
              rw [hy]; exact ⟨(τ, z), ⟨ball_subset_closedBall hτ, hzD⟩, rfl⟩
            · rw [mem_closedBall_zero_iff]
              have hMz := hM (τ, z) ⟨ball_subset_closedBall hτ, hzD⟩
              exact hηC.trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)).trans
                (mul_le_mul_of_nonneg_left hMz (abs_nonneg C)))
            · exact Prod.ext hy hη)
        refine ⟨ball τ₀ r, isOpen_ball, mem_ball_self hr, hballI,
          fun τ hτ => (H.1 τ hτ).snd, fun a => ?_⟩
        have hcomp : ∀ p ∈ ball τ₀ r ×ˢ closedBall (0 : ℂ) 1,
            iteratedFDerivWithin ℝ a (fun z => w (k + 1) (p.1, z)) (closedBall 0 1) p.2 =
            (ContinuousLinearMap.snd ℝ E E).compContinuousMultilinearMap
              (iteratedFDerivWithin ℝ a (fun z => (w k (p.1, z), w (k + 1) (p.1, z)))
                (closedBall 0 1) p.2) := by
          intro p hp
          exact (ContinuousLinearMap.snd ℝ E E).iteratedFDerivWithin_comp_left
            ((H.1 p.1 hp.1).contDiffWithinAt hp.2) hDu hp.2
            (by exact_mod_cast (le_top : (a : ℕ∞) ≤ ⊤))
        refine ContinuousOn.congr ?_ hcomp
        exact (ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin a => ℂ) (E × E) E
          (ContinuousLinearMap.snd ℝ E E)).continuous.comp_continuousOn (H.2 a)
      refine ⟨fun τ hτ => ?_, fun a p hp => ?_⟩
      · obtain ⟨I', -, hmem, -, h1, -⟩ := hloc τ hτ
        exact h1 τ hmem
      · obtain ⟨I', hI'o, hmem, -, -, h2⟩ := hloc p.1 hp.1
        refine (h2 a p ⟨hmem, hp.2⟩).mono_of_mem_nhdsWithin ?_
        refine mem_nhdsWithin.2 ⟨I' ×ˢ Set.univ, hI'o.prod isOpen_univ, ⟨hmem, Set.mem_univ _⟩, ?_⟩
        rintro q ⟨hq1, hq2⟩
        exact ⟨hq1.1, hq2.2⟩
  have hk := fun k => key k E F J O hJ f U hU hf hfinj hfimm K hK hKU htr I hI w hw hw1 hw' hder
    hmaps hhol hbd
  exact contDiffOn_prod_of_deriv_slices.{0, u₁} hI hDc hDi w (fun k => (hk k).1)
    (fun k => (hk k).2) hder n

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

theorem solution {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (J : E → E →L[ℝ] E) (O : Set E) (hJ : JHolomorphic.IsAlmostComplexOn J O)
    (f : F → E) (U : Set F) (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hfinj : Set.InjOn f U)
    (hfimm : ∀ y ∈ U, Function.Injective (fderiv ℝ f y))
    (K : Set F) (hK : IsCompact K) (hKU : K ⊆ U)
    (htr : ∀ y ∈ K, IsCompl (LinearMap.range (fderiv ℝ f y : F →ₗ[ℝ] E))
      ((LinearMap.range (fderiv ℝ f y : F →ₗ[ℝ] E)).map (J (f y) : E →ₗ[ℝ] E)))
    (I : Set ℝ) (hI : IsOpen I) (w : ℕ → ℝ × ℂ → E)
    (hw : ∀ k, ContinuousOn (w k) (I ×ˢ closedBall 0 1))
    (hw1 : ∀ k, ∀ τ ∈ I, ContDiffOn ℝ 1 (fun z => w k (τ, z)) (closedBall 0 1))
    (hw' : ∀ k, ContinuousOn (fun p : ℝ × ℂ =>
      fderivWithin ℝ (fun z => w k (p.1, z)) (closedBall 0 1) p.2) (I ×ˢ closedBall 0 1))
    (hder : ∀ k, ∀ p ∈ I ×ˢ closedBall (0 : ℂ) 1,
      HasDerivAt (fun τ => w k (τ, p.2)) (w (k + 1) p) p.1)
    (hmaps : Set.MapsTo (w 0) (I ×ˢ closedBall 0 1) O)
    (hhol : ∀ τ ∈ I, JHolomorphic.IsJHolomorphicOn J (ball 0 1) (fun z => w 0 (τ, z)))
    (hbd : ∀ τ ∈ I, ∀ z ∈ sphere (0 : ℂ) 1, w 0 (τ, z) ∈ f '' K) (n : ℕ) :
    ContDiffOn ℝ n (w 0) (I ×ˢ closedBall 0 1) :=
  contDiffOn_family_of_deriv_sequence_of_totallyReal_boundary_aux J O hJ f U hU hf hfinj hfimm K hK hKU htr I hI w hw hw1 hw' hder hmaps hhol hbd n
