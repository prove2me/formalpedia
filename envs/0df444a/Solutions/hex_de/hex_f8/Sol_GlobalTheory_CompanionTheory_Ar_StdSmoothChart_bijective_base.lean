-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.StdSmoothChart.bijective_base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:25:00.740097+00:00
-- url     : https://prove2.me/submissions/a4c30eb8-e306-41f3-8cf9-496459a6cd5c

import Mathlib
import Definitions.hex_a7.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_OneLeftSpMap
import Definitions.hex_ac.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ImplicitFunctionHolomorphicStatement
import Definitions.hex_8e.hex_d0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AnChart
import Definitions.hex_fa.hex_df.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DerivationDeterminesChart
import Theorems.hex_03.hex_e9.Thm_GlobalTheory_CompanionTheory_Ar_StdSmoothChart_dirDeriv_X
import Theorems.hex_7b.hex_f4.Thm_GlobalTheory_CompanionTheory_Ar_StdSmoothChart_algebraMap_ring_eq
import Theorems.hex_e4.hex_c3.Thm_GlobalTheory_CompanionTheory_Ar_StdSmoothChart_der_eq_dirDeriv
import Theorems.hex_ac.hex_e1.Thm_GlobalTheory_CompanionTheory_Ar_StdSmoothChart_exists_der
import Theorems.hex_d6.hex_8a.Thm_GlobalTheory_CompanionTheory_Ar_StdSmoothChart_exists_dir
import Theorems.hex_ea.hex_c0.Thm_GlobalTheory_CompanionTheory_Ar_StdSmoothChart_algebraMap_relation
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.StdSmoothChart
open MvPolynomial
variable {R A ι σ : Type} [CommRing R] [CommRing A] [Algebra R A] [Fintype σ]
namespace GlobalTheory.CompanionTheory.Ar.StdSmoothChart
theorem _root_.solution [Fintype ι] (P : Algebra.SubmersivePresentation R A ι σ) (χ₀ : A →+* ℂ)
    {g : ℕ} (t : Fin g → A) (T : Fin g → MvPolynomial ι R)
    (hT : ∀ c, algebraMap P.Ring A (T c) = t c)
    (hinj : ∀ D : A →+ ℂ, (∀ r, D (algebraMap R A r) = 0) →
      (∀ x y, D (x * y) = χ₀ x * D y + χ₀ y * D x) → (∀ c, D (t c) = 0) → D = 0)
    (hsurj : ∀ c, ∃ D : A →+ ℂ, (∀ r, D (algebraMap R A r) = 0) ∧
      (∀ x y, D (x * y) = χ₀ x * D y + χ₀ y * D x) ∧ ∀ c', D (t c') = if c = c' then 1 else 0)
    (F : (ι → ℂ) →L[ℂ] (σ ⊕ Fin g → ℂ))
    (hF : ∀ v j, F v j = dirDeriv (χ₀.comp (algebraMap R A)) (fun i => χ₀ (P.val i)) v
      (Sum.elim P.relation T j)) :
    Function.Bijective F := by
  classical
  constructor
  · refine (injective_iff_map_eq_zero F).2 fun v hv => ?_
    have hv' : ∀ j, dirDeriv (χ₀.comp (algebraMap R A)) (fun i => χ₀ (P.val i)) v
        (Sum.elim P.relation T j) = 0 := fun j => by rw [← hF, hv]; rfl
    obtain ⟨D, h0, hL, hD⟩ := exists_der P (χ₀.comp (algebraMap R A)) (fun i => χ₀ (P.val i)) v
      (fun j => by rw [← algebraMap_ring_eq, algebraMap_relation, map_zero])
      (fun j => hv' (Sum.inl j)) χ₀ (fun p => algebraMap_ring_eq P χ₀ p)
    have hD0 : D = 0 := hinj D h0 hL fun c => by
      rw [← hT c, hD]; exact hv' (Sum.inr c)
    funext i
    have := hD (X i)
    rw [hD0, dirDeriv_X] at this
    exact this.symm
  · intro w
    obtain ⟨v₁, hv₁⟩ := exists_dir P χ₀ (fun j => w (Sum.inl j))
    choose Dc h0 hL hDc using hsurj
    have hFc : ∀ c j, F (fun i => Dc c (P.val i)) j =
        Dc c (algebraMap P.Ring A (Sum.elim P.relation T j)) := fun c j => by
      rw [hF, der_eq_dirDeriv P χ₀ (Dc c) (h0 c) (hL c)]
    refine ⟨v₁ + ∑ c, (w (Sum.inr c) - F v₁ (Sum.inr c)) • (fun i => Dc c (P.val i)), ?_⟩
    rw [map_add, map_sum]
    funext j
    simp only [map_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hFc]
    rcases j with j | c'
    · simp only [Sum.elim_inl, algebraMap_relation, map_zero, mul_zero, Finset.sum_const_zero,
        add_zero]
      rw [hF]
      exact hv₁ j
    · simp only [Sum.elim_inr, hT, hDc, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
      ring
end GlobalTheory.CompanionTheory.Ar.StdSmoothChart
