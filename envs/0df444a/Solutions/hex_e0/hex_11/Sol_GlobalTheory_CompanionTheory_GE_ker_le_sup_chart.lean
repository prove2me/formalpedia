-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GE.ker_le_sup_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:42:04.626311+00:00
-- url     : https://prove2.me/submissions/ae0030af-e283-45d5-8b39-7c9e028beed6

import Mathlib
import Definitions.hex_ae.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VanIdealHomog
import Definitions.hex_c8.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemVanishingIdealIffKillsFormStatement
import Definitions.hex_0c.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartVanishingKillsFormMulPowStatement
import Definitions.hex_c3.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsPullbackOfKernelSupStatement
import Definitions.hex_7d.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningSectionHomogeneousFormStatement
import Definitions.hex_dc.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HomogeneousIdealLeThickening
import Theorems.hex_8a.hex_76.Thm_GlobalTheory_CompanionTheory_GE_exists_eq_formOn
import Theorems.hex_e3.hex_00.Thm_GlobalTheory_CompanionTheory_GE_homogeneousComponent_mem_map_C
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_11.hex_e3.Thm_GlobalTheory_CompanionTheory_GE_MemVan_KilledIn_add
import Theorems.hex_c3.hex_be.Thm_GlobalTheory_CompanionTheory_GE_MemVan_KilledIn_mul
import Theorems.hex_a5.hex_84.Thm_GlobalTheory_ProjSpace_formOn_add
import Theorems.hex_08.hex_25.Thm_GlobalTheory_ProjSpace_isAffineOpen_chart
import Theorems.hex_58.hex_7d.Thm_GlobalTheory_T_chart_vanishing_kills_form_mul_pow
import Theorems.hex_82.hex_3e.Thm_GlobalTheory_T_mem_vanishing_ideal_iff_kills_form
import Theorems.hex_8a.hex_b7.Thm_GlobalTheory_T_thickening_section_homogeneous_form
import Theorems.hex_2f.hex_58.Thm_P2M_GlobalTheory_ProjSpace_vPlus__app_formOn_eq_zero_iff_ec049f05a678
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Out MvPolynomial GlobalTheory.CompanionTheory.GE
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (PSpace)
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE
variable {R : Type} [CommRing R] {N : ℕ}
namespace GlobalTheory.CompanionTheory.GE
theorem _root_.solution {Y : Scheme.{0}} (I : Ideal R) (e : ℕ)
    (J : Ideal (MvPolynomial (Fin (N + 1)) R)) (hJ : HomogIdeal J)
    (φ : Y ⟶ PSpace R N) [QuasiCompact φ]
    (hge : ∀ f ∈ vanIdeal φ, ∀ k, ∃ m : ℕ, X k ^ m * f ∈
      J ⊔ (I ^ (e + 1)).map (C : R →+* MvPolynomial (Fin (N + 1)) R))
    (k : Fin (N + 1)) :
    (Scheme.Hom.ker φ).ideal ⟨GlobalTheory.ProjSpace.chart R N k, GlobalTheory.ProjSpace.isAffineOpen_chart R N k⟩ ≤
      (Scheme.Hom.ker (GlobalTheory.ProjSpace.vPlusι (homogOf J hJ))).ideal
          ⟨GlobalTheory.ProjSpace.chart R N k, GlobalTheory.ProjSpace.isAffineOpen_chart R N k⟩ ⊔
        (Scheme.Hom.ker (thickι R I N e)).ideal
          ⟨GlobalTheory.ProjSpace.chart R N k, GlobalTheory.ProjSpace.isAffineOpen_chart R N k⟩ := by
  intro s hs
  obtain ⟨n, a, ha, rfl⟩ := exists_eq_formOn k s
  rw [Scheme.Hom.ker_apply] at hs
  obtain ⟨m, h, hK⟩ := GlobalTheory.T.chart_vanishing_kills_form_mul_pow φ n a ha k hs
  obtain ⟨m', hm'⟩ := hge _ ((GlobalTheory.T.mem_vanishing_ideal_iff_kills_form φ _ _ h).2 hK) k
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 hm'
  have hb : (X k ^ m' * (X k ^ m * a) : MvPolynomial (Fin (N + 1)) R).IsHomogeneous (m' + (m + n)) :=
    (isHomogeneous_X_pow k m').mul h
  have hcu := homogeneousComponent_isHomogeneous (m' + (m + n)) u
  have hcv := homogeneousComponent_isHomogeneous (m' + (m + n)) v
  have hsum : homogeneousComponent (m' + (m + n)) u + homogeneousComponent (m' + (m + n)) v =
      X k ^ m' * (X k ^ m * a) := by
    rw [← map_add, huv, homogeneousComponent_of_mem hb, if_pos rfl]
  have e1 : GlobalTheory.ProjSpace.formOn (GlobalTheory.ProjSpace.chart R N k) k le_rfl n a ha =
      GlobalTheory.ProjSpace.formOn (GlobalTheory.ProjSpace.chart R N k) k le_rfl (m' + (m + n)) _ (hcu.add hcv) :=
    GlobalTheory.ProjFrac.frac_eq (by rw [hsum]; ring)
  rw [e1, GlobalTheory.ProjSpace.formOn_add hcu hcv]
  refine Submodule.add_mem_sup ?_ ?_
  · rw [Scheme.Hom.ker_apply]
    exact (GlobalTheory.ProjSpace.vPlusι_app_formOn_eq_zero_iff (homogOf J hJ) k hcu).2
      ⟨0, by rw [pow_zero, one_mul]; exact hJ _ _ hu⟩
  · exact (GlobalTheory.T.thickening_section_homogeneous_form I N e k).2 _ _ hcv (homogeneousComponent_mem_map_C hv)
end GlobalTheory.CompanionTheory.GE
