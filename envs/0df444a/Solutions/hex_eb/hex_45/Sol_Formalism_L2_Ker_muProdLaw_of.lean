-- Prove2me | solution 1 for Formalism.L2.Ker.muProdLaw_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T13:48:05.561401+00:00
-- url     : https://prove2.me/submissions/2ed417f3-68dc-4c03-89eb-d0afe6022843

import Mathlib
import Definitions.hex_2b.hex_6c.Def_Formalism_LocalToGlobal_KernelLattices_MuProd
import Definitions.hex_66.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PenultimateKernelDiamondInvariant
import Definitions.hex_89.hex_37.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_AbsoluteValueInertPrimes
import Definitions.hex_7b.hex_e1.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_TwistComponentsCompatibleSystem
import Definitions.hex_bb.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_TwistValueAtUniformizer
import Definitions.hex_60.hex_57.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_XiProd
import Definitions.hex_f1.hex_59.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_HeckeCharacterCompatibleSystem
import Definitions.hex_ab.hex_cb.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_MlZFacSupport
import Definitions.hex_b7.hex_86.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_HilbertNinetyNormOne
import Definitions.hex_4d.hex_1b.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_MqRowSGUnif
import Definitions.hex_d9.hex_7d.Def_Formalism_LocalToGlobal_Columns_RowFormsSel
import Definitions.hex_5d.hex_87.Def_Formalism_LocalToGlobal_Columns_DetChrJoint
import Definitions.hex_13.hex_9a.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures
import Theorems.hex_3d.hex_9a.Thm_Formalism_L2_Ker_md_muAtT_mul
import Theorems.hex_23.hex_55.Thm_Formalism_L2_Ker_md_prod
import Theorems.hex_fd.hex_fd.Thm_Formalism_L2_Col_CharT_WeilTied_ok
import Theorems.hex_c6.hex_00.Thm_Formalism_L2_Ker_hecke_character_infinity_type
import Theorems.hex_a9.hex_8a.Thm_Formalism_L2_Ker_hilbert_ninety_norm_one
import Theorems.hex_6d.hex_a7.Thm_Formalism_L2_Ker_mh_det_norm
import Theorems.hex_47.hex_66.Thm_Formalism_L2_Ker_ml_ratio
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
open Formalism.L2.Host
open Classical
variable {X : Fields} {Pr : Primes X} {R : Ranks} {W : Wts X Pr.Word R} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)} {G : ChGlob X R.m}
namespace Formalism.L2.Ker
theorem _root_.solution (hX : X.AbelianUnramifiedExtensionConditions) (hPr : Pr.Ok) (hsel : IsSel X sel) (hg : XiOffG Pr (mu : Chr X.F X.E X.K)) (hT : LawTies W Ch sel mu cst G)
    (i : ℕ) (hi : i < R.m) (e : X.Tau → ℤ) (he : ∀ τ, (e τ : ℚ) = (W.row τ).e ⟨i, hi⟩) (n : ℕ) :
    MuProdLaw n sel (rowSG Pr sel mu) (mUof Ch mu i) (muAtT Ch sel mu cst i) e := by
  intro γ N fr hN
  obtain ⟨x, hx⟩ := hilbert_ninety_norm_one X hX.ok _ (mh_det_norm γ)
  rw [ml_ratio hsel _ _ _ (md_muAtT_mul hX.ok hPr hsel hT i hi) γ N hN fr]
  congr 1
  apply G.σ₀.injective
  rw [hx, md_prod hX hPr hsel hg hT i hi x]
  obtain ⟨eta, hTd⟩ := hT.2.2.1
  obtain ⟨m, hm1, hm2⟩ := (hTd.mu0 ⟨i, hi⟩).inf
  rw [hecke_character_infinity_type X hX.ok G.σ₀ _ m e hm2 (fun τ => by
    have : (m τ : ℚ) = 2 * -(W.row τ).e ⟨i, hi⟩ := hm1 τ
    rw [← he τ] at this
    exact_mod_cast this) x, map_prod]
  refine Finset.prod_congr rfl fun τ _ => ?_
  rw [map_zpow₀]
end Formalism.L2.Ker
