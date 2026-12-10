-- Prove2me | solution 1 for Formalism.L2.Ker.ml_muOff_gmap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T06:07:24.383882+00:00
-- url     : https://prove2.me/submissions/51844433-a483-4340-969b-06675fd41a51

import Mathlib
import Definitions.hex_2b.hex_6c.Def_Formalism_LocalToGlobal_KernelLattices_MuProd
import Definitions.hex_66.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PenultimateKernelDiamondInvariant
import Definitions.hex_ef.hex_01.Def_Formalism_LocalToGlobal_Columns_ReductionExistsInLatticeStabilizerHolds
import Definitions.hex_ab.hex_cb.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_MlZFacSupport
import Theorems.hex_b1.hex_af.Thm_Formalism_L2_Ker_ml_ordDet_gmap
import Theorems.hex_38.hex_d3.Thm_Formalism_L2_Ker_ml_zFac_support
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_17.hex_1c.Thm_Formalism_L2_Col_BasePi_ne_zero
import Theorems.hex_8f.hex_f8.Thm_Formalism_L2_Ker_frame_det_unit_almost_all_primes
import Theorems.hex_7b.hex_67.Thm_Formalism_L2_Ker_muFac_support
import Theorems.hex_b8.hex_43.Thm_Formalism_L2_Ker_muOff_eq
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
variable {X : Fields} {n : ℕ}
namespace Formalism.L2.Ker
theorem _root_.solution {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} (hsel : IsSel X sel) (SB : Finset (HeightOneSpectrum (𝓞 X.E)))
    (mU : HeightOneSpectrum (𝓞 X.E) → X.Kˣ) (γ : Sp X.E n ≃ₗ[X.E] Sp X.E n) (N : Submodule (𝓞 X.E) (Sp X.E n)) (hN : IsSdLat N) :
    muOff sel SB mU (gmap γ N) = (∏ᶠ v, zFac sel SB mU ((LinearEquiv.det γ : X.Eˣ) : X.E) v) * muOff sel SB mU N := by
  rw [muOff_eq, muOff_eq, ← finprod_mul_distrib (ml_zFac_support hsel SB mU _ (Units.ne_zero _))
    (muFac_support hsel SB mU (frame_det_unit_almost_all_primes n) N hN)]
  refine finprod_congr fun v => ?_
  unfold muFac zFac
  by_cases hv : ∃ P ∈ SB, P.asIdeal.under (𝓞 X.F) = v.asIdeal
  · rw [if_pos hv, if_pos hv, if_pos hv, one_mul]
  · rw [if_neg hv, if_neg hv, if_neg hv, ← Units.val_mul, ← zpow_add, ml_ordDet_gmap (sel v) N hN.1 γ]
end Formalism.L2.Ker
