-- Prove2me | solution 1 for GlobalTheory.IsoALoc.isoA_locCo_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T05:41:41.947481+00:00
-- url     : https://prove2.me/submissions/2b658f67-f3af-4e0d-b219-f28cd5e216aa

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRel
import Definitions.hex_ca.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSplittingSplitOm
import Definitions.hex_09.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicHeisenbergActsByLocalSchrodinger
import Definitions.hex_ac.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerPreservesSchwartzBruhat
import Definitions.hex_43.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharacterNontrivialAtPlaces
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_53.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousAtPlace
import Definitions.hex_1f.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianTensorSkewHermitianLatticeOpenCompact
import Definitions.hex_d2.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicOrbitOrthogonalAtPlace
import Definitions.hex_48.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticIsotropicPlaneVanishesAdelic
import Definitions.hex_70.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermSkewAdaptedLocalModel
import Theorems.hex_6a.hex_b9.Thm_GlobalTheory_IsoALoc_pair_zero_of_form
import Theorems.hex_11.hex_c4.Thm_GlobalTheory_IsoALoc_pair_iota_left
import Theorems.hex_7f.hex_b1.Thm_GlobalTheory_IsoALoc_pair_conj_skew
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth
import Theorems.hex_f0.hex_f4.Thm_GlobalTheory_FinWeil_IsHeis_skew
import Theorems.hex_a0.hex_00.Thm_GlobalTheory_IdemModTwo_SplitAt_orth
import Theorems.hex_ee.hex_a3.Thm_GlobalTheory_IsoOrthLoc_locCo_form
import Theorems.hex_07.hex_21.Thm_GlobalTheory_IsoOrthLoc_sigma_sigma
import Theorems.hex_2d.hex_47.Thm_GlobalTheory_LatVacArith_hTens_vecMulVec
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_95.hex_e2.Thm_GlobalTheory_MixedLagr_hTens_vecMulVec
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_df.hex_65.Thm_GlobalTheory_SiegelSet_sigma_sigma
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open scoped GlobalTheory.VacAny
noncomputable section
open GlobalTheory GlobalTheory.IsoALoc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.IsoALoc
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (n n₁ d d₁ r s r' s' i₀ i₁ j₀ j₁ : ℕ) (X : Spc F E n) (X₁ : Spc F E n₁) (W : Spc F E d) (W₁ : Spc F E d₁)
    (H : Plane E n n₁) (H' : Plane E d d₁) (M : Model σ X W),
    B.IsGood σ → X.IsHerm σ B r s → W.IsSkew σ B r' s' → H.IsAdapted σ B X X₁ j₀ j₁ → H'.IsAdapted σ B W W₁ i₀ i₁ →
    ∀ v : Pl F, ∀ u ∈ isoA (F := F) H H', At (evFin F v) u → ∀ u' ∈ isoA (F := F) H H', At (evFin F v) u' →
      (GlobalTheory.LatVac.locCo M.co v u).1 ⬝ᵥ (GlobalTheory.LatVac.locCo M.co v u').2 -
        (GlobalTheory.LatVac.locCo M.co v u').1 ⬝ᵥ (GlobalTheory.LatVac.locCo M.co v u).2 = 0 := by
  intro F E _ _ _ _ _ σ B n n₁ d d₁ r s r' s' i₀ i₁ j₀ j₁ X X₁ W W₁ H H' M hB hX hW hH hH' v u hu _ u' hu' _
  have hσ := GlobalTheory.IsoOrthLoc.sigma_sigma hB.cm
  rw [GlobalTheory.IsoOrthLoc.locCo_form M.co v u u']
  suffices hs : symp (cA σ) (-1) (incM F X.J) (incM F W.J) u u' = 0 by rw [hs, map_zero]
  have hxx := pair_zero_of_form (F := F) σ X.J H.x H.x hH.xx
  have hww := pair_zero_of_form (F := F) σ W.J H'.x H'.x hH'.xx
  have hl : ∀ z, ∑ i, ∑ k, (incM F H'.ι *ᵥ z) i * incM F W.J i k * cA σ (incV F H'.x k) = 0 :=
    pair_iota_left σ W.J H'.ι H'.x (fun u => (hH'.orth u).1)
  have hr : ∀ z, ∑ i, ∑ k, incV F H'.x i * incM F W.J i k * cA σ ((incM F H'.ι *ᵥ z) k) = 0 := by
    intro z
    rw [pair_conj_skew σ hσ W.J hW.skew, hl z, map_zero, neg_zero]
  rcases hu with ⟨y, rfl⟩ | ⟨z, rfl⟩ <;> rcases hu' with ⟨y', rfl⟩ | ⟨z', rfl⟩
  · rw [symp, GlobalTheory.MixedLagr.hTens_vecMulVec, hww, mul_zero, mul_zero, map_zero]
  · rw [symp, GlobalTheory.MixedLagr.hTens_vecMulVec, hr, mul_zero, mul_zero, map_zero]
  · rw [symp, GlobalTheory.MixedLagr.hTens_vecMulVec, hl, mul_zero, mul_zero, map_zero]
  · rw [symp, GlobalTheory.MixedLagr.hTens_vecMulVec, hxx, zero_mul, mul_zero, map_zero]
end GlobalTheory.IsoALoc
