-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DualCusp.isCuspidal_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:11:02.326138+00:00
-- url     : https://prove2.me/submissions/c6d4f58e-c214-477a-8448-2b9f134cf5b0

import Mathlib
import Definitions.hex_b9.hex_1b.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_GelfandKazhdanDuality_IsCuspFormDualMap
import Definitions.hex_3a.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothConjugateInverseMem
import Definitions.hex_2e.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartStarInvT
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_9c.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspFormConjugateInverse
import Theorems.hex_94.hex_ee.Thm_GlobalTheory_CompanionTheory_DualCusp_phiU_eq
import Theorems.hex_d8.hex_84.Thm_GlobalTheory_CompanionTheory_DualCusp_invA_eq
import Theorems.hex_a7.hex_10.Thm_GlobalTheory_CompanionTheory_DualCusp_blockMap_id_mem_ratN
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix MeasureTheory Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.ContraPair GlobalTheory.DiscSpec
open PositivityTheory.PRW.GKD GlobalTheory.SmGL GlobalTheory.ThetaPull
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DualCusp
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.CompanionTheory.DualCusp
theorem _root_.solution {φ : GA E a → ℂ} (hl : ∀ γ g, φ (ratGL E a γ * g) = φ g) (hφ : IsCuspidal φ) :
    IsCuspidal fun g => star (φ (invA E a g)) := by
  intro r h0 h1 _ _ μ 𝓕 hμ hF g
  obtain ⟨s, h⟩ : ∃ s, r + s = a := ⟨a - r, by omega⟩
  have h' : s + r = a := by omega
  let c := RingHom.id (Ad E)
  let β : (BlockIx a r → Ad E) ≃ₜ+ (BlockIx a s → Ad E) :=
    { toFun := blockMap h c
      invFun := blockMap h' c
      left_inv := blockMap_blockMap h h' _ fun _ => rfl
      right_inv := blockMap_blockMap h' h _ fun _ => rfl
      map_add' := map_add _
      continuous_toFun := continuous_blockMap h _ continuous_id
      continuous_invFun := continuous_blockMap h' _ continuous_id }
  let e : ratN E a s ≃ ratN E a r :=
    { toFun := fun y => ⟨β.symm y, blockMap_id_mem_ratN h' y.2⟩
      invFun := fun x => ⟨β x, blockMap_id_mem_ratN h x.2⟩
      left_inv := fun y => Subtype.ext (β.apply_symm_apply y)
      right_inv := fun x => Subtype.ext (β.symm_apply_apply x) }
  borelize (BlockIx a s → Ad E)
  let m := β.toHomeomorph.toMeasurableEquiv
  have h2 := hφ s (by omega) (by omega) (μ.map m) (m '' 𝓕) (β.isAddHaarMeasure_map μ)
    (hF.image_of_equiv m.toEquiv (MeasurePreserving.symm m ⟨m.measurable, rfl⟩).quasiMeasurePreserving e fun y x => by
      change β (β.symm y + x) = y + β x
      rw [map_add, β.apply_symm_apply]) (PhiU a (Ad E) * invA E a g)
  rw [m.measurableEmbedding.setIntegral_map, m.injective.preimage_image] at h2
  have e1 : ∀ x : BlockIx a r → Ad E,
      φ (invA E a (unip x * g)) = φ (unip (m x) * (PhiU a (Ad E) * invA E a g)) := fun x => by
    have hm : unip (m x) = thetaGL a c (unip x) := (thetaGL_unip h c x).symm
    rw [map_mul, invA_eq (unip x), hm, phiU_eq, ← map_inv, mul_assoc, mul_assoc, hl, ← mul_assoc]
  have h3 : ∫ x in 𝓕, φ (invA E a (unip x * g)) ∂μ = 0 := by
    rw [← h2]
    congr 1
    funext x
    exact e1 x
  change ∫ x in 𝓕, (starRingEnd ℂ) (φ (invA E a (unip x * g))) ∂μ = 0
  rw [integral_conj, h3, map_zero]
end GlobalTheory.CompanionTheory.DualCusp
