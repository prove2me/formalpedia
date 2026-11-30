-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.FlagPairExt.isFlagFrame_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:45:56.244901+00:00
-- url     : https://prove2.me/submissions/ae483cae-c2b1-41e9-af94-537053a48978

import Mathlib
import Definitions.hex_2e.hex_4d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsPreFamilyOfLatticeFamilyTwo
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_48.hex_f8.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_Cartier
import Definitions.hex_f4.hex_47.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinGradedFrameIff
import Definitions.hex_bd.hex_80.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemSpanOverOfMem
import Definitions.hex_5a.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocFreeMapMkQIff
import Definitions.hex_37.hex_01.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ModelDescentValuationFibre
import Theorems.hex_71.hex_f7.Thm_GlobalTheory_CompanionTheory_Ar_Num_FlagPairExt_exists_frame
import Theorems.hex_b5.hex_6e.Thm_GlobalTheory_CompanionTheory_Ar_Num_FlagPairExt_extBasis_repr
import Theorems.hex_8d.hex_c2.Thm_GlobalTheory_CompanionTheory_Ar_Num_FlagPairExt_exists_coeff_of_mem_span
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_5b.hex_68.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GradedFrameCharacterisation_coeff_eq_zero_of_tri_fd257542d139
import Theorems.hex_18.hex_19.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GradedFrameCharacterisation_repr_sum_smul_c443a2f82c23
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.FlagPairExt
noncomputable section
variable {O Ω O' Ω' : Type} [CommRing O] [Field Ω] [Algebra O Ω] [CommRing O'] [Algebra O O']
  [Field Ω'] [Algebra Ω Ω'] [Algebra O' Ω'] [Algebra O Ω'] [IsScalarTower O O' Ω']
  [IsScalarTower O Ω Ω'] {K : Type} [Fintype K] {J : K → Type}
variable {r : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Num.FlagPairExt
theorem _root_.solution {y : (Σ k, J k) → Ω} (B : ChartBundle O (segreVec y) r (Fin r → Ω))
    (w : Module.Basis (Fin r) Ω (Fin r → Ω)) (b : Fin r → K → ℤ) (h : IsFlagFrame y B w b) :
    IsFlagFrame (bcPt Ω' y) (extBundle O' B) (extBasis Ω' w) b := by
  refine ⟨fun c hc i => ?_⟩
  have hc0 := segreVec_ne_zero_of_bcPt hc
  obtain ⟨u, hu, hup, hdiag, hgen⟩ := exists_frame y B w b h c hc0
  have hmne : ∀ i, ∏ k, y ⟨k, c k⟩ ^ b i k ≠ 0 := fun i =>
    Finset.prod_ne_zero_iff.2 fun k _ => zpow_ne_zero _ (Finset.prod_ne_zero_iff.1 hc0 k (Finset.mem_univ k))
  have hmon : ∀ i, algebraMap Ω Ω' (∏ k, y ⟨k, c k⟩ ^ b i k) =
      ∏ k, bcPt Ω' y ⟨k, c k⟩ ^ b i k := fun i => by simp [map_prod, map_zpow₀]
  have hup' : ∀ q j : Fin r, q < j →
      (extBasis Ω' w).repr (bcMap Ω Ω' (Fin r) (u q)) j = 0 := fun q j hqj => by
    rw [extBasis_repr, hup q j hqj, map_zero]
  have hd' : ∀ q, (extBasis Ω' w).repr (bcMap Ω Ω' (Fin r) (u q)) q ≠ 0 := fun q => by
    rw [extBasis_repr, hdiag q]
    exact (map_ne_zero _).2 (hmne q)
  have hdi : (extBasis Ω' w).repr (bcMap Ω Ω' (Fin r) (u i)) i =
      ∏ k, bcPt Ω' y ⟨k, c k⟩ ^ b i k := by
    rw [extBasis_repr, hdiag i, hmon]
  ext s
  constructor
  · rintro ⟨e, he, hvan, rfl⟩
    obtain ⟨a, ha, rfl⟩ := exists_coeff_of_mem_span (O' := O') _ c _
      (fun t ht => map_mem_chartRing y c ht) (B.lat c) u hgen e he
    have hz := GroundTheory.Heights₂.Heights.NumbersDVR.GradedFrameCharacterisation.coeff_eq_zero_of_tri
      (extBasis Ω' w) (fun j => bcMap Ω Ω' (Fin r) (u j)) hup' hd' a ((i : ℕ) + 1)
      (fun j hj => hvan j (Fin.lt_def.2 hj))
    refine ⟨a i, ha i, ?_⟩
    rw [GroundTheory.Heights₂.Heights.NumbersDVR.GradedFrameCharacterisation.repr_sum_smul,
      Finset.sum_eq_single i, hdi]
    · intro q _ hq
      rcases lt_or_gt_of_ne hq with hlt | hgt
      · rw [hup' q i hlt, mul_zero]
      · rw [hz q (Fin.lt_def.1 hgt), zero_mul]
    · simp
  · rintro ⟨a, ha, rfl⟩
    refine ⟨a • bcMap Ω Ω' (Fin r) (u i),
      AddSubgroup.subset_closure ⟨a, ha, _, ⟨u i, hu i, rfl⟩, rfl⟩, fun j hj => ?_, ?_⟩
    · simp [hup' i j hj]
    · simp [hdi]
end GlobalTheory.CompanionTheory.Ar.Num.FlagPairExt
