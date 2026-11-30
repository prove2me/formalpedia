-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.FlagPairExt.isVerticalDivisor_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:56:36.743587+00:00
-- url     : https://prove2.me/submissions/0f125d29-598b-4f1b-a689-343168fc1123

import Mathlib
import Definitions.hex_2e.hex_4d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsPreFamilyOfLatticeFamilyTwo
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_48.hex_f8.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_Cartier
import Definitions.hex_f4.hex_47.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinGradedFrameIff
import Definitions.hex_bd.hex_80.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemSpanOverOfMem
import Definitions.hex_5a.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocFreeMapMkQIff
import Definitions.hex_37.hex_01.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ModelDescentValuationFibre
import Theorems.hex_20.hex_14.Thm_GlobalTheory_CompanionTheory_Ar_Num_FlagPairExt_map_mem_pointIdeal_iff
import Theorems.hex_a5.hex_61.Thm_GlobalTheory_CompanionTheory_Ar_Num_FlagPairExt_isMultiHomog_map
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_bc.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_IsVerticalDivisor_of_unit_off_special_da747d91115e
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
  [IsScalarTower O Ω Ω'] {K : Type} {J : K → Type}
variable [DecidableEq K]
open GroundTheory.Heights₂.Heights.NumbersDVR
namespace GlobalTheory.CompanionTheory.Ar.Num.FlagPairExt
theorem _root_.solution [Fintype K] [IsDomain O] [IsDiscreteValuationRing O] [IsDomain O']
    [IsDiscreteValuationRing O'] (y : (Σ k, J k) → Ω)
    (hinj : Function.Injective (algebraMap O Ω)) {ϖ : O} {ϖ' : O'} (hϖ : Irreducible ϖ)
    (hϖ' : Irreducible ϖ') {b : K → ℤ} {f g : MRing J O}
    (hD : IsVerticalDivisor (pointIdeal O y) ϖ b f g) :
    IsVerticalDivisor (pointIdeal O' (bcPt Ω' y)) ϖ' b (MvPolynomial.map (algebraMap O O') f)
      (MvPolynomial.map (algebraMap O O') g) := by
  refine IsVerticalDivisor.of_unit_off_special ?_ ?_ ?_ ?_
  · obtain ⟨bf, bg, hf, hg, hb⟩ := hD.degrees
    exact ⟨bf, bg, isMultiHomog_map hf, isMultiHomog_map hg, hb⟩
  · rw [map_mem_pointIdeal_iff]; exact hD.num_not_mem
  · rw [map_mem_pointIdeal_iff]; exact hD.den_not_mem
  · intro W hW hPW hrel hϖW
    have hinj' : Function.Injective (algebraMap O O') := by
      intro a a' haa
      apply hinj
      apply (algebraMap Ω Ω').injective
      rw [← IsScalarTower.algebraMap_apply O Ω Ω', ← IsScalarTower.algebraMap_apply O Ω Ω',
        IsScalarTower.algebraMap_apply O O' Ω', IsScalarTower.algebraMap_apply O O' Ω', haa]
    let φ : MRing J O →+* MRing J O' := MvPolynomial.map (algebraMap O O')
    have hφ : ∀ h, MvPolynomial.map (algebraMap O O') h = φ h := fun _ => rfl
    have hle : pointIdeal O y ≤ W.comap φ := fun h hh => by
      rw [Ideal.mem_comap]
      exact hPW ((map_mem_pointIdeal_iff y h).2 hh)
    have hrel' : GroundTheory.Heights₂.Heights.NumbersDVR.IsRelevant (W.comap φ) := by
      intro k
      obtain ⟨i, hi⟩ := hrel k
      exact ⟨i, by rw [Ideal.mem_comap]; simpa [φ] using hi⟩
    have hϖ0 : algebraMap O O' ϖ ≠ 0 := fun h0 =>
      hϖ.ne_zero (hinj' (by rw [h0, map_zero]))
    obtain ⟨n, hn⟩ := IsDiscreteValuationRing.associated_pow_irreducible hϖ0 hϖ'
    have hϖ1 : (C ϖ : MRing J O) ∉ W.comap φ := by
      rw [Ideal.mem_comap]
      intro hm
      apply hϖW
      obtain ⟨t, ht⟩ := hn
      have hpow : (C ϖ' : MRing J O') ^ n ∈ W := by
        rw [← C_pow, ← ht, C_mul]
        exact W.mul_mem_right _ (by simpa [φ] using hm)
      exact hW.mem_of_pow_mem n hpow
    obtain ⟨u, v, hu, hv, huv⟩ :=
      hD.unit_off_special (W.comap φ) (Ideal.comap_isPrime φ W) hle hrel' hϖ1
    refine ⟨φ u, φ v, hu, hv, ?_⟩
    have := (map_mem_pointIdeal_iff (O' := O') (Ω' := Ω') y _).2 huv
    simpa [hφ, map_sub, map_mul] using this
end GlobalTheory.CompanionTheory.Ar.Num.FlagPairExt
