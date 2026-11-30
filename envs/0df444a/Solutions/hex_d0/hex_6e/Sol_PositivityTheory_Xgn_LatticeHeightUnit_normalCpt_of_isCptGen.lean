-- Prove2me | solution 1 for PositivityTheory.Xgn.LatticeHeightUnit.normalCpt_of_isCptGen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:58:42.078988+00:00
-- url     : https://prove2.me/submissions/44713726-2368-457d-9dab-d1708f85f748

import Mathlib
import Definitions.hex_0f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsLatFamilyCongr
import Definitions.hex_54.hex_eb.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsGenOfIsVBOne
import Definitions.hex_17.hex_7b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HtWSpanSingleton
import Definitions.hex_e1.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieOmegaLatticeVectorBundle
import Definitions.hex_1b.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateEigenLatticeEq
import Definitions.hex_81.hex_4a.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_NatAbsDiscrMemDifferent
import Theorems.hex_cb.hex_12.Thm_PositivityTheory_Xgn_LatticeHeightUnit_exists_eq_div_genMap
import Theorems.hex_88.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_OrderAt_ne_zero
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.BT
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.LatticeHeightUnit
namespace PositivityTheory.Xgn.LatticeHeightUnit
theorem _root_.solution {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
    (hξ : IsCptGen ξ) (hX : IsNormalScheme X) : Flat.NormalCpt ξ := by
  intro p a ha
  obtain ⟨_, hic⟩ := hX p.1
  have e : X.presheaf.stalk p.1 ≃+* regAt ξ p :=
    RingEquiv.ofBijective (genMap ξ p).rangeRestrict
      ⟨fun u v h => hξ.inj p (congrArg Subtype.val h), (genMap ξ p).rangeRestrict_surjective⟩
  have : IsIntegrallyClosed (regAt ξ p) := IsIntegrallyClosed.of_equiv e
  have hfr : IsFractionRing (regAt ξ p) Ω := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨y, hy⟩
      refine IsUnit.mk0 _ ?_
      have hy0 : y ≠ 0 := nonZeroDivisors.ne_zero hy
      intro h
      exact hy0 (Subtype.ext h)
    · intro z
      obtain ⟨u, v, hv, huv⟩ := exists_eq_div_genMap hξ p z
      have hv' : (⟨genMap ξ p v, v, rfl⟩ : regAt ξ p) ≠ 0 := fun h => hv (congrArg Subtype.val h)
      refine ⟨⟨⟨genMap ξ p u, u, rfl⟩, ⟨⟨genMap ξ p v, v, rfl⟩, mem_nonZeroDivisors_of_ne_zero hv'⟩⟩, ?_⟩
      show z * genMap ξ p v = genMap ξ p u
      rw [huv, div_mul_cancel₀ _ hv]
    · intro x y h
      exact ⟨1, by rw [Subtype.ext h]⟩
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 ha
  rw [← hy]
  exact y.2
end PositivityTheory.Xgn.LatticeHeightUnit
