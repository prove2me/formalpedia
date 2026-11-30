-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LocFn.Spread.exists_kill
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:55:49.79496+00:00
-- url     : https://prove2.me/submissions/6cfca660-dee8-4776-8627-f4c938d5d89e

import Mathlib
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_9c.hex_41.Def_Formalism_LocalToGlobal_ProjectiveLattices_VAtVNeBot
import Definitions.hex_e6.hex_74.Def_Formalism_LocalToGlobal_ProjectiveLattices_RulInst
import Definitions.hex_e3.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StableEig
import Definitions.hex_89.hex_62.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_EigenBasisIffTangentBasis
import Definitions.hex_eb.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsTangentVectorBasisAtPointBaseChange
import Definitions.hex_01.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameChangeCommBaseChange
import Definitions.hex_30.hex_c4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniformBaseChange_PullGt
import Definitions.hex_dd.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FramePointMultiplicityCompat
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.LocFn
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LocFn GlobalTheory.CompanionTheory.Ar.LocFn.Spread
namespace GlobalTheory.CompanionTheory.Ar.LocFn.Spread
theorem _root_.solution {S : Type} [CommRing S] (q : Ideal S) [q.IsPrime] (g₀ : S)
    (ι : Localization.Away g₀ →+* Localization.AtPrime q)
    (hι : ι.comp (algebraMap S _) = algebraMap S _) (b : Localization.Away g₀) (hb : ι b = 0) :
    ∃ s, s ∉ q ∧ algebraMap S (Localization.Away g₀) s * b = 0 := by
  obtain ⟨⟨t, m⟩, ht⟩ := IsLocalization.surj (Submonoid.powers g₀) b
  have h0 : algebraMap S (Localization.AtPrime q) t = 0 := by
    have := congrArg ι ht
    rw [map_mul, hb, zero_mul] at this
    rw [← hι]
    exact this.symm
  obtain ⟨⟨s, hs⟩, hst⟩ := (IsLocalization.map_eq_zero_iff q.primeCompl (Localization.AtPrime q) t).1 h0
  refine ⟨s, hs, ?_⟩
  have h1 : algebraMap S (Localization.Away g₀) s * b * algebraMap S _ (m : S) = 0 := by
    rw [_root_.mul_assoc, ht, ← map_mul]
    have : s * t = 0 := hst
    rw [this, map_zero]
  exact ((IsLocalization.map_units (Localization.Away g₀) m).mul_left_eq_zero).1 h1
end GlobalTheory.CompanionTheory.Ar.LocFn.Spread
