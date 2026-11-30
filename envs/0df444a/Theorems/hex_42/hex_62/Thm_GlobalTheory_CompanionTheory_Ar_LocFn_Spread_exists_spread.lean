-- Prove2me | Theorems.hex_42.hex_62.Thm_GlobalTheory_CompanionTheory_Ar_LocFn_Spread_exists_spread
-- name    : GlobalTheory.CompanionTheory.Ar.LocFn.Spread.exists_spread
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:54:14.650638+00:00
-- url     : https://prove2.me/theorems/4262b54d-84fd-4452-923c-accd6df34fb3
-- title:
--   Spread: exists spread
-- statement:
--   The Spread construction uses the exists spread property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FramePointMultiplicityCompat.lean#L76-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FramePointMultiplicityCompat.lean#L76-L131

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

theorem GlobalTheory.CompanionTheory.Ar.LocFn.Spread.exists_spread {S : Type} [CommRing S] (q : Ideal S) [hq : q.IsPrime] (g₀ : S) (hg₀ : g₀ ∉ q)
    (ι : Localization.Away g₀ →+* Localization.AtPrime q)
    (hι : ι.comp (algebraMap S _) = algebraMap S _) (Z : Finset (Localization.Away g₀))
    (hZ : ∀ b ∈ Z, ι b = 0) (d : Localization.Away g₀) (hd : IsUnit (ι d)) :
    ∃ (g : S) (ρ : Localization.Away g₀ →+* Localization.Away g), g ∉ q ∧
      ρ.comp (algebraMap S _) = algebraMap S _ ∧ (∀ b ∈ Z, ρ b = 0) ∧ IsUnit (ρ d) := by sorry
