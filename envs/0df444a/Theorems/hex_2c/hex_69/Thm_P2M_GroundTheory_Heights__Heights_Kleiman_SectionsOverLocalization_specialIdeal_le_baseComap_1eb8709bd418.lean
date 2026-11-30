-- Prove2me | Theorems.hex_2c.hex_69.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_specialIdeal_le_baseComap_1eb8709bd418
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_specialIdeal_le_baseComap_1eb8709bd418
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T12:10:36.753037+00:00
-- url     : https://prove2.me/theorems/2c693709-08d8-59e6-b83e-9b69e8f4188f
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization special Ideal le base Comap 1eb8709bd418: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization special Ideal le
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization special Ideal le base Comap 1eb8709bd418 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization special Ideal le base Comap 1eb8709bd418 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PSpecialCurves.lean#L32-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PSpecialCurves.lean#L32-L43

import Mathlib
import Definitions.hex_ac.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsModelWithBaseExOPnPt
import Definitions.hex_00.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailLast
import Definitions.hex_40.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsLastAlt
import Definitions.hex_bc.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsMultiProjPrimeBaseComap
import Definitions.hex_69.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSpecialCurves
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver mConeMapOver)
open GroundTheory.Heights₂.Heights.FieldNumbers (relDim)

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_specialIdeal_le_baseComap_1eb8709bd418 (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {K : Type}
    [DecidableEq K] {ι : K → Type} {Ω : Type}
    [Field Ω] [Algebra O Ω] (y : (Σ k, ι k) → Ω) (k₀ : K) {N : ℕ} (e : ι k₀ ≃ Fin (N + 1))
    {x : Fin (N + 1) → Ω} (hx : x = IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀ ∘ e.symm)
    {W : Ideal (NumbersDVR.MRing ι (IsLocalRing.ResidueField O))}
    (hW : NumbersDVR.specialIdeal (mIdealOver O y) ≤ W) :
    NumbersDVR.specialIdeal (mIdealOver O (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x)) ≤
      baseComap (IsLocalRing.ResidueField O) k₀ e W := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«specialIdeal_le_baseComap» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_specialIdeal_le_baseComap_1eb8709bd418
