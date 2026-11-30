-- Prove2me | Theorems.hex_25.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segreFibresNef_of_map_89505145f2f5
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segreFibresNef_of_map_89505145f2f5
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:06:05.011167+00:00
-- url     : https://prove2.me/theorems/25bfe341-e25d-5c28-826e-c3e9841e45de
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization segre Fibres Nef of map 89505145f2f5: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization segre Fibres Nef of
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization segre Fibres Nef of map 89505145f2f5 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization segre Fibres Nef of map 89505145f2f5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PSegreFibresNef.lean#L17-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PSegreFibresNef.lean#L17-L40

import Mathlib
import Definitions.hex_2b.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsSideTail
import Definitions.hex_f9.hex_42.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsSideLast
import Definitions.hex_57.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailBis
import Definitions.hex_0f.hex_3f.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailTer
import Definitions.hex_3b.hex_11.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailAlt
import Definitions.hex_63.hex_05.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsSideSide
import Definitions.hex_b1.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSegreFibresNef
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
open GroundTheory.Heights₂.Heights.NumbersDVR (MRing IsMultiProjPrime intNum)
open GroundTheory.Heights₂.Heights.FieldNumbers (relDim)
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver)

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segreFibresNef_of_map_89505145f2f5 (hA : SegreLiftComap.Statement) (hB : SegreLiftPrime.Statement)
    (hC : SegreLiftRelDim.Statement) (hN : SegreLiftIntNum.Statement)
    (hD : SegreFibreIdeal.Statement) (O : Type) [CommRing O] (Ω : Type) [Field Ω] [Algebra O Ω]
    (F : Type) [Field F] (φ : O →+* F) (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type)
    [∀ k, Fintype (ι k)] (y : (Σ k, ι k) → Ω) (β : K → ℤ) :
    IndefiniteRowSideFullHecke.Kleiman2.IsNefIdeal F ((mIdealOver O (segreJoin y)).map (MvPolynomial.map φ))
                              (IndefiniteRowSideFullHecke.Kleiman2.pullDeg β) ↔
      IndefiniteRowSideFullHecke.Kleiman2.IsNefIdeal F ((mIdealOver O y).map (MvPolynomial.map φ)) β := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«segreFibresNef_of_map» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segreFibresNef_of_map_89505145f2f5
