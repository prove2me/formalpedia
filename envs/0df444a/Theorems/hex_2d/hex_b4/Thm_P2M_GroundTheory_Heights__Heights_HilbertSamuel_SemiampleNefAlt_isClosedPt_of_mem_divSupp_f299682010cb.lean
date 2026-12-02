-- Prove2me | Theorems.hex_2d.hex_b4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SemiampleNefAlt_isClosedPt_of_mem_divSupp_f299682010cb
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SemiampleNefAlt_isClosedPt_of_mem_divSupp_f299682010cb
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T16:36:32.154511+00:00
-- url     : https://prove2.me/theorems/2db4f8e8-9714-584b-8ba8-f8a1fa2c8bce
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Semiample Nef Alt is Closed Pt of mem div Supp f299682010cb: P2 M Ground Theory Heights  Heights Hilbert Samuel Semiample Nef Alt is Closed Pt of mem
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Semiample Nef Alt is Closed Pt of mem div Supp f299682010cb construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Semiample Nef Alt is Closed Pt of mem div Supp f299682010cb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSemiampleNef.lean#L47-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSemiampleNef.lean#L47-L116

import Mathlib
import Definitions.hex_44.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSemiampleNef
import Definitions.hex_78.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PGeoNumCut
import Definitions.hex_c3.hex_c5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PDivCycleMul
import Definitions.hex_0c.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PVocabDivCycle
import Definitions.hex_04.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRed
import Definitions.hex_d5.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSemiampleNef
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.SemiampleNefAlt
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
open GroundTheory.Heights₂.Heights.Bridge GroundTheory.Heights₂.Heights.Bridge.GeoNum GroundTheory.Heights₂.Heights.NumbersDVR
  GroundTheory.Heights₂.Heights.FieldNumbers

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SemiampleNefAlt_isClosedPt_of_mem_divSupp_f299682010cb {W : Ideal (ReciprocityTheory.ChartRestriction.G.Geo.MRing ι)}
    (hW : ReciprocityTheory.ChartRestriction.G.Geo.IsMultiProjPrime W) (hp : (ReciprocityTheory.ChartRestriction.G.Geo.charOf W).Prime)
    (hdim : ringKrullDim (ReciprocityTheory.ChartRestriction.G.Geo.MRing ι ⧸ W) = ((1 + Fintype.card K : ℕ) : WithBot ℕ∞))
    {t : ReciprocityTheory.ChartRestriction.G.Geo.MRing ι} {b : K → ℕ} (ht : ReciprocityTheory.ChartRestriction.G.Geo.IsMultiHomog t b)
    (htW : t ∉ W) {U : Ideal (ReciprocityTheory.ChartRestriction.G.Geo.MRing ι)} (hU : U ∈ ReciprocityTheory.ChartRestriction.G.Geo.divSupp W t) :
    GroundTheory.Heights₂.Heights.Inter.IsClosedPt U := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SemiampleNefAlt».«isClosedPt_of_mem_divSupp» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SemiampleNefAlt_isClosedPt_of_mem_divSupp_f299682010cb
