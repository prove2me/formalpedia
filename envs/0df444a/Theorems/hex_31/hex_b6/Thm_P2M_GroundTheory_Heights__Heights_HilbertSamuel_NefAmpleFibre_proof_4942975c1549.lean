-- Prove2me | Theorems.hex_31.hex_b6.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NefAmpleFibre_proof_4942975c1549
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_NefAmpleFibre_proof_4942975c1549
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:21:57.019369+00:00
-- url     : https://prove2.me/theorems/31b6c736-2e6f-5ef0-af28-e553f359cfcb
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Nef Ample Fibre proof 4942975c1549: P2 M Ground Theory Heights  Heights Hilbert Samuel Nef Ample Fibre proof 4942975c1549
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Nef Ample Fibre proof 4942975c1549 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Nef Ample Fibre proof 4942975c1549 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PNefAmpleFibre.lean#L133-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PNefAmpleFibre.lean#L133-L145

import Mathlib
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_d3.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_IsMultiHomogIdealIff
import Definitions.hex_b5.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNefAmpleFibre
import Definitions.hex_54.hex_86.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKleimanScheme
import Definitions.hex_90.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNefAmpleFibre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
set_option linter.unusedSectionVars false
open NefAmpleFibreAlt

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_NefAmpleFibre_proof_4942975c1549 (hK : KleimanScheme.Statement)
    (hGeo : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)], GeoNumStatement ι)
    (hR4 : ∀ (F : Type) [Field F] (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)],
      ExistsUniqueStatement F ι) :
    NefAmpleFibre.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«NefAmpleFibre».«proof» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_NefAmpleFibre_proof_4942975c1549
