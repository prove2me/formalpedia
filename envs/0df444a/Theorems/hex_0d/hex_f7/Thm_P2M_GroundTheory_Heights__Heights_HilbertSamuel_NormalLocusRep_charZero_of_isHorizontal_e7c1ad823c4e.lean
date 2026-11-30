-- Prove2me | Theorems.hex_0d.hex_f7.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NormalLocusRep_charZero_of_isHorizontal_e7c1ad823c4e
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_NormalLocusRep_charZero_of_isHorizontal_e7c1ad823c4e
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:48:35.675043+00:00
-- url     : https://prove2.me/theorems/0df7fd31-9488-5e7d-8eed-7961b12df149
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Normal Locus Rep char Zero of is Horizontal e7c1ad823c4e: P2 M Ground Theory Heights  Heights Hilbert Samuel Normal Locus Rep char Zero of is Horizon
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Normal Locus Rep char Zero of is Horizontal e7c1ad823c4e construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Normal Locus Rep char Zero of is Horizontal e7c1ad823c4e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PNormalLocusRep.lean#L36-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PNormalLocusRep.lean#L36-L43

import Mathlib
import Definitions.hex_95.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNormalLocusRep
import Definitions.hex_a8.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLocalRep
import Definitions.hex_ca.hex_81.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNmSectionsRational
import Definitions.hex_60.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PConeTrdeg
import Definitions.hex_c0.hex_97.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_FiniteIntegralClosureCharZero
import Definitions.hex_58.hex_1c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNormalLocusRep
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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.NormalLocusRep
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
omit [Fintype K] [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_NormalLocusRep_charZero_of_isHorizontal_e7c1ad823c4e (y : (Σ k, ι k) → Ω) (hH : IsHorizontal (mCoordIdeal y)) : CharZero Ω := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«NormalLocusRep».«charZero_of_isHorizontal» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_NormalLocusRep_charZero_of_isHorizontal_e7c1ad823c4e
