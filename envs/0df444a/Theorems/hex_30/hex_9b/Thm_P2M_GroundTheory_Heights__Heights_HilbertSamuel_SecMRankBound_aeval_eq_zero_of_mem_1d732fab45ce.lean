-- Prove2me | Theorems.hex_30.hex_9b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SecMRankBound_aeval_eq_zero_of_mem_1d732fab45ce
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SecMRankBound_aeval_eq_zero_of_mem_1d732fab45ce
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:24:42.850224+00:00
-- url     : https://prove2.me/theorems/309b3f97-0a45-59b7-b691-0c5ca3293459
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Sec MRank Bound aeval eq zero of mem 1d732fab45ce: P2 M Ground Theory Heights  Heights Hilbert Samuel Sec MRank Bound aeval eq zero of mem 1d732fab45
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Sec MRank Bound aeval eq zero of mem 1d732fab45ce construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Sec MRank Bound aeval eq zero of mem 1d732fab45ce property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSecMRankBound.lean#L29-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSecMRankBound.lean#L29-L34

import Mathlib
import Definitions.hex_d4.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSecMRankBound
import Definitions.hex_6c.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenericFibreVar
import Definitions.hex_7b.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenericFibreVar
import Definitions.hex_44.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionLatticeFinite
import Definitions.hex_c7.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PDegLTGrowth
import Definitions.hex_04.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_AssemblyCN
import Definitions.hex_3d.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PGradedFinite
import Definitions.hex_d3.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_IsMultiHomogIdealIff
import Definitions.hex_4b.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSecMRankBound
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.SecMRankBound
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
omit [Fintype K] [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SecMRankBound_aeval_eq_zero_of_mem_1d732fab45ce {y : (Σ k, ι k) → Ω} {g : MRing ι} (hg : g ∈ mCoordIdeal y) :
    aeval y g = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SecMRankBound».«aeval_eq_zero_of_mem» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SecMRankBound_aeval_eq_zero_of_mem_1d732fab45ce
