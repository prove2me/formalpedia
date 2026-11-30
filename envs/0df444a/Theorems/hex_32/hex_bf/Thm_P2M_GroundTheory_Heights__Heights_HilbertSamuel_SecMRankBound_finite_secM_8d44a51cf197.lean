-- Prove2me | Theorems.hex_32.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SecMRankBound_finite_secM_8d44a51cf197
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SecMRankBound_finite_secM_8d44a51cf197
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:20:35.450341+00:00
-- url     : https://prove2.me/theorems/32bf5b5e-d0d9-545d-88b5-d7d1f979f213
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Sec MRank Bound finite sec M 8d44a51cf197: P2 M Ground Theory Heights  Heights Hilbert Samuel Sec MRank Bound finite sec M 8d44a51cf197
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Sec MRank Bound finite sec M 8d44a51cf197 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Sec MRank Bound finite sec M 8d44a51cf197 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSecMRankBound.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSecMRankBound.lean#L22-L25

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SecMRankBound_finite_secM_8d44a51cf197 (y : (Σ k, ι k) → Ω) (d : K → ℕ) : Module.Finite ℤ (secM y d) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SecMRankBound».«finite_secM» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SecMRankBound_finite_secM_8d44a51cf197
