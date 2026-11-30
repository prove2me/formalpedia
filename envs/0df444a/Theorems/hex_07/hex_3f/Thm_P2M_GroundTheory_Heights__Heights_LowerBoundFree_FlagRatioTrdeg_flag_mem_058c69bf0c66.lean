-- Prove2me | Theorems.hex_07.hex_3f.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagRatioTrdeg_flag_mem_058c69bf0c66
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagRatioTrdeg_flag_mem_058c69bf0c66
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:27:24.263344+00:00
-- url     : https://prove2.me/theorems/073ff451-c807-4d75-bb9e-1a8f495d4c95
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Flag Ratio Trdeg flag mem 058c69bf0c66: P2 M Ground Theory Heights  Heights Lower Bound Free Flag Ratio Trdeg flag mem 058c69bf0c66
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Flag Ratio Trdeg flag mem 058c69bf0c66 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Flag Ratio Trdeg flag mem 058c69bf0c66 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagRatioTrdeg.lean#L176-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagRatioTrdeg.lean#L176-L218

import Mathlib
import Definitions.hex_ad.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagRatioTrdeg
import Definitions.hex_62.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PFlagPivotAlgIndep
import Definitions.hex_ca.hex_a7.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PFlagPivotIdentity
import Definitions.hex_22.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagRatioTrdeg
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlagRatioTrdeg

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagRatioTrdeg_flag_mem_058c69bf0c66 (F : Type) [Field F] {K : Type} [Field K] [Algebra F K] {m : ℕ} (g : Matrix (Fin m) (Fin m) K)
    (A : IntermediateField F K) (hL : ∀ a, leadMinor g a ≠ 0)
    (hA : ∀ (a : Fin (m - 1)) (b : Fin m), (a : ℕ) < b → pivotMinor g a b / leadMinor g a ∈ A)
    (j : Fin (m - 1)) (S : PluckerBlocks m m j) : flagMinor g j S / leadMinor g j ∈ A := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«FlagRatioTrdeg».«flag_mem» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagRatioTrdeg_flag_mem_058c69bf0c66
