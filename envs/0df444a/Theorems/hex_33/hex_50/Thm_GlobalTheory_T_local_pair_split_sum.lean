-- Prove2me | Theorems.hex_33.hex_50.Thm_GlobalTheory_T_local_pair_split_sum
-- name    : GlobalTheory.T.local_pair_split_sum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:14:45.181047+00:00
-- url     : https://prove2.me/theorems/33508d64-e50a-58f2-b0dc-e861cb61d746
-- title:
--   T: local pair split sum
-- statement:
--   The T construction uses the local pair split sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/LocalPairSplitSumStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/LocalPairSplitSumStatement.lean#L7-L8

import Mathlib
import Definitions.hex_27.hex_59.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_LocalPairSplitSum
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_f7.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_LocalPairSplitSumStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR GlobalTheory.CompanionTheory.Ar.Num
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.local_pair_split_sum : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)] (j j' : ℕ) (T : LocPair ι O (Fin (j + j'))) (P : Ideal (MRing ι O)) (k : ℕ) (Q : List (K → ℤ)), T.ck P k Q = (T.comp (Fin.castAdd j')).ck P k Q + (T.comp (Fin.natAdd j)).ck P k Q := by sorry
