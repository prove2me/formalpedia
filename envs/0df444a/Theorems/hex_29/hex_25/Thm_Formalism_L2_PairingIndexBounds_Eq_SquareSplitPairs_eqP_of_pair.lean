-- Prove2me | Theorems.hex_29.hex_25.Thm_Formalism_L2_PairingIndexBounds_Eq_SquareSplitPairs_eqP_of_pair
-- name    : Formalism.L2.PairingIndexBounds.Eq.SquareSplitPairs.eqP_of_pair
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T03:09:23.18948+00:00
-- url     : https://prove2.me/theorems/29259de6-1820-58c4-858b-bc8a8372171f
-- title:
--   Square Split Pairs: eq P of pair
-- statement:
--   The Square Split Pairs construction uses the eq P of pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/SquareSplitPairs/EqPOfPair.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/SquareSplitPairs/EqPOfPair.lean#L13-L15

import Definitions.hex_bd.hex_59.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_SquareSplitPairs_SqSplitOf
import Definitions.hex_43.hex_44.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_PolFamInhabited
import Definitions.hex_75.hex_2e.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_SquareSplitPairs_EqPOfPair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds.Eq.SquareSplitPairs
open Formalism.MainNotions
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}

theorem Formalism.L2.PairingIndexBounds.Eq.SquareSplitPairs.eqP_of_pair (B : Ker.Base D cc δ) (hcc : TaylorLogMetric.IsCurveIdeal D cc) (hδ : TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc δ) (hδ0 : δ ≠ 0)
    (hS : B.StdOK) (χ : TaylorLogMetric.IdE D → ℂ) (hχ : TaylorLogMetric.IsChi D χ) (hP : SplitPair D) : B.EqP χ := by sorry
