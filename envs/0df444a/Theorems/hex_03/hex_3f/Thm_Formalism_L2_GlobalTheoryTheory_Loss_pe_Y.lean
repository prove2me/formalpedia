-- Prove2me | Theorems.hex_03.hex_3f.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pe_Y
-- name    : Formalism.L2.GlobalTheoryTheory.Loss.pe_Y
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T17:27:02.825649+00:00
-- url     : https://prove2.me/theorems/033f4fb3-9aab-5980-96b1-439bbda274d6
-- title:
--   Loss: pe Y
-- statement:
--   The Loss construction uses the pe Y property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/PowFourLtCeilThresholdPrime.lean#L1436-L1452
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/PowFourLtCeilThresholdPrime.lean#L1436-L1452

import Definitions.hex_f3.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_SuppSat
import Definitions.hex_9e.hex_67.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaa
import Definitions.hex_ee.hex_dc.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSk
import Definitions.hex_3d.hex_9d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_GenericFramesLetters
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_19.hex_0f.Def_Formalism_LocalToGlobal_GlobalTheory_PowFourLtCeilThresholdPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Loss
open Formalism.BasicNotions Formalism.MainNotions Formalism.LFunctionChainParameters.DeficitSplitLemmas Formalism.LFunctionChainParameters.PrimeWindowSizeBounds
variable {D : D7} {L : SizeData₂ D}

theorem Formalism.L2.GlobalTheoryTheory.Loss.pe_Y (K : G.Consts) (hK : K.Nonneg) (Cr : ℝ) (hCr1 : 1 ≤ Cr) (hCr : Cr ≤ L.sc.x)
    (hρ : G.rhoB D K L.sc ≤ L.sc.x ^ (-2 : ℝ)) :
    1 ≤ L.sc.X' * (1 + Cr * G.rhoB D K L.sc) ∧ L.sc.X' * (1 + Cr * G.rhoB D K L.sc) ≤ 2 * L.sc.X' := by sorry
