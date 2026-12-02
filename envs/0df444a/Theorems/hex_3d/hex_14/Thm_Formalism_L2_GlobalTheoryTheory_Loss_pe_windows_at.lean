-- Prove2me | Theorems.hex_3d.hex_14.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pe_windows_at
-- name    : Formalism.L2.GlobalTheoryTheory.Loss.pe_windows_at
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T17:37:38.777141+00:00
-- url     : https://prove2.me/theorems/3d1428e5-02cf-4a74-834f-6ee031980b83
-- title:
--   Loss: pe windows at
-- statement:
--   The Loss construction uses the pe windows at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/PowFourLtCeilThresholdPrime.lean#L1509-L1544
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/PowFourLtCeilThresholdPrime.lean#L1509-L1544

import Definitions.hex_f3.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_SuppSat
import Definitions.hex_9e.hex_67.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaa
import Definitions.hex_ee.hex_dc.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSk
import Definitions.hex_3d.hex_9d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_GenericFramesLetters
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_19.hex_0f.Def_Formalism_LocalToGlobal_GlobalTheory_PowFourLtCeilThresholdPrime
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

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

theorem Formalism.L2.GlobalTheoryTheory.Loss.pe_windows_at (K : G.Consts) (hK : K.Nonneg) (Cr C bo Cb Cord e : ℝ) (hS : SizesAt L) (h3 : 3 ≤ L.sc.x)
    (hCr1 : 1 ≤ Cr) (hCr : Cr ≤ L.sc.x) (hρ : G.rhoB D K L.sc ≤ L.sc.x ^ (-2 : ℝ))
    (hrG : (Formalism.MainNotions.rG L.sc.eps : ℝ) ≤ L.sc.x)
    (hE7 : L.sc.x ^ (7 : ℝ) ≤ Real.exp (1 / 2 * L.sc.x ^ (L.sc.eps / 4)))
    (hE2 : L.sc.x ^ (2 : ℝ) ≤ Real.exp (1 * L.sc.x ^ (L.sc.ez / 5 - L.sc.ez / 100)))
    (hbo0 : 0 ≤ bo) (hbo : bo ≤ Real.exp (L.sc.x ^ L.sc.eps / 2)) (hCord : 0 ≤ Cord)
    (he : 40 ≤ e) (hc : L.Ct + 3 ≤ e) :
    Windows (pe_parAt L K Cr C bo Cb Cord) e (1 + |C| + |Cb| + Cord) := by sorry
