-- Prove2me | Theorems.hex_3d.hex_fd.Thm_Formalism_L2_Col_brp_lcvInf_std
-- name    : Formalism.L2.Col.brp_lcvInf_std
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T16:03:22.993251+00:00
-- url     : https://prove2.me/theorems/3dfdd4e7-89ef-577a-a4a4-c74588b79e00
-- title:
--   Col: brp lcv Inf std
-- statement:
--   The Col construction uses the brp lcv Inf std property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BrpColLatOneSpan.lean#L188-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BrpColLatOneSpan.lean#L188-L204

import Mathlib
import Definitions.hex_45.hex_92.Def_Formalism_LocalToGlobal_Columns_BrpAevalScaleMonomial
import Definitions.hex_45.hex_e0.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ImageLcv
import Definitions.hex_94.hex_8d.Def_Formalism_LocalToGlobal_Columns_BrpColLatOneSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HN Formalism.HermitianLatticesTheory
variable (K : Type) [Field K] [NumberField K] [StarRing K] [IsTotallyComplex K]

theorem Formalism.L2.Col.brp_lcvInf_std (n : ℕ) :
    Formalism.LFunctionChainParameters.LLcv.lcvInf (Pi.basisFun K (Fin n)) (fun _ => (1 : Matrix (Fin n) (Fin n) ℂ))
      (fun i : Fin n => (Pi.single i 1 : Fin n → K)) = 0 := by sorry
