-- Prove2me | Theorems.hex_2f.hex_bc.Thm_GlobalTheory_BadNumOnto_wg_le_badBound
-- name    : GlobalTheory.BadNumOnto.wg_le_badBound
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T10:53:33.232098+00:00
-- url     : https://prove2.me/theorems/2fbc5c6d-aa5c-5fc7-a81a-14eb8668203d
-- title:
--   Bad Num Onto: wg le bad Bound
-- statement:
--   The Bad Num Onto construction uses the wg le bad Bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BadShareSizeBoundsAlongFamily.lean#L18-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BadShareSizeBoundsAlongFamily.lean#L18-L42

import Mathlib
import Definitions.hex_c3.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsArchOne
import Definitions.hex_bc.hex_ee.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_GreenSeriesSt
import Definitions.hex_f8.hex_e3.Def_Formalism_LocalToGlobal_GlobalTheory_IrreducibleOfCountSizes
import Definitions.hex_28.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FamPSizesRecord
import Definitions.hex_7c.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LogDivSqrtLeFourExp
import Definitions.hex_f0.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BadShareSizeBoundsAlongFamily
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx Formalism.IndefR.FWT
open GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.OntoChain GlobalTheory.RealIndexBound GlobalTheory.OnTies GlobalTheory.ShareOn Formalism.MainNotions.ArithmeticCylinders
open GlobalTheory GlobalTheory.BadNumOnto
open GlobalTheory.BadShare

theorem GlobalTheory.BadNumOnto.wg_le_badBound (g m N q : ℝ) (n : ℕ) (r : ℝ) (hg : 2 ≤ g) (hm : 0 ≤ m) (hr : 100 ≤ r) (hrN : r ≤ N) :
    3 * (n : ℝ) / g + 23 * (n : ℝ) * Real.log g / Real.sqrt g +
        2 * (n : ℝ) * m * (1 / (4 * q) + (1 + Real.log r) / (g - 1)) + r / 2 * (7 / 8 : ℝ) ^ n +
        Real.exp (-(n : ℝ) / (5 * Real.log r)) ≤ badBound g n m N q := by sorry
