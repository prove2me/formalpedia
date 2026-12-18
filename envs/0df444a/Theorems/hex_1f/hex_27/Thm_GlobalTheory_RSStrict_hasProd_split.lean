-- Prove2me | Theorems.hex_1f.hex_27.Thm_GlobalTheory_RSStrict_hasProd_split
-- name    : GlobalTheory.RSStrict.hasProd_split
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T01:43:54.157474+00:00
-- url     : https://prove2.me/theorems/1f277387-76c5-5dc5-a49e-604c23f73feb
-- title:
--   RSStrict: has Prod split
-- statement:
--   The RSStrict construction uses the has Prod split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SatakeParameterNormSqLtAbsNormUnitaryCusp.lean#L24-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SatakeParameterNormSqLtAbsNormUnitaryCusp.lean#L24-L42

import Mathlib
import Definitions.hex_4c.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsGoodEmptyIff
import Definitions.hex_5b.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankinSelbergPartialLPoleAtOneConjStatement
import Definitions.hex_02.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SatakeParameterNormSqLtAbsNormUnitaryCusp
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_7c.hex_3f.Thm_Formalism_L2_Col_WmSchw_insert

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.JSW Filter Topology Formalism.UG GlobalTheory.RSNonvan
open GlobalTheory GlobalTheory.RSStrict

theorem GlobalTheory.RSStrict.hasProd_split {ι : Type*} [DecidableEq ι] (f : ι → ℂ) (T : Finset ι) (w : ι) (hw : w ∉ T) {A B : ℂ}
    (h1 : HasProd (fun v : {v : ι // v ∉ T} => f v.1) A)
    (h2 : HasProd (fun v : {v : ι // v ∉ insert w T} => f v.1) B) : A = f w * B := by sorry
