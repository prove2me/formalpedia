-- Prove2me | Theorems.hex_1a.hex_fb.Thm_GlobalTheory_CxDescent_imForm_apply
-- name    : GlobalTheory.CxDescent.imForm_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T09:24:21.446535+00:00
-- url     : https://prove2.me/theorems/1afbf858-cc54-5deb-a5c1-b078ea6b7de8
-- title:
--   Cx Descent: im Form apply
-- statement:
--   The Cx Descent construction uses the im Form apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmLatticeDualIntegralImage.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmLatticeDualIntegralImage.lean#L16-L17

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_c0.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_PolarisationModuleIndex
import Definitions.hex_72.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmLatticeDualIntegralImage
import Theorems.hex_19.hex_77.Thm_GlobalTheory_FamRigid_imForm_apply
import Theorems.hex_f2.hex_55.Thm_GlobalTheory_PeriodCoord_imForm_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CMVal GlobalTheory.LatJet GlobalTheory.RealMult
open GlobalTheory.IndefiniteRowSideFullHecke.PolarisationModuleIndex (latMod polMod dualLat TrInt bar)
open GlobalTheory GlobalTheory.CxDescent

theorem GlobalTheory.CxDescent.imForm_apply (n : ℕ) (ρ : ℝ) (v u : Fin n → ℂ) :
    imForm n ρ v u = (∑ j, (ρ : ℂ) * v j * starRingEnd ℂ (u j)).im := by sorry
