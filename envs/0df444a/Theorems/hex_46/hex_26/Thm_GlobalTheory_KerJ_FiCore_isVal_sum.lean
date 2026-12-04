-- Prove2me | Theorems.hex_46.hex_26.Thm_GlobalTheory_KerJ_FiCore_isVal_sum
-- name    : GlobalTheory.KerJ.FiCore.isVal_sum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T03:26:41.423478+00:00
-- url     : https://prove2.me/theorems/4626a7e5-a631-5dd6-9610-8f72980ea4f6
-- title:
--   Fi Core: is Val sum
-- statement:
--   The Fi Core construction uses the is Val sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KernelOperatorMapsStabiliserEquivariantForms.lean#L11-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KernelOperatorMapsStabiliserEquivariantForms.lean#L11-L19

import Mathlib
import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_05.hex_09.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_FormsAre
import Definitions.hex_1b.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PairKernelMapsStepWeightValuesStatement
import Definitions.hex_93.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PairKernelTermTargetStabiliserLawStatement
import Definitions.hex_8a.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelOperatorMapsStabiliserEquivariantForms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Forms Formalism.L2.Col Formalism.L2.DIV Formalism.HermitianLatticesTheory GlobalTheory.KerJ NumberField IsDedekindDomain Classical
open GlobalTheory GlobalTheory.KerJ GlobalTheory.KerJ.FiCore

theorem GlobalTheory.KerJ.FiCore.isVal_sum {ι Yv : Type} [Fintype ι] {n : ℕ} (fr : Yv → ι → Matrix (Fin n) (Fin n) ℂ) (lam : ι → DomWeight n)
    {κ : Type} (s : Finset κ) (w : κ → ℂ) (f : κ → Yv → ℂ) (h : ∀ c, IsVal fr lam (RingHom.id ℂ) (f c)) :
    IsVal fr lam (RingHom.id ℂ) (∑ c ∈ s, w c • f c) := by sorry
