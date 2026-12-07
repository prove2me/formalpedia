-- Prove2me | Theorems.hex_36.hex_ea.Thm_GlobalTheory_ThetaTrCont_schwartz_shift_le
-- name    : GlobalTheory.ThetaTrCont.schwartz_shift_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T23:09:02.536594+00:00
-- url     : https://prove2.me/theorems/36eab46d-5075-5adf-9c38-03e3ad172324
-- title:
--   Theta Tr Cont: schwartz shift le
-- statement:
--   The Theta Tr Cont construction uses the schwartz shift le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousThetaTransformAdelicSchwartz.lean#L64-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousThetaTransformAdelicSchwartz.lean#L64-L82

import Mathlib
import Definitions.hex_09.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingInl
import Definitions.hex_11.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ImportsBis
import Definitions.hex_bb.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemRatPairIff
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_bb.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegrableOfRapidDecay
import Definitions.hex_e4.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousThetaTransformAdelicSchwartz
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField MeasureTheory
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix Formalism.IndefR.Datum
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chr incM)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.ThetaTrCont
open GlobalTheory.WeilM
variable (F : Type) [Field F] [NumberField F] {κ : Type} [Fintype κ]

theorem GlobalTheory.ThetaTrCont.schwartz_shift_le {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : SchwartzMap V ℂ) (k : ℕ)
    {R : ℝ} (z a : V) (ha : ‖a‖ ≤ R) :
    ‖f (z + a)‖ ≤ (1 + R) ^ k * (2 ^ k * (Finset.Iic (k, 0)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) f) *
      ((1 + ‖z‖) ^ k)⁻¹ := by sorry
