-- Prove2me | Theorems.hex_3f.hex_85.Thm_GlobalTheory_ThK_PlaneEv_ei_ne_zero
-- name    : GlobalTheory.ThK.PlaneEv.ei_ne_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T22:55:16.344433+00:00
-- url     : https://prove2.me/theorems/3f859cbd-3515-5940-a37b-183af2cf51ec
-- title:
--   Plane Ev: ei ne zero
-- statement:
--   The Plane Ev construction uses the ei ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PlaneZeroInsertionLinearApply.lean#L102-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PlaneZeroInsertionLinearApply.lean#L102-L110

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_07.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaneZeroInsertionLinearApply
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.PlaneEv
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
variable {n d d₁ : ℕ}
open scoped Classical
variable (F : Type) [Field F] [NumberField F]
variable {F}

theorem GlobalTheory.ThK.PlaneEv.ei_ne_zero (hd : d = d₁ + 2) : ei (n := n) F hd ≠ 0 := by sorry
