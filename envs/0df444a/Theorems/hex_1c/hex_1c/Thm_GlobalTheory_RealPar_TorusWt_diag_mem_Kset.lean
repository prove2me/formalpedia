-- Prove2me | Theorems.hex_1c.hex_1c.Thm_GlobalTheory_RealPar_TorusWt_diag_mem_Kset
-- name    : GlobalTheory.RealPar.TorusWt.diag_mem_Kset
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T14:13:14.240251+00:00
-- url     : https://prove2.me/theorems/1c1c6897-f807-5158-837f-a00dc0392474
-- title:
--   Torus Wt: diag mem Kset
-- statement:
--   The Torus Wt construction uses the diag mem Kset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/TorusWeightVectorIffCartanWeightVector.lean#L55-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/TorusWeightVectorIffCartanWeightVector.lean#L55-L66

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_bb.hex_5f.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedSmooth
import Definitions.hex_fa.hex_a2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactExponentialSurjective
import Definitions.hex_f1.hex_b4.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_IsotypicSignedParameters
import Definitions.hex_28.hex_14.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsBlockOrd
import Definitions.hex_18.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_TorusWeightVectorIffCartanWeightVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.RealPar Matrix MeasureTheory
open scoped TensorProduct
open GlobalTheory GlobalTheory.RealPar GlobalTheory.RealPar.TorusWt
variable {p q n : ℕ}

theorem GlobalTheory.RealPar.TorusWt.diag_mem_Kset (ε : Fin n → Bool) (θ : Fin n → ℝ) :
    (Matrix.diagonal fun a => Complex.exp ((θ a : ℂ) * Complex.I)) ∈ Formalism.REAL.Kset ε := by sorry
