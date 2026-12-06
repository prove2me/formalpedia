-- Prove2me | Theorems.hex_1c.hex_a3.Thm_GlobalTheory_SympFrames_quad_eq_trace
-- name    : GlobalTheory.SympFrames.quad_eq_trace
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:10:38.936566+00:00
-- url     : https://prove2.me/theorems/1ca3910a-7e45-5f51-a6a2-4f5ff24d7c2e
-- title:
--   Symp Frames: quad eq trace
-- statement:
--   The Symp Frames construction uses the quad eq trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanTraceSymplecticFormOrthonormalFrames.lean#L32-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanTraceSymplecticFormOrthonormalFrames.lean#L32-L42

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_89.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsArchimedeanPairNegativeSymplecticPairing
import Definitions.hex_00.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanTraceSymplecticFormOrthonormalFrames
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix Classical GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
noncomputable section
open GlobalTheory GlobalTheory.SympFrames

theorem GlobalTheory.SympFrames.quad_eq_trace {α β : Type} [Fintype α] [Fintype β]
    (U U' : Matrix α β ℂ) (X : Matrix α α ℂ) (Y : Matrix β β ℂ) :
    ∑ i, ∑ j, ∑ k, ∑ l, U i j * X i k * Y j l * star (U' k l) = (Uᵀ * X * U'.map star * Yᵀ).trace := by sorry
