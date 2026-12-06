-- Prove2me | Theorems.hex_26.hex_2f.Thm_GlobalTheory_DiagLagrMove_gram_frame
-- name    : GlobalTheory.DiagLagrMove.gram_frame
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T23:00:19.165449+00:00
-- url     : https://prove2.me/theorems/262fbd58-c00e-5dac-9151-0e5bdf4d5546
-- title:
--   Diag Lagr Move: gram frame
-- statement:
--   The Diag Lagr Move construction uses the gram frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubledSpaceDarbouxCharacter.lean#L58-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubledSpaceDarbouxCharacter.lean#L58-L64

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_37.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledSpaceDarbouxCharacter
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_f2.hex_10.Thm_GlobalTheory_LocalQuad_HermClass_Congr_fromBlocks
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
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.DiagLagrMove
open Matrix
variable {K : Type} [Field K] {σ : K →+* K} {β : Type} [Fintype β] [DecidableEq β]

theorem GlobalTheory.DiagLagrMove.gram_frame (hσ : ∀ x, σ (σ x) = x) {J : Matrix β β K} (hJ : (J.map σ)ᵀ = -J) {ν : Type} [Fintype ν]
    [DecidableEq ν] (Z Z' : Matrix β ν K) (h : Zᵀ * J * Z.map σ = 0) (a : Zᵀ * J * Z'.map σ = 1)
    (b : Z'ᵀ * J * Z'.map σ = 0) :
    (fromCols Z Z')ᵀ * J * (fromCols Z Z').map σ = fromBlocks 0 1 (-1) 0 := by sorry
