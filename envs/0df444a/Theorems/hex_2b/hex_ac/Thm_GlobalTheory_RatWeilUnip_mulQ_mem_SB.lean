-- Prove2me | Theorems.hex_2b.hex_ac.Thm_GlobalTheory_RatWeilUnip_mulQ_mem_SB
-- name    : GlobalTheory.RatWeilUnip.mulQ_mem_SB
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:55:47.243174+00:00
-- url     : https://prove2.me/theorems/2bac9990-6ca7-5ad3-9852-3b9c6a54f2ba
-- title:
--   Rat Weil Unip: mul Q mem SB
-- statement:
--   The Rat Weil Unip construction uses the mul Q mem SB property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowerUnipotentHasRationalWeilOperatorQuadraticCh.lean#L76-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowerUnipotentHasRationalWeilOperatorQuadraticCh.lean#L76-L79

import Mathlib
import Definitions.hex_5d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActFromBlocks
import Definitions.hex_5f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicAddCharEqArchimedeanMulFinprodLocalStatement
import Definitions.hex_19.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowerUnipotentRealisedOnAdelicSchwartz
import Definitions.hex_42.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerMemSchwartzBruhatFinitePlace
import Definitions.hex_57.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyAlgebraMapMemIntegers
import Definitions.hex_5e.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowerUnipotentHasRationalWeilOperatorQuadraticCh
import Theorems.hex_6f.hex_7c.Thm_GlobalTheory_AdelicSvNQuad_archMul_temperate
import Theorems.hex_7c.hex_21.Thm_GlobalTheory_AdelicSvNQuad_continuous_quad
import Theorems.hex_ff.hex_d9.Thm_GlobalTheory_AdelicSvNQuad_map_quad
import Theorems.hex_b0.hex_bf.Thm_GlobalTheory_AdelicSvNQuad_quad_add
import Theorems.hex_b6.hex_11.Thm_GlobalTheory_AdelicSvNQuad_quad_neg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix GlobalTheory.VacAny
open NumberField IsDedekindDomain MeasureTheory Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RatWeilOp
open GlobalTheory GlobalTheory.RatWeilUnip
open GlobalTheory.AdelicSvNQuad (quad map_quad quad_neg quad_add continuous_quad archMul archMul_temperate)
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]

theorem GlobalTheory.RatWeilUnip.mulQ_mem_SB {K : Type} [CommRing K] [TopologicalSpace K] [IsTopologicalRing K] [NonarchimedeanAddGroup K]
    (χ : AddChar K ℂ) (hχ : Continuous χ) (h : K) (A : Matrix κ κ K) {φ : (κ → K) → ℂ} (hφ : φ ∈ SB (κ → K)) :
    mulQ χ h A φ ∈ SB (κ → K) := by sorry
