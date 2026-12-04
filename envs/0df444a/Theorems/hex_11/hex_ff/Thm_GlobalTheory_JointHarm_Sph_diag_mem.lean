-- Prove2me | Theorems.hex_11.hex_ff.Thm_GlobalTheory_JointHarm_Sph_diag_mem
-- name    : GlobalTheory.JointHarm.Sph.diag_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T11:46:49.495878+00:00
-- url     : https://prove2.me/theorems/11ffc8aa-d7cf-5c0e-88ff-4187033e4629
-- title:
--   Sph: diag mem
-- statement:
--   The Sph construction uses the diag mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LowestWeightMatrixCoefficientDependsOnWeight.lean#L29-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LowestWeightMatrixCoefficientDependsOnWeight.lean#L29-L32

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHolRepOfIsTau
import Definitions.hex_02.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaDecompComplexifiedMaxCompact
import Definitions.hex_fa.hex_a2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactExponentialSurjective
import Definitions.hex_9b.hex_00.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LowestWeightMatrixCoefficientDependsOnWeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.MainNotions.S GlobalTheory.JointHarm
noncomputable section
open GlobalTheory GlobalTheory.JointHarm GlobalTheory.JointHarm.Sph
variable {n : ℕ} {ε : Fin n → Bool} {μ : Fin n → ℝ}

theorem GlobalTheory.JointHarm.Sph.diag_mem {d : Fin n → ℂ} (hd : ∀ a, d a ≠ 0) : Matrix.diagonal d ∈ GlobalTheory.Dec.KC ε := by sorry
