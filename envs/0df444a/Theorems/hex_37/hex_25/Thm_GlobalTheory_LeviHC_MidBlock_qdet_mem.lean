-- Prove2me | Theorems.hex_37.hex_25.Thm_GlobalTheory_LeviHC_MidBlock_qdet_mem
-- name    : GlobalTheory.LeviHC.MidBlock.qdet_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:34:19.656719+00:00
-- url     : https://prove2.me/theorems/3725bc65-d6b9-5430-a1f1-4d63a18b7d79
-- title:
--   Mid Block: qdet mem
-- statement:
--   The Mid Block construction uses the qdet mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteModuleGradedQuantumDet.lean#L28-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteModuleGradedQuantumDet.lean#L28-L39

import Mathlib
import Definitions.hex_6d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixMulVecBasis
import Definitions.hex_46.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CapelliDetBlockLeviCongrModUpperBlockIdeal
import Definitions.hex_0c.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_QdetPolyMapMonic
import Definitions.hex_7c.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteModuleGradedQuantumDet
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar
open GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.LeviHC
noncomputable section
open GlobalTheory GlobalTheory.LeviHC GlobalTheory.LeviHC.MidBlock
variable {A A' : Type} [Ring A] [Algebra ℂ A] [Ring A'] [Algebra ℂ A']

theorem GlobalTheory.LeviHC.MidBlock.qdet_mem (S : Subalgebra ℂ A) {n : ℕ} {E : Fin n → Fin n → A} (h : ∀ a b, E a b ∈ S) (u : ℂ) :
    Formalism.REAL.qdet E u ∈ S := by sorry
