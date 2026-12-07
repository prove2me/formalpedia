-- Prove2me | Theorems.hex_34.hex_9e.Thm_GlobalTheory_SliceFinDim_triSol_sum
-- name    : GlobalTheory.SliceFinDim.triSol_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:03:56.144484+00:00
-- url     : https://prove2.me/theorems/349ecaeb-bccd-5c6e-97e5-ef5552187a35
-- title:
--   Slice Fin Dim: tri Sol sum
-- statement:
--   The Slice Fin Dim construction uses the tri Sol sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzFamilyFiniteDimSpan.lean#L72-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzFamilyFiniteDimSpan.lean#L72-L77

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_dc.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFamilyFiniteDimSpan
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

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
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.SliceFinDim
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.SliceFinDim.triSol_sum (c : ℕ → ℕ → ℂ) (hc : ∀ n, c n n = 1) (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1), triSol c m * c n m = n := by sorry
