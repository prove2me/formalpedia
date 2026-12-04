-- Prove2me | Theorems.hex_1c.hex_ac.Thm_GlobalTheory_GramAdapted_col_eq
-- name    : GlobalTheory.GramAdapted.col_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T15:52:29.920668+00:00
-- url     : https://prove2.me/theorems/1cac7827-1c84-5626-8e0d-7d1ff69525d5
-- title:
--   Gram Adapted: col eq
-- statement:
--   The Gram Adapted construction uses the col eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HyperbolicPairSplittingMatrix.lean#L26-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HyperbolicPairSplittingMatrix.lean#L26-L29

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_2e.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalDarbouxHermitianTensorAdeles
import Definitions.hex_14.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPairSplittingMatrix
import Theorems.hex_7c.hex_54.Thm_Formalism_L2_DIV_KerChain_col_eq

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
open GlobalTheory GlobalTheory.GramAdapted

theorem GlobalTheory.GramAdapted.col_eq {E : Type} [Field E] {k n : ℕ} (ι : Matrix (Fin k) (Fin n) E) (i : Fin n) :
    (fun r => ι r i) = ι *ᵥ Pi.single i 1 := by sorry
