-- Prove2me | Theorems.hex_39.hex_57.Thm_GlobalTheory_QhtUnip_HeightBound_htFin_le_bd
-- name    : GlobalTheory.QhtUnip.HeightBound.htFin_le_bd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T07:05:00.131305+00:00
-- url     : https://prove2.me/theorems/395732f9-2f20-52aa-90cd-c7b4568baf81
-- title:
--   Height Bound: ht Fin le bd
-- statement:
--   The Height Bound construction uses the ht Fin le bd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightBoundedOfBoundedEntries.lean#L60-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightBoundedOfBoundedEntries.lean#L60-L67

import Mathlib
import Definitions.hex_cf.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisZero
import Definitions.hex_0f.hex_65.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ConjTransposeBoostMulSignatureMulBoost
import Definitions.hex_6f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightBoundedOfBoundedEntries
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.QhtUnip
noncomputable section
open GlobalTheory GlobalTheory.QhtUnip GlobalTheory.QhtUnip.HeightBound
variable {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E]
variable {n : ℕ}

theorem GlobalTheory.QhtUnip.HeightBound.htFin_le_bd {S : Finset (Pl F)} {c : ℝ≥0} (hc : 1 ≤ c) (g : GL (Fin n) (AE F E))
    (hg : ∀ i j, (g : Matrix (Fin n) (Fin n) (AE F E)) i j ∈ bddA E S c)
    (hg' : ∀ i j, ((g⁻¹ : GL (Fin n) (AE F E)) : Matrix (Fin n) (Fin n) (AE F E)) i j ∈ bddA E S c) (v : Pl F) :
    htFin F v (Formalism.UG.bc (compFin F E v) g) ≤ c := by sorry
