-- Prove2me | Theorems.hex_38.hex_7f.Thm_GlobalTheory_LabelNorm_labels_base
-- name    : GlobalTheory.LabelNorm.labels_base
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T20:24:42.312854+00:00
-- url     : https://prove2.me/theorems/387fe8de-9732-5e49-8354-9b6bf3e69f67
-- title:
--   Label Norm: labels base
-- statement:
--   The Label Norm construction uses the labels base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteFieldCharacterLabelsCompatNormPowInv.lean#L56-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteFieldCharacterLabelsCompatNormPowInv.lean#L56-L67

import Mathlib
import Definitions.hex_6a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabelsCharOne
import Definitions.hex_62.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalCharacterFormula
import Definitions.hex_eb.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesLabelExistsUniqueGLn
import Definitions.hex_c1.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFieldCharacterLabelsCompatNormPowInv
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.IndefiniteRowSideFullHecke.LevelCuspCharacters GlobalTheory.ParamLabel
open GlobalTheory GlobalTheory.LabelNorm
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.LabelNorm.labels_base (L : GlobalTheory.GLq.LabelDatum p) {N : ℕ} (hN : 0 < N) (χ : (ZMod p)ˣ →* ℂˣ) (a : (ZMod p)ˣ)
    (h : LabelsTame L χ a) :
    LabelsChar L (χ.comp (baseNorm p N)) (algebraMap (ZMod p) (Fbar p) (a : ZMod p)) := by sorry
