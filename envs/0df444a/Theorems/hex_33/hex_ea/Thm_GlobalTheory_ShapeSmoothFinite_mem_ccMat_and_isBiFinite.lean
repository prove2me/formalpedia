-- Prove2me | Theorems.hex_33.hex_ea.Thm_GlobalTheory_ShapeSmoothFinite_mem_ccMat_and_isBiFinite
-- name    : GlobalTheory.ShapeSmoothFinite.mem_ccMat_and_isBiFinite
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T10:51:27.375579+00:00
-- url     : https://prove2.me/theorems/33eae73d-78c2-57fa-968f-f4b7db43fff4
-- title:
--   Shape Smooth Finite: mem cc Mat and is Bi Finite
-- statement:
--   The Shape Smooth Finite construction uses the mem cc Mat and is Bi Finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PseudoCoeffShapeSmoothCompactSupport.lean#L15-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PseudoCoeffShapeSmoothCompactSupport.lean#L15-L24

import Mathlib
import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Definitions.hex_cb.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CutoffMulPolyMemCcMat
import Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsLastSide
import Definitions.hex_c9.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBiFiniteSubspace
import Definitions.hex_fb.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PseudoCoeffShapeSmoothCompactSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Orb GlobalTheory.PsCo.Pc1
open Formalism.REAL (UJ KG toM)
open GlobalTheory GlobalTheory.ShapeSmoothFinite

theorem GlobalTheory.ShapeSmoothFinite.mem_ccMat_and_isBiFinite {n : ℕ} (ε : Fin n → Bool) (d : ℕ) (φ : Mat n → ℂ) (hφ : φ ∈ ShapeM ε d) :
    (fun g : UJ ε => φ (toM g)) ∈ CcMat (ujMat ε) ∧ IsBiFinite (KG ε) (fun g : UJ ε => φ (toM g)) := by sorry
