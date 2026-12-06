-- Prove2me | Theorems.hex_24.hex_4d.Thm_GlobalTheory_CartanFrame_herm_invol_diag
-- name    : GlobalTheory.CartanFrame.herm_invol_diag
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:14:54.819069+00:00
-- url     : https://prove2.me/theorems/244d60fd-5d2b-5cb4-a323-9a5a04edf5f5
-- title:
--   Cartan Frame: herm invol diag
-- statement:
--   The Cartan Frame construction uses the herm invol diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CartanSkewHermitianNormalForm.lean#L20-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CartanSkewHermitianNormalForm.lean#L20-L43

import Mathlib
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CombineApply
import Definitions.hex_98.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartanSkewHermitianNormalForm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Matrix TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CartanFrame
open Matrix
open scoped ComplexOrder

theorem GlobalTheory.CartanFrame.herm_invol_diag {n : ℕ} {S : Matrix (Fin n) (Fin n) ℂ} (hS : S.IsHermitian) (h2 : S * S = 1) :
    ∃ (U : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℝ), Uᴴ * U = 1 ∧
      S * U = U * diagonal (fun j => (d j : ℂ)) ∧ ∀ j, d j = 1 ∨ d j = -1 := by sorry
