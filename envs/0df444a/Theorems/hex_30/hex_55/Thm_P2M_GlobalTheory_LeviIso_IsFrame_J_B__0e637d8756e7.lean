-- Prove2me | Theorems.hex_30.hex_55.Thm_P2M_GlobalTheory_LeviIso_IsFrame_J_B__0e637d8756e7
-- name    : P2M_GlobalTheory_LeviIso_IsFrame_J_B__0e637d8756e7
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:22:20.512777+00:00
-- url     : https://prove2.me/theorems/305544a4-6916-5d3b-91e6-c21b8294b104
-- title:
--   P2 M Global Theory Levi Iso Is Frame J B  0e637d8756e7: P2 M Global Theory Levi Iso Is Frame J B  0e637d8756e7
-- statement:
--   The P2 M Global Theory Levi Iso Is Frame J B  0e637d8756e7 construction uses the P2 M Global Theory Levi Iso Is Frame J B  0e637d8756e7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SigmaFiniteOfRealSmul.lean#L45-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SigmaFiniteOfRealSmul.lean#L45-L46

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_02.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SigmaFiniteOfRealSmul
import Theorems.hex_6b.hex_8c.Thm_Formalism_REAL_Jm_conjTranspose
import Theorems.hex_aa.hex_83.Thm_Formalism_REAL_Jm_mul_self

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open Formalism.REAL (Jm UJ inUJ hs muG Jm_mul_self Jm_conjTranspose)
noncomputable section
open GlobalTheory GlobalTheory.LeviIso
variable {n n₀ a : ℕ} {j : Fin a → ℕ}
variable {ε : Fin n → Bool} {ε₀ : Fin n₀ → Bool} {B : ∀ i, Matrix (Fin n) (Fin (j i)) ℂ}
  {B₀ : Matrix (Fin n) (Fin n₀) ℂ}

theorem P2M_GlobalTheory_LeviIso_IsFrame_J_B__0e637d8756e7 (h : IsFrame ε ε₀ B B₀) (i : Fin a) : (B i)ᴴ * Jm ε * B₀ = 0 := by sorry

alias «GlobalTheory».«LeviIso».«IsFrame».«J_B₀» := P2M_GlobalTheory_LeviIso_IsFrame_J_B__0e637d8756e7
