-- Prove2me | Theorems.hex_3c.hex_e6.Thm_PositivityTheory_RL_Frame_frame_conj
-- name    : PositivityTheory.RL.Frame.frame_conj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:57:29.65016+00:00
-- url     : https://prove2.me/theorems/3ce615a5-4bc5-51c2-acf0-3a215e325a87
-- title:
--   Frame: frame conj
-- statement:
--   The Frame construction uses the frame conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/GaussianSeminormBounds/RealSeminormFiltration/RLFrame.lean#L130-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/GaussianSeminormBounds/RealSeminormFiltration/RLFrame.lean#L130-L215

import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_86.hex_32.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix ComplexOrder MatrixOrder
open Formalism.BasicNotions.TH GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open PositivityTheory PositivityTheory.RL PositivityTheory.RL.Frame

theorem PositivityTheory.RL.Frame.frame_conj {n r s : ℕ} (hn : r + s = n) (M φ : Matrix (Fin n) (Fin n) ℂ) (B : Matrix (Fin n) (Fin r ⊕ Fin s) ℂ)
    (hB : Bᴴ * M * B = Matrix.diagonal (fun a => (sg r s a : ℂ))) (hφ : φ * φ = 1) (hiso : φᴴ * M * φ = M)
    (hpos : ∀ x : Fin n → ℂ, x ≠ 0 → 0 < (star x ⬝ᵥ (φᴴ * M) *ᵥ x).re) :
    ∃ C : Matrix (Fin n) (Fin r ⊕ Fin s) ℂ, Cᴴ * M * C = Matrix.diagonal (fun a => (sg r s a : ℂ)) ∧
      (∃ C' : Matrix (Fin r ⊕ Fin s) (Fin n) ℂ, C * C' = 1) ∧ φ * C = C * Matrix.diagonal (fun a => (sg r s a : ℂ)) := by sorry
