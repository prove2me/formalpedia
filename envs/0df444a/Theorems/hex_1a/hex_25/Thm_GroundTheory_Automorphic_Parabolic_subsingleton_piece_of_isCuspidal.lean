-- Prove2me | Theorems.hex_1a.hex_25.Thm_GroundTheory_Automorphic_Parabolic_subsingleton_piece_of_isCuspidal
-- name    : GroundTheory.Automorphic.Parabolic.subsingleton_piece_of_isCuspidal
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:18:45.276418+00:00
-- url     : https://prove2.me/theorems/1a25af89-7278-4489-80d8-5b2633f9791f
-- title:
--   Parabolic: subsingleton piece of is Cuspidal
-- statement:
--   The Parabolic construction uses the subsingleton piece of is Cuspidal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FiniteLengthPieces.lean#L31-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FiniteLengthPieces.lean#L31-L36

import Mathlib
import Definitions.hex_26.hex_1e.Def_GroundTheory_AutomorphicForms_GeometricLemma
import Definitions.hex_15.hex_24.Def_GroundTheory_AutomorphicForms_LeviStagesProduct
import Definitions.hex_83.hex_13.Def_GroundTheory_AutomorphicForms_FiniteLengthPieces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {β δ : Fin n → ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]

theorem GroundTheory.Automorphic.Parabolic.subsingleton_piece_of_isCuspidal {σ : Representation ℂ (levi F n β) W}
    (hc : IsCuspidal σ) {w : Equiv.Perm (Fin n)}
    (h : ¬ ∀ a b, β (w a) = β (w b) → δ a = δ b) :
    Subsingleton (indSpace (cellLeviSub F β δ w) (normInducing σ δ w)) := by sorry
