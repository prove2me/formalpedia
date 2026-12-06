-- Prove2me | Theorems.hex_3d.hex_76.Thm_GlobalTheory_SymChain_RowShift_extZ_add_row
-- name    : GlobalTheory.SymChain.RowShift.extZ_add_row
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:21:58.765571+00:00
-- url     : https://prove2.me/theorems/3d762ac3-01c5-5fa6-81c7-abd5e6216b0c
-- title:
--   Row Shift: ext Z add row
-- statement:
--   The Row Shift construction uses the ext Z add row property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SymLevelChainTestFunctionAddRow.lean#L121-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SymLevelChainTestFunctionAddRow.lean#L121-L136

import Mathlib
import Definitions.hex_61.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_AllPositions
import Definitions.hex_d2.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IteratedDepthOneLevelCharacterClosedForm
import Definitions.hex_6e.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymLevelChainTestFunctionAddRow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain
open GlobalTheory GlobalTheory.SymChain GlobalTheory.SymChain.RowShift
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {s κ : ℕ} (S : SymData k s κ) (t : Type) [Fintype t] [DecidableEq t]

theorem GlobalTheory.SymChain.RowShift.extZ_add_row (hP : S.Pattern t) (j : ℕ) (q : Fin (s + 1)) (hq : q.val + 1 ≤ S.ρ)
    (w : Ix (Fin κ ⊕ Fin (s + 1)) t j → k) (hw : ∀ b, w b ∈ 𝒪[k])
    (h0 : ∀ l : Fin (s + 1), l.val ≤ q.val + 1 → w (.inl (.inr l)) = 0) (μ : kˣ →* ℂˣ) (hμ : IsTame μ)
    (M : Matrix (Ix (Fin κ ⊕ Fin (s + 1)) t j) (Ix (Fin κ ⊕ Fin (s + 1)) t j) k) :
    extZ _ ((S.P.iter t S.μ S.tame j).rho μ) (M + vecMulVec (Pi.single (.inl (.inr q)) 1) w) =
      extZ _ ((S.P.iter t S.μ S.tame j).rho μ) M := by sorry
