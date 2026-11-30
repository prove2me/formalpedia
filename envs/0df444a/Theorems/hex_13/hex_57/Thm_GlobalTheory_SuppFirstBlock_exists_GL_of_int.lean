-- Prove2me | Theorems.hex_13.hex_57.Thm_GlobalTheory_SuppFirstBlock_exists_GL_of_int
-- name    : GlobalTheory.SuppFirstBlock.exists_GL_of_int
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:06:51.277092+00:00
-- url     : https://prove2.me/theorems/135716a9-748d-41b3-bb6c-cd05c5d8ba24
-- title:
--   Supp First Block: exists GL of int
-- statement:
--   The Supp First Block construction uses the exists GL of int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MemIntegralGLOfInParahoricDatumSupportMulBlockDi.lean#L15-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MemIntegralGLOfInParahoricDatumSupportMulBlockDi.lean#L15-L24

import Definitions.hex_2b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BorelParam
import Definitions.hex_75.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemIntegralGLOfInParahoricDatumSupportMulBlockDi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound
open GlobalTheory GlobalTheory.SuppFirstBlock
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.SuppFirstBlock.exists_GL_of_int {A : Type} [Fintype A] [DecidableEq A] (M : Matrix A A k)
    (hM : ∀ i j, M i j ∈ 𝒪[k]) (hd : valuation k M.det = 1) :
    ∃ g : GL A 𝒪[k], (GeneralLinearGroup.map (n := A) (algebraMap 𝒪[k] k) g : Matrix A A k) = M := by sorry
