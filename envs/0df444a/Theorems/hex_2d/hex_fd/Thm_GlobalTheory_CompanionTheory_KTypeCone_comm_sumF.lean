-- Prove2me | Theorems.hex_2d.hex_fd.Thm_GlobalTheory_CompanionTheory_KTypeCone_comm_sumF
-- name    : GlobalTheory.CompanionTheory.KTypeCone.comm_sumF
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:28:47.692646+00:00
-- url     : https://prove2.me/theorems/2dfd64e5-b82c-535b-94e8-b4622b492676
-- title:
--   KType Cone: comm sum F
-- statement:
--   The KType Cone construction uses the comm sum F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealKTypesInCone.lean#L126-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealKTypesInCone.lean#L126-L131

import Mathlib
import Definitions.hex_03.hex_ee.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_MuQMemHarmSet
import Definitions.hex_a5.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealKTypesInCone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KTypeCone
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open Formalism.REAL (GlRel KHighest)
variable {n : ℕ} {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]
local notation "𝐘" => WithLp 2 (V × W)

theorem GlobalTheory.CompanionTheory.KTypeCone.comm_sumF {E E' : Fin n → Fin n → Module.End ℂ V} {F F' : Fin n → Fin n → Module.End ℂ W}
    (hE : ∀ a b c d, E a b * E' c d = E' c d * E a b) (hF : ∀ a b c d, F a b * F' c d = F' c d * F a b)
    (a b c d : Fin n) : sumF E F a b * sumF E' F' c d = sumF E' F' c d * sumF E F a b := by sorry
