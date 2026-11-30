-- Prove2me | Theorems.hex_13.hex_37.Thm_GlobalTheory_FinGL_Mir_dm_fourier
-- name    : GlobalTheory.FinGL.Mir.dm_fourier
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:29:43.301499+00:00
-- url     : https://prove2.me/theorems/1337e7c9-c1b6-5417-9bb3-d4951c76024f
-- title:
--   Mir: dm fourier
-- statement:
--   The Mir construction uses the dm fourier property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankMirabolicWhittakerEigenspace.lean#L583-L616
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankMirabolicWhittakerEigenspace.lean#L583-L616

import Mathlib
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_46.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankMirabolicWhittakerEigenspace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FinGL GlobalTheory.FinGL.Mir
open GlobalTheory.FinGL Formalism.L2.DIV Module
variable {F : Type} [Field F] [Fintype F] {n : ℕ} {P : Subgroup (GL (Fin n) F)} {V : Type} [AddCommGroup V] [Module ℂ V]
variable (π : Representation ℂ P V) {ψ : AddChar F ℂ}
variable [FiniteDimensional ℂ V]

theorem GlobalTheory.FinGL.Mir.dm_fourier (hψ : ψ ≠ 1) (hU : unip F n ≤ P) {a m : Fin n} (ham : a < m)
    (hD : ∀ (d : Fin n → F) (g : GL (Fin n) F), (∀ i, m ≤ i → d i = 1) →
      (g : Matrix (Fin n) (Fin n) F) = Matrix.diagonal d → g ∈ P) :
    dm π ψ (pat F n 0 0 a m) (edgeSum (cutEdge m)) = dm π ψ (pat F n 0 0 (a + 1) m) (edgeSum (cutEdge m)) +
      (Fintype.card F - 1) *
        dm π ψ (pat F n 0 0 (a + 1) m) (fun u => edgeSum (cutEdge m) u + (u : Matrix (Fin n) (Fin n) F) a m) := by sorry
