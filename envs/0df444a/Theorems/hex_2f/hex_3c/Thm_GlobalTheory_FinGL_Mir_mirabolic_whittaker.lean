-- Prove2me | Theorems.hex_2f.hex_3c.Thm_GlobalTheory_FinGL_Mir_mirabolic_whittaker
-- name    : GlobalTheory.FinGL.Mir.mirabolic_whittaker
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:14:01.963025+00:00
-- url     : https://prove2.me/theorems/2f3cd1fb-01ce-52be-bd8f-3f0d9b899fa9
-- title:
--   Mir: mirabolic whittaker
-- statement:
--   The Mir construction uses the mirabolic whittaker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankMirabolicWhittakerEigenspace.lean#L620-L686
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankMirabolicWhittakerEigenspace.lean#L620-L686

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

theorem GlobalTheory.FinGL.Mir.mirabolic_whittaker (F : Type) [Field F] [Fintype F] (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (k : ℕ)
    (P : Subgroup (GL (Fin (k + 1)) F))
    (hP : ∀ g, g ∈ P ↔ ∀ j, (g : Matrix (Fin (k + 1)) (Fin (k + 1)) F) (Fin.last k) j =
      (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) F) (Fin.last k) j)
    (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (π : Representation ℂ P V) :
    finrank ℂ (eig π {p | (p : GL (Fin (k + 1)) F) ∈ unipSym F (k + 1) 0 k}
        fun p => ψ (edgeSum (symEdge 0 k) (p : GL (Fin (k + 1)) F))) =
      ∑ j ∈ Finset.range (k + 1), gam (Fintype.card F) (k - j) *
        finrank ℂ (eig π {p | (p : GL (Fin (k + 1)) F) ∈ unip F (k + 1)}
          fun p => ψ (edgeSum (cutEdge (j)) (p : GL (Fin (k + 1)) F))) := by sorry
