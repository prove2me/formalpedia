-- Prove2me | Theorems.hex_2e.hex_29.Thm_GlobalTheory_FinGL_Mir_dm_conj_le
-- name    : GlobalTheory.FinGL.Mir.dm_conj_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:35:36.240913+00:00
-- url     : https://prove2.me/theorems/2e295b8c-a038-5608-8abf-33980a54737a
-- title:
--   Mir: dm conj le
-- statement:
--   The Mir construction uses the dm conj le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankMirabolicWhittakerEigenspace.lean#L383-L385
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankMirabolicWhittakerEigenspace.lean#L383-L385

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
omit [Fintype F]

theorem GlobalTheory.FinGL.Mir.dm_conj_le {H H' : Subgroup (GL (Fin n) F)} {f f' : GL (Fin n) F → F} {g : GL (Fin n) F} (hg : g ∈ P)
    (h : ∀ s ∈ H', g⁻¹ * s * g ∈ H ∧ f (g⁻¹ * s * g) = f' s) : dm π ψ H f ≤ dm π ψ H' f' := by sorry
