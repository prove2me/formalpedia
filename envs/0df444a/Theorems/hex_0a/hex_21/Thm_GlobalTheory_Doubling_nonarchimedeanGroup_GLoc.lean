-- Prove2me | Theorems.hex_0a.hex_21.Thm_GlobalTheory_Doubling_nonarchimedeanGroup_GLoc
-- name    : GlobalTheory.Doubling.nonarchimedeanGroup_GLoc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:10:49.797104+00:00
-- url     : https://prove2.me/theorems/0a21374c-3dea-51a5-84c8-9c0f96c7b234
-- title:
--   Doubling: nonarchimedean Group GLoc
-- statement:
--   The Doubling construction uses the nonarchimedean Group GLoc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NonarchimedeanGroupOfIsCompactIsOpen.lean#L91-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NonarchimedeanGroupOfIsCompactIsOpen.lean#L91-L95

import Mathlib
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_8a.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonarchimedeanGroupOfIsCompactIsOpen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Doubling
open scoped TensorProduct NNReal Topology
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
variable {m : ℕ} (J : Matrix (Fin m) (Fin m) E)

theorem GlobalTheory.Doubling.nonarchimedeanGroup_GLoc (v : HeightOneSpectrum (𝓞 F)) : NonarchimedeanGroup (GLoc σ J v) := by sorry
