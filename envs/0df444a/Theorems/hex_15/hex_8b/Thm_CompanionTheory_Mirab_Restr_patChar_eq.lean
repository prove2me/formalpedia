-- Prove2me | Theorems.hex_15.hex_8b.Thm_CompanionTheory_Mirab_Restr_patChar_eq
-- name    : CompanionTheory.Mirab.Restr.patChar_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:50:48.412609+00:00
-- url     : https://prove2.me/theorems/158b6b43-f8ca-595e-8d06-f9dc692c7a7b
-- title:
--   Restr: pat Char eq
-- statement:
--   The Restr construction uses the pat Char eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/MirabolicRestriction/MirabolicInduction/CuspidalRestrictsToInduced.lean#L126-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/MirabolicRestriction/MirabolicInduction/CuspidalRestrictsToInduced.lean#L126-L133

import Mathlib
import Definitions.hex_39.hex_12.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_BlockTriangularOfSubOne
import Definitions.hex_58.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalWhittaker
import Definitions.hex_3e.hex_32.Def_Development_AutomorphicSpectrum_Proofs_SemilocalMultiplicity_GelfandGraevMultOneHolds
import Definitions.hex_46.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankMirabolicWhittakerEigenspace
import Definitions.hex_4c.hex_32.Def_CompanionTheory_AutomorphicTheory_MirabolicRestriction_MirabolicInduction_IndFacts
import Definitions.hex_87.hex_3b.Def_CompanionTheory_AutomorphicTheory_MirabolicRestriction_MirabolicInduction_CuspidalRestrictsToInduced
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open CompanionTheory CompanionTheory.Mirab CompanionTheory.Mirab.Restr
open ReciprocityTheory.Ty.Fin
variable {k : Type} [Field k] [Fintype k] [DecidableEq k] {d : ℕ}

theorem CompanionTheory.Mirab.Restr.patChar_eq (ψ₀ : AddChar k ℂ) (u : GL (Fin d) k) :
    patChar (cutE k d 0) ψ₀ u = ψ₀ (sdg u) := by sorry
