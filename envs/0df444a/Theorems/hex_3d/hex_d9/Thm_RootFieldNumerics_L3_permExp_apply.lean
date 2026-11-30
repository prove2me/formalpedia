-- Prove2me | Theorems.hex_3d.hex_d9.Thm_RootFieldNumerics_L3_permExp_apply
-- name    : RootFieldNumerics.L3.permExp_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:24:59.772826+00:00
-- url     : https://prove2.me/theorems/3dd948aa-4993-4690-8e30-3a495e69b4c6
-- title:
--   L3: perm Exp apply
-- statement:
--   The L3 construction uses the perm Exp apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/ExistsDegreeOneClass.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/ExistsDegreeOneClass.lean#L10-L12

import Mathlib
import Definitions.hex_3c.hex_a3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_CompactGapsGE
import Definitions.hex_6f.hex_fb.Def_Development_WeilBound_CoreStatements_FlagImmersions_ExistsDegreeOneClass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Filter Topology GlobalTheory.CompanionTheory.Ar.Top
open RootFieldNumerics RootFieldNumerics.L3
variable {Ψ : Type} [Fintype Ψ] {N : ℕ}

theorem RootFieldNumerics.L3.permExp_apply (σ : Ψ → Equiv.Perm (Fin N)) (x : Ψ × Fin N) :
    permExp σ x = N - 1 - ((σ x.1 x.2 : Fin N) : ℕ) := by sorry
