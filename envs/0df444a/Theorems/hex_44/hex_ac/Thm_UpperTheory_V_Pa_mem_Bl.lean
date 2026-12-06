-- Prove2me | Theorems.hex_44.hex_ac.Thm_UpperTheory_V_Pa_mem_Bl
-- name    : UpperTheory.V.Pa.mem_Bl
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T22:33:29.318756+00:00
-- url     : https://prove2.me/theorems/44ac7220-35d2-5a1a-bc7a-a92cb7fb2f31
-- title:
--   Pa: mem Bl
-- statement:
--   The Pa construction uses the mem Bl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/DegreeCountCohomology/IsDualPair.lean#L15-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/DegreeCountCohomology/IsDualPair.lean#L15-L21

import Definitions.hex_e5.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_TaylorWilesObstructionBound
import Definitions.hex_a1.hex_d5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DegreeCountCohomology_IsDualPair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix UpperTheory.V.Alg UpperTheory.V.W
open UpperTheory UpperTheory.V UpperTheory.V.Pa
variable {R Γ M : Type} [CommRing R] [Group Γ] [AddCommGroup M] [Module R M] (ρ : Representation R Γ M)

theorem UpperTheory.V.Pa.mem_Bl {z : Γ → M} : z ∈ Bl ρ ↔ ∃ m, ∀ g, z g = ρ g m - m := by sorry
