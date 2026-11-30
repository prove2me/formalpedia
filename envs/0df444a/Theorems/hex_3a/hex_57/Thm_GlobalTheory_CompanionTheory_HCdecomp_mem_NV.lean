-- Prove2me | Theorems.hex_3a.hex_57.Thm_GlobalTheory_CompanionTheory_HCdecomp_mem_NV
-- name    : GlobalTheory.CompanionTheory.HCdecomp.mem_NV
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T07:23:18.763821+00:00
-- url     : https://prove2.me/theorems/3a57bab3-e30a-474d-9d2a-2dc75e26c2ba
-- title:
--   HCdecomp: mem NV
-- statement:
--   The HCdecomp construction uses the mem NV property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/InNOfMem.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/InNOfMem.lean#L21-L23

import Mathlib
import Definitions.hex_f7.hex_db.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_LowKMultOneP
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_2a.hex_4a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_InNOfMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HCdecomp
open Formalism.REAL (GlRel)
open CompanionTheory.D.LK
variable {n : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.CompanionTheory.HCdecomp.mem_NV (E : Fin n → Fin n → Module.End ℂ V) {a b : Fin n} (h : a < b) (w : V) :
    E a b w ∈ NV E := by sorry
