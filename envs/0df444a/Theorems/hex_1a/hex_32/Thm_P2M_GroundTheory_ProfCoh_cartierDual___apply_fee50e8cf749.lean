-- Prove2me | Theorems.hex_1a.hex_32.Thm_P2M_GroundTheory_ProfCoh_cartierDual___apply_fee50e8cf749
-- name    : P2M_GroundTheory_ProfCoh_cartierDual___apply_fee50e8cf749
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T09:43:48.957491+00:00
-- url     : https://prove2.me/theorems/1a3268c6-b4ee-5ded-bdec-dd9811291a22
-- title:
--   P2 M Ground Theory Prof Coh cartier Dual   apply fee50e8cf749: P2 M Ground Theory Prof Coh cartier Dual   apply fee50e8cf749
-- statement:
--   The P2 M Ground Theory Prof Coh cartier Dual   apply fee50e8cf749 construction uses the P2 M Ground Theory Prof Coh cartier Dual   apply fee50e8cf749 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CartierDualDefs.lean#L47-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CartierDualDefs.lean#L47-L51

import Mathlib
import Definitions.hex_28.hex_70.Def_GroundTheory_ProfiniteCohomology_CupProducts_Pairing
import Definitions.hex_69.hex_f3.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_UnitsInflationCochainsFHomApply
import Definitions.hex_a9.hex_ff.Def_GroundTheory_ProfiniteCohomology_CartierDualDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory
universe u
attribute [local instance 2000] Rep.hV2
variable (K L : Type u) [Field K] [Field L] [Algebra K L]
variable {K L}

theorem P2M_GroundTheory_ProfCoh_cartierDual___apply_fee50e8cf749 (M : Rep.{u} (ULift.{u} ℤ) Gal(L/K)) (σ : Gal(L/K))
    (f : M →ₗ[ULift.{u} ℤ] galUnits.{u} K L) (m : M) :
    ((cartierDual K L M).ρ σ f : M →ₗ[ULift.{u} ℤ] galUnits.{u} K L) m =
      (galUnits.{u} K L).ρ σ (f (M.ρ σ⁻¹ m)) := by sorry

alias «GroundTheory».«ProfCoh».«cartierDual_ρ_apply» := P2M_GroundTheory_ProfCoh_cartierDual___apply_fee50e8cf749
