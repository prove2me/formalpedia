-- Prove2me | Theorems.hex_24.hex_ab.Thm_GroundTheory_ProfCoh_toCartierDualCartierDual_hom_apply
-- name    : GroundTheory.ProfCoh.toCartierDualCartierDual_hom_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T09:43:55.03336+00:00
-- url     : https://prove2.me/theorems/24ab68ed-b95e-5594-b28a-132d71431203
-- title:
--   Prof Coh: to Cartier Dual Cartier Dual hom apply
-- statement:
--   The Prof Coh construction uses the to Cartier Dual Cartier Dual hom apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CartierDualDefs.lean#L140-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CartierDualDefs.lean#L140-L144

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
variable (K L)
variable {K L}
variable (K L)
variable {K L}

theorem GroundTheory.ProfCoh.toCartierDualCartierDual_hom_apply (M : Rep.{u} (ULift.{u} ℤ) Gal(L/K)) (m : M)
    (f : M →ₗ[ULift.{u} ℤ] galUnits.{u} K L) :
    ((toCartierDualCartierDual K L M).hom m :
      (M →ₗ[ULift.{u} ℤ] galUnits.{u} K L) →ₗ[ULift.{u} ℤ] galUnits.{u} K L) f = f m := by sorry

attribute [defeq] GroundTheory.ProfCoh.toCartierDualCartierDual_hom_apply
