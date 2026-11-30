-- Prove2me | Theorems.hex_39.hex_d8.Thm_P2M_GroundTheory_ProfCoh_mappingCoconeNat_homology_exact__a689aa106523
-- name    : P2M_GroundTheory_ProfCoh_mappingCoconeNat_homology_exact__a689aa106523
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:04:59.871324+00:00
-- url     : https://prove2.me/theorems/39d8a6ba-b84c-4169-9402-a2912128eac4
-- title:
--   P2 M Ground Theory Prof Coh mapping Cocone Nat homology exact  a689aa106523: P2 M Ground Theory Prof Coh mapping Cocone Nat homology exact  a689aa106523
-- statement:
--   The P2 M Ground Theory Prof Coh mapping Cocone Nat homology exact  a689aa106523 construction uses the P2 M Ground Theory Prof Coh mapping Cocone Nat homology exact  a689aa106523 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CompactSupportCohomology/ShiftNegOneHomologyIsoSymmHom.lean#L232-L236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CompactSupportCohomology/ShiftNegOneHomologyIsoSymmHom.lean#L232-L236

import Mathlib
import Definitions.hex_f9.hex_e3.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_HomApplyHomApplyEqOfCompEq
import Definitions.hex_b0.hex_6e.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_ShiftNegOneHomologyIsoSymmHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory Limits
universe u
variable {k : Type u} [CommRing k]
open GroundTheory.ProfCoh.mappingCoconeNat
variable {K L : CochainComplex (ModuleCat.{u} k) ℕ} (f : K ⟶ L)

theorem P2M_GroundTheory_ProfCoh_mappingCoconeNat_homology_exact__a689aa106523 (n : ℕ) :
    (ShortComplex.mk _ _ (homologyδ_homologyMap_fst f n)).Exact := by sorry

alias «GroundTheory».«ProfCoh».«mappingCoconeNat».«homology_exact₂» := P2M_GroundTheory_ProfCoh_mappingCoconeNat_homology_exact__a689aa106523
