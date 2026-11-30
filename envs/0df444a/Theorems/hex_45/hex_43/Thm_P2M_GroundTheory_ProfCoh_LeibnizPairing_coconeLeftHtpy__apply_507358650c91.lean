-- Prove2me | Theorems.hex_45.hex_43.Thm_P2M_GroundTheory_ProfCoh_LeibnizPairing_coconeLeftHtpy__apply_507358650c91
-- name    : P2M_GroundTheory_ProfCoh_LeibnizPairing_coconeLeftHtpy__apply_507358650c91
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:34:03.035575+00:00
-- url     : https://prove2.me/theorems/4543e72b-9753-5404-9bd4-dc7334815bdf
-- title:
--   P2 M Ground Theory Prof Coh Leibniz Pairing cocone Left Htpy  apply 507358650c91: P2 M Ground Theory Prof Coh Leibniz Pairing cocone Left Htpy  apply 507358650c91
-- statement:
--   The P2 M Ground Theory Prof Coh Leibniz Pairing cocone Left Htpy  apply 507358650c91 construction uses the P2 M Ground Theory Prof Coh Leibniz Pairing cocone Left Htpy  apply 507358650c91 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RealPlaces/ConeHomotopy.lean#L116-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RealPlaces/ConeHomotopy.lean#L116-L121

import Mathlib
import Definitions.hex_f4.hex_00.Def_GroundTheory_ProfiniteCohomology_RealPlaces_ConeDefs
import Definitions.hex_1d.hex_72.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_ConePairing
import Definitions.hex_f5.hex_67.Def_GroundTheory_ProfiniteCohomology_RealPlaces_ConeHomotopy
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
open GroundTheory.ProfCoh.LeibnizPairing
variable {K L K' L' N N' : CochainComplex (ModuleCat.{u} k) ℕ} {f : K ⟶ L} {f' : K' ⟶ L'}
  (μL : LeibnizPairing L N' L') (ρ : N ⟶ N') (μK : LeibnizPairing K N K')
  (η : ∀ {r s n : ℕ}, r + s = n → K.X r →ₗ[k] N.X s →ₗ[k] shiftNegOneX L' n)

theorem P2M_GroundTheory_ProfCoh_LeibnizPairing_coconeLeftHtpy__apply_507358650c91 {r s n : ℕ} (h : r + s = n) (x : K.X r) (y : shiftNegOneX L r)
    (z : N.X s) :
    coconeLeftHtpyμ μL ρ μK η (f := f) (f' := f') h ((x, y) : K.X r × shiftNegOneX L r) z =
      ((μK.μ h x z, μL.shiftLeft r s n h y ((ρ.f s).hom z) + η h x z) :
        K'.X n × shiftNegOneX L' n) := by sorry

alias «GroundTheory».«ProfCoh».«LeibnizPairing».«coconeLeftHtpyμ_apply» := P2M_GroundTheory_ProfCoh_LeibnizPairing_coconeLeftHtpy__apply_507358650c91
