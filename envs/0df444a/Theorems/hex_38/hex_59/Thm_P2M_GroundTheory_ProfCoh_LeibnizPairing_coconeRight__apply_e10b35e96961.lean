-- Prove2me | Theorems.hex_38.hex_59.Thm_P2M_GroundTheory_ProfCoh_LeibnizPairing_coconeRight__apply_e10b35e96961
-- name    : P2M_GroundTheory_ProfCoh_LeibnizPairing_coconeRight__apply_e10b35e96961
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:26:15.472269+00:00
-- url     : https://prove2.me/theorems/3859b6de-f6cb-533b-a82d-d79ee1f17176
-- title:
--   P2 M Ground Theory Prof Coh Leibniz Pairing cocone Right  apply e10b35e96961: P2 M Ground Theory Prof Coh Leibniz Pairing cocone Right  apply e10b35e96961
-- statement:
--   The P2 M Ground Theory Prof Coh Leibniz Pairing cocone Right  apply e10b35e96961 construction uses the P2 M Ground Theory Prof Coh Leibniz Pairing cocone Right  apply e10b35e96961 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CompactSupportCohomology/ConePairing.lean#L204-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CompactSupportCohomology/ConePairing.lean#L204-L209

import Mathlib
import Definitions.hex_c5.hex_7a.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_Pairing
import Definitions.hex_b0.hex_6e.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_ShiftNegOneHomologyIsoSymmHom
import Definitions.hex_1d.hex_72.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_ConePairing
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
variable {M' L L' : CochainComplex (ModuleCat.{u} k) ℕ} (μR : LeibnizPairing M' L L')
variable {M K K' : CochainComplex (ModuleCat.{u} k) ℕ} {f : K ⟶ L} {f' : K' ⟶ L'} (ρ : M ⟶ M')
  (μK : LeibnizPairing M K K')

theorem P2M_GroundTheory_ProfCoh_LeibnizPairing_coconeRight__apply_e10b35e96961 {r s n : ℕ} (h : r + s = n) (x : M.X r) (y : K.X s)
    (c : shiftNegOneX L s) :
    coconeRightμ μR ρ μK (f := f) (f' := f') h x ((y, c) : K.X s × shiftNegOneX L s) =
      ((μK.μ h x y, (-1 : k) ^ r • μR.shiftRight r s n h ((ρ.f r).hom x) c) :
        K'.X n × shiftNegOneX L' n) := by sorry

alias «GroundTheory».«ProfCoh».«LeibnizPairing».«coconeRightμ_apply» := P2M_GroundTheory_ProfCoh_LeibnizPairing_coconeRight__apply_e10b35e96961
