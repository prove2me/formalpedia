-- Prove2me | Theorems.hex_26.hex_19.Thm_P2M_GroundTheory_ProfCoh_LeibnizPairing_prod___apply_c7303fdd81f8
-- name    : P2M_GroundTheory_ProfCoh_LeibnizPairing_prod___apply_c7303fdd81f8
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:34:03.294442+00:00
-- url     : https://prove2.me/theorems/26193aac-5b85-503a-b22a-3ad2b0089425
-- title:
--   P2 M Ground Theory Prof Coh Leibniz Pairing prod   apply c7303fdd81f8: P2 M Ground Theory Prof Coh Leibniz Pairing prod   apply c7303fdd81f8
-- statement:
--   The P2 M Ground Theory Prof Coh Leibniz Pairing prod   apply c7303fdd81f8 construction uses the P2 M Ground Theory Prof Coh Leibniz Pairing prod   apply c7303fdd81f8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RealPlaces/ConeHomotopy.lean#L33-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RealPlaces/ConeHomotopy.lean#L33-L36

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
variable {M₁ M₂ N₁ N₂ P₁ P₂ N : CochainComplex (ModuleCat.{u} k) ℕ}

theorem P2M_GroundTheory_ProfCoh_LeibnizPairing_prod___apply_c7303fdd81f8 (μ₁ : LeibnizPairing M₁ N₁ P₁) (μ₂ : LeibnizPairing M₂ N₂ P₂) {r s n : ℕ}
    (h : r + s = n) (x : (prodComplex M₁ M₂).X r) (y : (prodComplex N₁ N₂).X s) :
    (prod μ₁ μ₂).μ h x y = ((μ₁.μ h x.1 y.1, μ₂.μ h x.2 y.2) : P₁.X n × P₂.X n) := by sorry

alias «GroundTheory».«ProfCoh».«LeibnizPairing».«prod_μ_apply» := P2M_GroundTheory_ProfCoh_LeibnizPairing_prod___apply_c7303fdd81f8
