-- Prove2me | Theorems.hex_47.hex_85.Thm_P2M_GroundTheory_ProfCoh_LeibnizPairing_homology_homology__dae187d8c8b7
-- name    : P2M_GroundTheory_ProfCoh_LeibnizPairing_homology_homology__dae187d8c8b7
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:11:56.248746+00:00
-- url     : https://prove2.me/theorems/47851d46-b12d-4aa9-be97-db1fbfaa3737
-- title:
--   P2 M Ground Theory Prof Coh Leibniz Pairing homology homology  dae187d8c8b7: P2 M Ground Theory Prof Coh Leibniz Pairing homology homology  dae187d8c8b7
-- statement:
--   The P2 M Ground Theory Prof Coh Leibniz Pairing homology homology  dae187d8c8b7 construction uses the P2 M Ground Theory Prof Coh Leibniz Pairing homology homology  dae187d8c8b7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CompactSupportCohomology/Pairing.lean#L129-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CompactSupportCohomology/Pairing.lean#L129-L132

import Mathlib
import Definitions.hex_f9.hex_e3.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_HomApplyHomApplyEqOfCompEq
import Definitions.hex_85.hex_b9.Def_GroundTheory_ProfiniteCohomology_FilteredHomology
import Definitions.hex_c5.hex_7a.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_Pairing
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
variable {M N P : CochainComplex (ModuleCat.{u} k) ℕ} (μ : LeibnizPairing M N P)

theorem P2M_GroundTheory_ProfCoh_LeibnizPairing_homology_homology__dae187d8c8b7 {r s n : ℕ} (h : r + s = n) (x : M.cycles r) (y : N.cycles s) :
    μ.homology h ((M.homologyπ r).hom x) ((N.homologyπ s).hom y) =
      (P.homologyπ n).hom (μ.cycles h x y) := by sorry

alias «GroundTheory».«ProfCoh».«LeibnizPairing».«homology_homologyπ» := P2M_GroundTheory_ProfCoh_LeibnizPairing_homology_homology__dae187d8c8b7
