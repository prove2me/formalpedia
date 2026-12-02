-- Prove2me | Theorems.hex_44.hex_30.Thm_P2M_GroundTheory_ProfCoh_LeibnizPairing_pi___apply_394584e695b1
-- name    : P2M_GroundTheory_ProfCoh_LeibnizPairing_pi___apply_394584e695b1
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T09:39:51.911537+00:00
-- url     : https://prove2.me/theorems/4430e1e6-3ee5-531d-8035-f4df29529f0f
-- title:
--   P2 M Ground Theory Prof Coh Leibniz Pairing pi   apply 394584e695b1: P2 M Ground Theory Prof Coh Leibniz Pairing pi   apply 394584e695b1
-- statement:
--   The P2 M Ground Theory Prof Coh Leibniz Pairing pi   apply 394584e695b1 construction uses the P2 M Ground Theory Prof Coh Leibniz Pairing pi   apply 394584e695b1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CompactSupportCohomology/CupLeibniz.lean#L87-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CompactSupportCohomology/CupLeibniz.lean#L87-L89

import Mathlib
import Definitions.hex_c5.hex_7a.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_Pairing
import Definitions.hex_04.hex_1f.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_HomologyMapPiLiftPiHomologyIsoHom
import Definitions.hex_28.hex_70.Def_GroundTheory_ProfiniteCohomology_CupProducts_Pairing
import Definitions.hex_de.hex_e1.Def_GroundTheory_ProfiniteCohomology_CupProducts_Functoriality
import Definitions.hex_4b.hex_fd.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_CupLeibniz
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
open CategoryTheory Limits MonoidalCategory groupCohomology GroundTheory.GroupCoh
universe u
open GroundTheory.ProfCoh.LeibnizPairing
variable {k : Type u} [CommRing k] {ι : Type u} {K N P : ι → CochainComplex (ModuleCat.{u} k) ℕ}
  (μs : ∀ v, LeibnizPairing (K v) (N v) (P v))

theorem P2M_GroundTheory_ProfCoh_LeibnizPairing_pi___apply_394584e695b1 {r s n : ℕ} (h : r + s = n) (x : (piComplex K).X r) (y : (piComplex N).X s)
    (v : ι) : (pi μs).μ h x y v = (μs v).μ h (x v) (y v) := by sorry

alias «GroundTheory».«ProfCoh».«LeibnizPairing».«pi_μ_apply» := P2M_GroundTheory_ProfCoh_LeibnizPairing_pi___apply_394584e695b1
