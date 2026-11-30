-- Prove2me | Theorems.hex_35.hex_b6.Thm_GlobalTheory_LatHecke_coordIncl_injective
-- name    : GlobalTheory.LatHecke.coordIncl_injective
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:26:02.064406+00:00
-- url     : https://prove2.me/theorems/35b6ba20-31e3-54c8-baaf-714205c92367
-- title:
--   Lat Hecke: coord Incl injective
-- statement:
--   The Lat Hecke construction uses the coord Incl injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/RelIndexGlMapStandardLatticeOfIntegral.lean#L15-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/RelIndexGlMapStandardLatticeOfIntegral.lean#L15-L19

import Mathlib
import Definitions.hex_51.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EsymmInvMulEsymmCard
import Definitions.hex_8a.hex_82.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RelIndexGlMapStandardLatticeOfIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LatHecke GlobalTheory.SatakeInv
noncomputable section
open GlobalTheory GlobalTheory.LatHecke

theorem GlobalTheory.LatHecke.coordIncl_injective {O K : Type} [CommRing O] [IsDomain O] [Field K] [Algebra O K]
    [IsFractionRing O K] {r : ℕ} : Function.Injective (coordIncl O K r) := by sorry
