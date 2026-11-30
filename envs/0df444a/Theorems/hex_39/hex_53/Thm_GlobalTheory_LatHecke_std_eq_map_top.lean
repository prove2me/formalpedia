-- Prove2me | Theorems.hex_39.hex_53.Thm_GlobalTheory_LatHecke_std_eq_map_top
-- name    : GlobalTheory.LatHecke.std_eq_map_top
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:22:40.365103+00:00
-- url     : https://prove2.me/theorems/3953e7ab-8ef0-57b1-b9ef-c0ddb91df94e
-- title:
--   Lat Hecke: std eq map top
-- statement:
--   The Lat Hecke construction uses the std eq map top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/RelIndexGlMapStandardLatticeOfIntegral.lean#L21-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/RelIndexGlMapStandardLatticeOfIntegral.lean#L21-L29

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

theorem GlobalTheory.LatHecke.std_eq_map_top (O K : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K]
    [Algebra O K] [IsFractionRing O K] (r : ℕ) :
    (std O K r).1 = (⊤ : Submodule O (Fin r → O)).map (coordIncl O K r) := by sorry
