-- Prove2me | Theorems.hex_33.hex_53.Thm_GlobalTheory_LemY_map_mulVec_witt
-- name    : GlobalTheory.LemY.map_mulVec_witt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:31:38.220202+00:00
-- url     : https://prove2.me/theorems/33534556-76ce-4735-a2b3-f29e847ba5d5
-- title:
--   Lem Y: map mul Vec witt
-- statement:
--   The Lem Y construction uses the map mul Vec witt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapFrobeniusCharP.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapFrobeniusCharP.lean#L14-L17

import Mathlib
import Definitions.hex_0f.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IotaScalarOne
import Definitions.hex_8e.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArtinSchreierSystemIntegralStatement
import Definitions.hex_30.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapFrobeniusCharP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory GlobalTheory.LemY

theorem GlobalTheory.LemY.map_mulVec_witt (p : ℕ) [Fact p.Prime] {S K : Type} [CommRing S] [CommRing K] (f : S →+* K) (d : ℕ)
    (U : Matrix (Fin d) (Fin d) (WittVector p S)) (B : Fin d → WittVector p S) (i : Fin d) :
    WittVector.map f ((U *ᵥ B) i) = (U.map (WittVector.map f) *ᵥ (fun j => WittVector.map f (B j))) i := by sorry
