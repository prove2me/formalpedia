-- Prove2me | Theorems.hex_14.hex_6c.Thm_GlobalTheory_OrbFinAf_eq_of_mapV
-- name    : GlobalTheory.OrbFinAf.eq_of_mapV
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:07:56.36523+00:00
-- url     : https://prove2.me/theorems/146cd590-691e-5736-9ee1-c03c9a3e66e4
-- title:
--   Orb Fin Af: eq of map V
-- statement:
--   The Orb Fin Af construction uses the eq of map V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitaryAdelicPointOfEventuallyIntegralLoca.lean#L37-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitaryAdelicPointOfEventuallyIntegralLoca.lean#L37-L38

import Mathlib
import Definitions.hex_c6.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvMemIntV
import Definitions.hex_83.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryAdelicPointOfEventuallyIntegralLoca
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField IsDedekindDomain GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.OrbFinAf
open scoped TensorProduct Classical RestrictedProduct
open GlobalTheory GlobalTheory.OrbFinAf
variable {p : ℕ} [Fact p.Prime]
variable (G : HTGroup p)

theorem GlobalTheory.OrbFinAf.eq_of_mapV {z z' : AfP p ⊗[ℚ] G.C} (h : ∀ v, mapV G v z = mapV G v z') : z = z' := by sorry
