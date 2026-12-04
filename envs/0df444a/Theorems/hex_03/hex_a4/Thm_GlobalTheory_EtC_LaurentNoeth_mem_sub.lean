-- Prove2me | Theorems.hex_03.hex_a4.Thm_GlobalTheory_EtC_LaurentNoeth_mem_sub
-- name    : GlobalTheory.EtC.LaurentNoeth.mem_sub
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:27:43.30421+00:00
-- url     : https://prove2.me/theorems/03a4d508-16ad-5ffa-b703-ed5134d57943
-- title:
--   Laurent Noeth: mem sub
-- statement:
--   The Laurent Noeth construction uses the mem sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LaurentCohomologyVanishingOfNoetherianHenselian.lean#L67-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LaurentCohomologyVanishingOfNoetherianHenselian.lean#L67-L68

import Mathlib
import Definitions.hex_39.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentVarUnit
import Definitions.hex_62.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyTwistedFilteredColimitContinuityStatement
import Definitions.hex_bc.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNoetherianShFactorStatement
import Definitions.hex_81.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentCohomologyVanishingOfNoetherianHenselian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.LaurentNoeth
attribute [local instance] Classical.propDecidable
variable {A : Type} [CommRing A]

theorem GlobalTheory.EtC.LaurentNoeth.mem_sub (u : A) (s : Finset A) {a : A} (ha : a ∈ insert u s) : a ∈ sub u s := by sorry
