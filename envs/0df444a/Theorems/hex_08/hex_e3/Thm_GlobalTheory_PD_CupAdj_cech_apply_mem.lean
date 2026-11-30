-- Prove2me | Theorems.hex_08.hex_e3.Thm_GlobalTheory_PD_CupAdj_cech_apply_mem
-- name    : GlobalTheory.PD.CupAdj.cech_apply_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:48:50.480132+00:00
-- url     : https://prove2.me/theorems/08e391f3-a3b9-58bf-ac3c-70fd537d2c3e
-- title:
--   Cup Adj: cech apply mem
-- statement:
--   The Cup Adj construction uses the cech apply mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CechDifferentialAdjointCupProductPairing.lean#L11-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CechDifferentialAdjointCupProductPairing.lean#L11-L13

import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_ae.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechDifferentialAdjointCupProductPairing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
set_option autoImplicit false
open GlobalTheory GlobalTheory.PD GlobalTheory.PD.CupAdj
variable {k : Type} [Field k] {E : Type} [AddCommGroup E] [Module k E] {ι : Type} [LinearOrder ι]

theorem GlobalTheory.PD.CupAdj.cech_apply_mem {F : Finset ι → Submodule k E} {n : ℤ} {a : Finset ι → E} (ha : a ∈ cechC F n)
    (s : Finset ι) : a s ∈ (if s.Nonempty ∧ (s.card : ℤ) = n + 1 then F s else ⊥) := by sorry
