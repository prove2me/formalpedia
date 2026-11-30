-- Prove2me | Theorems.hex_19.hex_c0.Thm_GlobalTheory_ConstHT_exists_eq_apply_of_algHom
-- name    : GlobalTheory.ConstHT.exists_eq_apply_of_algHom
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:24:30.975418+00:00
-- url     : https://prove2.me/theorems/19c02146-8a2d-50b2-88a4-feca5fa5a794
-- title:
--   Const HT: exists eq apply of alg Hom
-- statement:
--   The Const HT construction uses the exists eq apply of alg Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantPDivGroupOmegaTrivialHodgeTateBasis.lean#L18-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantPDivGroupOmegaTrivialHodgeTateBasis.lean#L18-L41

import Mathlib
import Definitions.hex_fd.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GhostFrobenius
import Definitions.hex_dd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvEqOneOfForallPairing
import Definitions.hex_a3.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantPDivGroupOmegaTrivialHodgeTateBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup Coalgebra Bialgebra WithConv
open GlobalTheory GlobalTheory.ConstHT

theorem GlobalTheory.ConstHT.exists_eq_apply_of_algHom {O : Type} [CommRing O] [IsDomain O] {N : ℕ}
    (f : (Fin N → O) →ₐ[O] O) : ∃ k, ∀ v, f v = v k := by sorry
