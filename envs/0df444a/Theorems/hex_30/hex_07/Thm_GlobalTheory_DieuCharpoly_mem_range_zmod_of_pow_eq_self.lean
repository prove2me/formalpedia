-- Prove2me | Theorems.hex_30.hex_07.Thm_GlobalTheory_DieuCharpoly_mem_range_zmod_of_pow_eq_self
-- name    : GlobalTheory.DieuCharpoly.mem_range_zmod_of_pow_eq_self
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T02:17:35.31989+00:00
-- url     : https://prove2.me/theorems/3007dacd-e2b6-5180-a658-6eea7ba03214
-- title:
--   Dieu Charpoly: mem range zmod of pow eq self
-- statement:
--   The Dieu Charpoly construction uses the mem range zmod of pow eq self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPadicIntCharpolyCommuteFrobeniusSemilinear.lean#L11-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPadicIntCharpolyCommuteFrobeniusSemilinear.lean#L11-L27

import Mathlib
import Definitions.hex_37.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RedSurjective
import Definitions.hex_89.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerEqRangeOfRangeEqKer
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_cf.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPadicIntCharpolyCommuteFrobeniusSemilinear
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Dieu
open GlobalTheory GlobalTheory.DieuCharpoly
open Polynomial

theorem GlobalTheory.DieuCharpoly.mem_range_zmod_of_pow_eq_self (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [CharP k p]
    (c : k) (hc : c ^ p = c) : c ∈ Set.range ((ZMod.castHom (dvd_refl p) k)) := by sorry
