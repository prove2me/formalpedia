-- Prove2me | Theorems.hex_3c.hex_2f.Thm_P2M_GlobalTheory_AltPrim_alt_monomial_eq_zero__059386a730b8
-- name    : P2M_GlobalTheory_AltPrim_alt_monomial_eq_zero__059386a730b8
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T08:15:33.789806+00:00
-- url     : https://prove2.me/theorems/3c2f6529-6686-5cba-8a3f-38ff75adf5af
-- title:
--   P2 M Global Theory Alt Prim alt monomial eq zero  059386a730b8: P2 M Global Theory Alt Prim alt monomial eq zero  059386a730b8
-- statement:
--   The P2 M Global Theory Alt Prim alt monomial eq zero  059386a730b8 construction uses the P2 M Global Theory Alt Prim alt monomial eq zero  059386a730b8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlternatingPderivDifference.lean#L14-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlternatingPderivDifference.lean#L14-L32

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_16.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OddHarmZero
import Definitions.hex_37.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RenameSwapOfEqualPartialsStatement
import Definitions.hex_ed.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MonomialPderivDifferencePrimitiveExistsStatement
import Definitions.hex_8e.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingPderivDifference
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_ac.hex_27.Thm_GlobalTheory_Chow_IsBlockHomogeneous_rename

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CovTest GlobalTheory.ArInt GlobalTheory.BlockPoint
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AltPrim

theorem P2M_GlobalTheory_AltPrim_alt_monomial_eq_zero__059386a730b8 {n : ℕ} (ψ : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ)
    (hψ : ∀ (σ : Equiv.Perm (Fin n)) (P : MvPolynomial (Fin n) ℝ),
      ψ (MvPolynomial.rename σ P) = ((Equiv.Perm.sign σ : ℤ) : ℝ) * ψ P)
    (α : Fin n →₀ ℕ) (c : ℝ) {i j : Fin n} (hij : i ≠ j) (he : α i = α j) :
    ψ (monomial α c) = 0 := by sorry

alias «GlobalTheory».«AltPrim».«alt_monomial_eq_zero'» := P2M_GlobalTheory_AltPrim_alt_monomial_eq_zero__059386a730b8
