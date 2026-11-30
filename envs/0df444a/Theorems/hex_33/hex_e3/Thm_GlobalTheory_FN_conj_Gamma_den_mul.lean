-- Prove2me | Theorems.hex_33.hex_e3.Thm_GlobalTheory_FN_conj_Gamma_den_mul
-- name    : GlobalTheory.FN.conj_Gamma_den_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:39:49.234623+00:00
-- url     : https://prove2.me/theorems/33e33557-b18c-4c54-b2c9-4611051aac8e
-- title:
--   FN: conj Gamma den mul
-- statement:
--   The FN construction uses the conj Gamma den mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GlTwoPosRatConjPrincipalCongruence.lean#L18-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GlTwoPosRatConjPrincipalCongruence.lean#L18-L62

import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_72.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemRingOfInR
import Definitions.hex_7b.hex_33.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModQPrin
import Definitions.hex_ee.hex_96.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModJTau
import Definitions.hex_3e.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GlTwoPosRatConjPrincipalCongruence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups ModularForm Manifold BigOperators
open GlobalTheory.QFam GlobalTheory.WpFam GlobalTheory.KZ GlobalTheory.FN
open ReciprocityTheory.ChartRestriction.L1 (DD jT IsMF)
open ModularForm (E₄ E₆)
noncomputable section
open GlobalTheory GlobalTheory.FN
open Matrix CongruenceSubgroup
set_option backward.isDefEq.respectTransparency false

theorem GlobalTheory.FN.conj_Gamma_den_mul (g : GL (Fin 2) ℚ) (M : ℕ) (y : SL(2, ℤ))
    (hy' : y ∈ Gamma ((g.1.den * (g⁻¹).1.den) * M)) :
    ∃ z ∈ Gamma M, ((z : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℚ)) =
      g.1 * ((y : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℚ)) * (g⁻¹).1 := by sorry
