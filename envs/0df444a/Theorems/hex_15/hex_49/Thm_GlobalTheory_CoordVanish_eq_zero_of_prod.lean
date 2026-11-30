-- Prove2me | Theorems.hex_15.hex_49.Thm_GlobalTheory_CoordVanish_eq_zero_of_prod
-- name    : GlobalTheory.CoordVanish.eq_zero_of_prod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:32:15.533234+00:00
-- url     : https://prove2.me/theorems/15495cb5-3be3-5722-80fa-c7a502202862
-- title:
--   Coord Vanish: eq zero of prod
-- statement:
--   The Coord Vanish construction uses the eq zero of prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfTvalInvertible.lean#L44-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfTvalInvertible.lean#L44-L91

import Definitions.hex_f3.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdelicOne
import Definitions.hex_07.hex_07.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_StatementG
import Definitions.hex_be.hex_bc.Def_Formalism_PolynomialDimension_WeylDim
import Definitions.hex_21.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfTvalInvertible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.DualWeyl GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.DefPt MvPolynomial
open scoped Matrix
open GlobalTheory GlobalTheory.CoordVanish

theorem GlobalTheory.CoordVanish.eq_zero_of_prod {T : Type} [Fintype T] [DecidableEq T] {ι : T → Type} [∀ t, Fintype (ι t)]
    {A : T → Type} {K : Type} [Field K] (g : ∀ t, ι t → A t → K) (a0 : ∀ t, A t)
    (H : ∀ t (c : ι t → K), (∀ b : A t, ∑ i, c i * g t i b = 0) → c = 0)
    (x : (∀ t, ι t) → K) (hx : ∀ a : ∀ t, A t, ∑ I, x I * ∏ t, g t (I t) (a t) = 0) : x = 0 := by sorry
