-- Prove2me | Theorems.hex_15.hex_f7.Thm_GlobalTheory_GroupLikeDerivation_dvd_mul_of_groupLike
-- name    : GlobalTheory.GroupLikeDerivation.dvd_mul_of_groupLike
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:51:54.81354+00:00
-- url     : https://prove2.me/theorems/15f721dd-3cc8-5a17-b4b8-22f28b679bc9
-- title:
--   Group Like Derivation: dvd mul of group Like
-- statement:
--   The Group Like Derivation construction uses the dvd mul of group Like property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DerivationDivisibleOfCocomm.lean#L213-L255
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DerivationDivisibleOfCocomm.lean#L213-L255

import Mathlib
import Definitions.hex_65.hex_54.Def_Formalism_SharpRestriction_Divisibility_AbelianOpenPart_IsOpenPart
import Definitions.hex_b8.hex_16.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_MemPrimitiveTensorsIffIsPrimitiveElem
import Definitions.hex_6f.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsIntegralOfDivisibleCharactersStatement
import Definitions.hex_83.hex_70.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormSmulLeOneOfPrimitiveBoundedPowersStatement
import Definitions.hex_af.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DerivationDivisibleOfCocomm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.DIV.Cons (intO)
open TensorProduct Coalgebra WithConv
open GlobalTheory GlobalTheory.GroupLikeDerivation

theorem GlobalTheory.GroupLikeDerivation.dvd_mul_of_groupLike (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C]
    [IsAlgClosed C] [CharZero C] (p : ℕ) [Fact p.Prime] (hp : ‖(p : C)‖ = (p : ℝ)⁻¹)
    (A : Type) [CommRing A] [Bialgebra ↥(intO C) A] [Coalgebra.IsCocomm ↥(intO C) A]
    [Module.Finite ↥(intO C) A] [Module.Free ↥(intO C) A] (q : ↥(intO C)) (hq : q ≠ 0)
    (D : A →ₗ[↥(intO C)] ↥(intO C))
    (hD : ∀ a b : A, q ∣ D (a * b) - Coalgebra.counit (R := ↥(intO C)) a * D b -
      Coalgebra.counit (R := ↥(intO C)) b * D a)
    (hu : ∀ u : A, IsGroupLikeElem ↥(intO C) u → q ∣ D u)
    (c : ↥(intO C)) (hc : ‖(c : C)‖ ≤ (p : ℝ) ^ (-(1 / ((p : ℝ) - 1)))) (a : A) :
    q ∣ c * D a := by sorry
