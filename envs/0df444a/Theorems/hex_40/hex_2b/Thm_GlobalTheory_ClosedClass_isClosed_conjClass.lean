-- Prove2me | Theorems.hex_40.hex_2b.Thm_GlobalTheory_ClosedClass_isClosed_conjClass
-- name    : GlobalTheory.ClosedClass.isClosed_conjClass
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:53:50.796142+00:00
-- url     : https://prove2.me/theorems/402b5a91-4a0b-5ec1-b8bf-63f76bb54151
-- title:
--   Closed Class: is Closed conj Class
-- statement:
--   The Closed Class construction uses the is Closed conj Class property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalConjugacyClassClosed.lean#L173-L229
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalConjugacyClassClosed.lean#L173-L229

import Mathlib
import Definitions.hex_c6.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvMemIntV
import Definitions.hex_11.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinpolyEqOfAevalOfLinearIndependent
import Definitions.hex_0c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaDistributionHeisenbergInvariant
import Definitions.hex_32.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorRatAlgebraDecompFactorwise
import Definitions.hex_65.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalConjugacyClassClosed
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open scoped TensorProduct
open GlobalTheory GlobalTheory.ClosedClass
variable (S F B : Type) [Field S] [Algebra ℚ S] [Field F] [Algebra ℚ F] [FiniteDimensional ℚ F] [Ring B]
  [Algebra F B] [Algebra ℚ B] [IsScalarTower ℚ F B] [FiniteDimensional F B]

theorem GlobalTheory.ClosedClass.isClosed_conjClass [TopologicalSpace S] [IsTopologicalRing S] [T2Space S] [Algebra.IsCentral F B]
    [IsSimpleRing B] (n : ℕ) (hn : Module.finrank F B = n ^ 2) (x₀ : B) (hsep : (minpoly F x₀).Separable)
    (hdeg : (minpoly F x₀).natDegree = n) (e : (S ⊗[ℚ] B)ˣ) (he : (e : S ⊗[ℚ] B) = (1 : S) ⊗ₜ[ℚ] x₀) :
    letI : TopologicalSpace (S ⊗[ℚ] B) := moduleTopology S (S ⊗[ℚ] B)
    IsClosed {y : (S ⊗[ℚ] B)ˣ | ∃ g : (S ⊗[ℚ] B)ˣ, y = g * e * g⁻¹} := by sorry
