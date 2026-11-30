-- Prove2me | Theorems.hex_29.hex_f0.Thm_UpperTheory_V_AlgebraTools_regular_polynomial_localization
-- name    : UpperTheory.V.AlgebraTools.regular_polynomial_localization
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T02:28:42.046842+00:00
-- url     : https://prove2.me/theorems/29f0d763-8a85-4ba6-990e-f3832b7f4590
-- title:
--   Algebra Tools: regular polynomial localization
-- statement:
--   The Algebra Tools construction uses the regular polynomial localization property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/CaPolyReg.lean#L33-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/CaPolyReg.lean#L33-L64

import Mathlib
import Definitions.hex_39.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CotInd
import Definitions.hex_f7.hex_de.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaFlatReg
import Definitions.hex_bc.hex_b7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaPolyReg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing UpperTheory.V.AlgebraTools

theorem UpperTheory.V.AlgebraTools.regular_polynomial_localization :
    ∀ (A : Type) [CommRing A] [IsRegularLocalRing A] (σ : Type) [Finite σ] (Q : Ideal (MvPolynomial σ A)) [Q.IsPrime],
      (maximalIdeal A).map (MvPolynomial.C : A →+* MvPolynomial σ A) ≤ Q →
      IsRegularLocalRing (Localization.AtPrime Q) ∧ ∀ (κ : Type) [Fintype κ] (x : κ → A), CotInd A x →
        CotInd (Localization.AtPrime Q) (fun k => algebraMap (MvPolynomial σ A) _ (MvPolynomial.C (x k))) := by sorry
