-- Prove2me | Theorems.hex_31.hex_8a.Thm_P2M_GlobalTheory_FieldPair_IsEtTower_eval_Hom_pderiv_eq_zero_193c67b0485c
-- name    : P2M_GlobalTheory_FieldPair_IsEtTower_eval_Hom_pderiv_eq_zero_193c67b0485c
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T14:45:21.336668+00:00
-- url     : https://prove2.me/theorems/318aaec7-5105-5c06-aa47-699b9c6248d9
-- title:
--   P2 M Global Theory Field Pair Is Et Tower eval Hom pderiv eq zero 193c67b0485c: P2 M Global Theory Field Pair Is Et Tower eval Hom pderiv eq zero 193c67b0485c
-- statement:
--   The P2 M Global Theory Field Pair Is Et Tower eval Hom pderiv eq zero 193c67b0485c construction uses the P2 M Global Theory Field Pair Is Et Tower eval Hom pderiv eq zero 193c67b0485c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFreeGenTopFormEtaleTowerTranscendenceBasis.lean#L22-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFreeGenTopFormEtaleTowerTranscendenceBasis.lean#L22-L44

import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_ac.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrPlaceTopFormOrdersApi
import Definitions.hex_b1.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvPolynomialIdealEqBotOfPderivStableNoConstantsStatement
import Definitions.hex_06.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraicIndependentEtaleTowerCoordinatesStatement
import Definitions.hex_9f.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAlgebraicOverMvPolynomialRangeEtaleTowerStatement
import Definitions.hex_61.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAlgebraicMvPolynomialEvalAdjoinEtaleTowerCoordStatement
import Definitions.hex_af.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAlgebraicOfSubringIsAlgebraicStatement
import Definitions.hex_b0.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFreeGenTopFormEtaleTowerTranscendenceBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy GlobalTheory.FieldPair
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FieldPair

theorem P2M_GlobalTheory_FieldPair_IsEtTower_eval_Hom_pderiv_eq_zero_193c67b0485c {K L : Type} [Field K] [Field L] {cK : ℂ →+* K} {cL : ℂ →+* L} {r : ℕ}
    {R : Subring K} {T : Subring L} {ι : R →+* T} {ψ : T →+* R} {τ : Fin r → T}
    (h : IsEtTower cK R cL T ι ψ τ) (P : MvPolynomial (Fin r) R) (i : Fin r)
    (hP : MvPolynomial.eval₂Hom ι τ P = 0) :
    MvPolynomial.eval₂Hom ι τ (MvPolynomial.pderiv i P) = 0 := by sorry

alias «GlobalTheory».«FieldPair».«IsEtTower».«eval₂Hom_pderiv_eq_zero» := P2M_GlobalTheory_FieldPair_IsEtTower_eval_Hom_pderiv_eq_zero_193c67b0485c
