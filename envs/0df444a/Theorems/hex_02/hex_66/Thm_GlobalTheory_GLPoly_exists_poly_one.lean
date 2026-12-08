-- Prove2me | Theorems.hex_02.hex_66.Thm_GlobalTheory_GLPoly_exists_poly_one
-- name    : GlobalTheory.GLPoly.exists_poly_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T03:10:59.362927+00:00
-- url     : https://prove2.me/theorems/02661d08-e289-5e40-b517-e986a8e0f65a
-- title:
--   GLPoly: exists poly one
-- statement:
--   The GLPoly construction uses the exists poly one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLaplacianPolynomialKillsHarishChandraFinit.lean#L52-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLaplacianPolynomialKillsHarishChandraFinit.lean#L52-L85

import Mathlib
import Definitions.hex_cc.hex_e1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlRes
import Definitions.hex_14.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsExpLieAlgebraComplexUnits
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemWeakIn
import Definitions.hex_36.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasKOp
import Definitions.hex_f7.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasimirGlFactorEmbeddingMemCapelliAlgebra
import Definitions.hex_ad.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeftInvariantLaplacianEqCasimirDecomposition
import Definitions.hex_7b.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolyAnnihilatesCommutingLinearCombination
import Definitions.hex_24.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolyMaximalCompactCasimirKillsKTypeStatement
import Definitions.hex_ff.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemZalgCommuteLieAction
import Definitions.hex_62.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLaplacianPolynomialKillsHarishChandraFinit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.HCA GroundTheory.Automorphic GlobalTheory.HCAlpha
open scoped ContDiff
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.GLPoly
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
variable (E a)

theorem GlobalTheory.GLPoly.exists_poly_one (W : Submodule ℂ (Kinf E a → ℂ)) (hW : FiniteDimensional ℂ W)
    (χ : Module.End ℂ (Sm E a) → ℂ) (N : ℕ) :
    ∃ p : Polynomial ℂ, p ≠ 0 ∧ ∀ φ : Sm E a,
      (∀ g : GA E a, (fun k : Kinf E a => (cptRep E a k φ).1 g) ∈ W) → GlobalTheory.HCF.CentralNilGL χ N φ →
        Polynomial.aeval (lapOp E a) p φ = 0 := by sorry
