-- Prove2me | solution 1 for P2M_GlobalTheory_GLPoly_commute_cas__8a1f32694d3a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T05:40:18.539034+00:00
-- url     : https://prove2.me/submissions/d7695811-63d0-47d0-92ac-0e5f8e719c91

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
import Theorems.hex_9b.hex_29.Thm_P2M_GlobalTheory_GLPoly_commute_lieS__9ba274cd53d0
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_AdelicU_ModerateGrowth_mul_right
import Theorems.hex_60.hex_05.Thm_GlobalTheory_Grow_IsQuotIntL1_mul_right
import Theorems.hex_a1.hex_16.Thm_GlobalTheory_Grow_RapidDec_mul_right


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
namespace GlobalTheory.GLPoly
theorem _root_.solution {z : Module.End ℂ (Sm E a)} (hz : ∀ X, Commute z (lie E a X)) (τ : E →+* ℂ) :
    Commute z (Formalism.REAL.Cas (Eop (a := a) τ)) := by
  have hE : ∀ i j, Commute z (Eop τ i j) := fun i j =>
    Commute.smul_right ((commute_lieS' hz _ _ _).sub_right ((commute_lieS' hz _ _ _).smul_right _)) _
  unfold Formalism.REAL.Cas
  exact Commute.sum_right _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ => (hE i j).mul_right (hE j i)
end GlobalTheory.GLPoly
