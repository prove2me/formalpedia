-- Prove2me | Theorems.hex_29.hex_89.Thm_GlobalTheory_T_heckeComparisonUnitAtFrobenius_eq_delta
-- name    : GlobalTheory.T.heckeComparisonUnitAtFrobenius_eq_delta
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:28:30.27622+00:00
-- url     : https://prove2.me/theorems/298969f3-3c52-5c15-a380-ff0826d6a5c8
-- title:
--   T: hecke Comparison Unit At Frobenius eq delta
-- statement:
--   The T construction uses the hecke Comparison Unit At Frobenius eq delta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeckeComparisonUnitAtFrobeniusEqDeltaStatement.lean#L7-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeckeComparisonUnitAtFrobeniusEqDeltaStatement.lean#L7-L11

import Mathlib
import Definitions.hex_8b.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeComparisonUnitAtFrobeniusEqDelta
import Definitions.hex_92.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExponentAndTwistData
import Definitions.hex_84.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeComparisonUnitAtFrobeniusEqDeltaStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_80.hex_9d.Thm_Formalism_L2_Host_NGalChrTied_delta
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.heckeComparisonUnitAtFrobenius_eq_delta : ∀ (D : D7) (T : TwR D.LL0 D.nd) (i : T.Tw) (b : Bool) (P : PlE D.host), P ∉ T.S0 i →
    ∀ σ : Formalism.ConjugateSelfDual.G D.host.E D.nd.Om, IsFrob (F := D.host.E) (D.nd.plOm.1 P) (normV P) σ →
    cHkT D T i b P = Units.map (algebraMap (T.O0 i) (T.O i)).toMonoidHom
      (if b then T.delta i σ else (T.delta i σ)⁻¹) := by sorry
