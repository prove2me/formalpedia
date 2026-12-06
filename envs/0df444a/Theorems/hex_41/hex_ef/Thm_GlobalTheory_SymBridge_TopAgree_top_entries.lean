-- Prove2me | Theorems.hex_41.hex_ef.Thm_GlobalTheory_SymBridge_TopAgree_top_entries
-- name    : GlobalTheory.SymBridge.TopAgree.top_entries
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:21:16.295518+00:00
-- url     : https://prove2.me/theorems/41efeae8-870e-58b1-a30b-7f358149e21d
-- title:
--   Top Agree: top entries
-- statement:
--   The Top Agree construction uses the top entries property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LastStepTestFunctionsAgreeRationalPoints.lean#L26-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LastStepTestFunctionsAgreeRationalPoints.lean#L26-L53

import Mathlib
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PhiTopAgree
import Definitions.hex_82.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ZPosIxSuccInl
import Definitions.hex_f9.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IteratedDepthOneLevelCharacterClosedFormStatement
import Definitions.hex_91.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ResiduesOfCompletionAtPrimeWithUniformizerStatement
import Definitions.hex_23.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymmetricLevelChainPatternIteratedStatement
import Definitions.hex_c5.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemIntegralGLIffIsUnitDetAtPrimeStatement
import Definitions.hex_80.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymChainPatternIffPlaceConditionsStatement
import Definitions.hex_b5.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymmetricLevelCharacterAtRationalPointStatement
import Definitions.hex_f3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastStepTestFunctionsAgreeRationalPoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
noncomputable section
open GlobalTheory GlobalTheory.SymBridge GlobalTheory.SymBridge.TopAgree
variable {E K k : Type} [Field E] [NumberField E] [StarRing E] [Field K] [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.SymBridge.TopAgree.top_entries (q : ℕ) (ι : E →+* k) {s κ : ℕ} (S : SymData k s κ) (τ n' n : ℕ)
    (e' : XIx (Fin κ) (Fin τ) (s + 1) ⊕ Fin 0 ≃ Fin (n' + 0)) (e : Ix (Fin κ ⊕ Fin (s + 1)) (Fin τ) (s + 2) ≃ Fin (n + 0))
    (he' : IsOrd (yPos xPos n') e') (he : IsOrd zPos e) (x : (Fin (n' + 0) → E) →ₗ[E] (Fin (n + 0) → E)) :
    (S.T (Fin τ)).PhiTop (toLoc ι e e' x) = S.P.iterPhi (Fin τ) S.μ S.tame (s + 1)
      (Matrix.of fun a b => ι (LocE.entB q κ 0 n' 0 n (fun i => i + 1) (fun i => i + 1) x (zPos a) (zPos b))) := by sorry
