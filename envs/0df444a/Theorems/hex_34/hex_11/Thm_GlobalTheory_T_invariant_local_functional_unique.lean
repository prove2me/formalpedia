-- Prove2me | Theorems.hex_34.hex_11.Thm_GlobalTheory_T_invariant_local_functional_unique
-- name    : GlobalTheory.T.invariant_local_functional_unique
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T11:17:39.527483+00:00
-- url     : https://prove2.me/theorems/3411201f-8146-5f42-a000-f9ee869183a9
-- title:
--   T: invariant local functional unique
-- statement:
--   The T construction uses the invariant local functional unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantLocalFunctionalUniqueStatement.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantLocalFunctionalUniqueStatement.lean#L19-L20

import Mathlib
import Definitions.hex_33.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantLocalFunctionalUnique
import Mathlib
import Definitions.hex_96.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogAbsEEqZero
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_b2.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSpaceStatement
import Definitions.hex_cf.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatLocalApproximationStatement
import Definitions.hex_1a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterAtUniformizerNotRootOfUnityStatement
import Definitions.hex_7a.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalThetaGoodPlaceLatticeStatement
import Definitions.hex_64.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairThetaLatticeSum
import Definitions.hex_19.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearBarFunctionalGoodPlace
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
import Definitions.hex_03.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantLocalFunctionalUniqueStatement
import Theorems.hex_b2.hex_db.Thm_GlobalTheory_Core_Rk_MITower_ker
import Theorems.hex_9f.hex_8f.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_ker

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.invariant_local_functional_unique : GlobalTheory.FunPr.Hypotheses₂ → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), IsTriple B G X om om' → ∀ v, X.Good v → ∀ t : E →ₐ[F] Fv F v, ∀ l : ((Fin a' × Fin (a + a') → Fv F v) → ℂ) →ₗ[ℂ] ℂ, (∀ g ∈ UAt σ G.V' (evFin F v), ∀ φ ∈ G.M'.SoLoc B.ψ t, ∀ φ₁ ∈ G.M'.SoLoc B.ψ t, Acts (evFin F v) (om' (g, 1)) φ φ₁ → l φ₁ = l φ) → ∃ l' : ((Fin a' × Fin (a + a') → Fv F v) → ℂ) →ₗ[ℂ] ℂ, augAt om' v ≤ LinearMap.ker l' ∧ ∀ φ ∈ G.M'.SoLoc B.ψ t, l' φ = l φ := by sorry
