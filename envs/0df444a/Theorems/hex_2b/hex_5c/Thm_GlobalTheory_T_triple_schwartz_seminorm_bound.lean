-- Prove2me | Theorems.hex_2b.hex_5c.Thm_GlobalTheory_T_triple_schwartz_seminorm_bound
-- name    : GlobalTheory.T.triple_schwartz_seminorm_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:06:48.822018+00:00
-- url     : https://prove2.me/theorems/2b5c80d5-9afd-5373-bd19-836a510720c4
-- title:
--   T: triple schwartz seminorm bound
-- statement:
--   The T construction uses the triple schwartz seminorm bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TripleSchwartzSeminormBoundStatement.lean#L16-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TripleSchwartzSeminormBoundStatement.lean#L16-L22

import Mathlib
import Definitions.hex_4d.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleSchwartzSeminormBound
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_a2.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFinsetOfEventually
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralFintypeProdEqProd
import Definitions.hex_ec.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdemSmulUnitary
import Definitions.hex_69.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DOpMemDStep
import Definitions.hex_2b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleSchwartzSeminormBoundStatement
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.ConeEuler
open GlobalTheory.Doubling (absE absEv unitFin ideleAt)
open Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.triple_schwartz_seminorm_bound : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), GlobalTheory.FunPr.Hypotheses₂ →
    ∀ (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), IsTriple B G X om om' →
    ∀ K : Subgroup (UA σ G.V.J), IsStab B K → ∀ s : Finset (ℕ × ℕ), ∃ (s' : Finset (ℕ × ℕ)) (C : ℝ), ∀ k ∈ KAt K (evI F),
      ∀ f : SInf F (Fin a × Fin (a + a')),
        (s.sup (schwartzSeminormFamily ℂ (Fin a × Fin (a + a') → mixedEmbedding.mixedSpace F) ℂ)) (locOpInf (om (k, 1)) f) ≤
          C * (s'.sup (schwartzSeminormFamily ℂ (Fin a × Fin (a + a') → mixedEmbedding.mixedSpace F) ℂ)) f := by sorry
