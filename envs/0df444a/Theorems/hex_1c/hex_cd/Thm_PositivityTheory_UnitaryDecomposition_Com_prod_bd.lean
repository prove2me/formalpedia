-- Prove2me | Theorems.hex_1c.hex_cd.Thm_PositivityTheory_UnitaryDecomposition_Com_prod_bd
-- name    : PositivityTheory.UnitaryDecomposition.Com.prod_bd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T23:56:31.098505+00:00
-- url     : https://prove2.me/theorems/1ccdc7f1-6b00-5de6-81a8-d342b9997df3
-- title:
--   Com: prod bd
-- statement:
--   The Com construction uses the prod bd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/BranchingTraces/BranchingComatrices/RootOfNe.lean#L105-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/BranchingTraces/BranchingComatrices/RootOfNe.lean#L105-L131

import Definitions.hex_20.hex_04.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapelliAbstractCharacter
import Definitions.hex_79.hex_2a.Def_Development_WeilBound_CoreStatements_BranchingTraces_BranchingComatrices_RootOfNe
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Polynomial
noncomputable section
open PositivityTheory PositivityTheory.UnitaryDecomposition PositivityTheory.UnitaryDecomposition.Com
open Formalism.REAL Formalism.FourierDecayAlt.P.CapelliAbstractCharacter
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {n : ℕ} {E : Fin n → Fin n → Module.End ℂ V}

theorem PositivityTheory.UnitaryDecomposition.Com.prod_bd {v : V} {S : ℕ} {M R : ℝ} (hR : 0 ≤ R) (hM : 0 ≤ M)
    (hW : ∀ W : List (Fin n × Fin n), W.length ≤ S → ‖(W.map fun p => E p.1 p.2).prod v‖ ≤ M ^ W.length * ‖v‖) :
    ∀ (L : List (ℂ × Fin n × Fin n)), (∀ p ∈ L, ‖p.1‖ ≤ R) → ∀ W : List (Fin n × Fin n), W.length + L.length ≤ S →
      ‖(W.map fun p => E p.1 p.2).prod ((L.map fun p => Tm E p.1 p.2.1 p.2.2).prod v)‖ ≤
        (R + M) ^ L.length * M ^ W.length * ‖v‖
  := by sorry
