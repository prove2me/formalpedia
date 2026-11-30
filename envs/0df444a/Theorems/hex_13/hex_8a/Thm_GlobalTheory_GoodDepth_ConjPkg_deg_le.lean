-- Prove2me | Theorems.hex_13.hex_8a.Thm_GlobalTheory_GoodDepth_ConjPkg_deg_le
-- name    : GlobalTheory.GoodDepth.ConjPkg.deg_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:58:17.712242+00:00
-- url     : https://prove2.me/theorems/138af7ff-f0da-5827-9867-00d4b3d42af7
-- title:
--   Conj Pkg: deg le
-- statement:
--   The Conj Pkg construction uses the deg le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ComplexConjFrobeniusDepthContentBoundProof.lean#L151-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ComplexConjFrobeniusDepthContentBoundProof.lean#L151-L179

import Mathlib
import Definitions.hex_36.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_Jets_DepthNumbersThresholdEq
import Definitions.hex_09.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_OddLevelBlockBoundAttainedStatement
import Definitions.hex_c4.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CharacterBlocksAttainBound
import Definitions.hex_0e.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_MonomialBlockSupplyBothTypingsStatement
import Definitions.hex_c6.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ComplexConjFrobeniusDepthContentBoundProof
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.UnitaryBoundIntegral
open scoped BigOperators
open GlobalTheory GlobalTheory.GoodDepth GlobalTheory.GoodDepth.ConjPkg

theorem GlobalTheory.GoodDepth.ConjPkg.deg_le {C : Type} [Field C] {V : VF C} {I J : Fin 2 → Type} [∀ g, Fintype (I g)] [∀ g, Fintype (J g)]
    (X : RowData C V 2 I J) (n x r : ℕ) (ga : ZMod 2 → ℕ → ℕ) :
    (RF.monDegAll X 0 (expEven n x ga) r : ℝ) + RF.monDegAll X 0 (expOdd ga) r ≤
      (∑ s : ZMod 2, ∑ k ∈ Finset.Icc 1 r, (if s = 0 ∧ k = n then (0 : ℝ) else (k : ℝ) * ga s k)) + (n : ℝ) * x := by sorry
