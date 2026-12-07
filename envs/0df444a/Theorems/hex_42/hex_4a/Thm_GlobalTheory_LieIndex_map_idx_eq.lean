-- Prove2me | Theorems.hex_42.hex_4a.Thm_GlobalTheory_LieIndex_map_idx_eq
-- name    : GlobalTheory.LieIndex.map_idx_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T17:07:09.654228+00:00
-- url     : https://prove2.me/theorems/424a3ca2-d8c2-5112-b4c7-95fc305297c6
-- title:
--   Lie Index: map idx eq
-- statement:
--   The Lie Index construction uses the map idx eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MultilinearMemSpan.lean#L143-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MultilinearMemSpan.lean#L143-L231

import Mathlib
import Definitions.hex_41.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointShiftSt
import Definitions.hex_c8.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicEmbeddingValuationNorm
import Definitions.hex_24.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultilinearMemSpan
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.FlatCM
open GlobalTheory GlobalTheory.LieIndex
variable {K V : Type} [Field K] [NumberField K] [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
variable {C O W : Type} [Field C] [CommRing O] [Algebra O C] [AddCommGroup W] [Module C W] [Module O W]
  [IsScalarTower O C W]

theorem GlobalTheory.LieIndex.map_idx_eq (hO : Function.Injective (algebraMap O C)) {i : K →+* C} {j : 𝓞 K →+* O}
    (hj : ∀ a, algebraMap O C (j a) = i a) (γ : V →ₛₗ[i] W) {n : ℕ} {L N : Submodule (𝓞 K) V} (h : N ≤ L) (hL : L.FG)
    (hr : Module.finrank K (Submodule.span K (L : Set V)) ≤ n) {y : Fin n → W} (hy : LinearIndependent C y)
    (hyL : Submodule.span O (Set.range y) = Submodule.span O (γ '' L)) (m : Matrix (Fin n) (Fin n) C)
    (hN : Submodule.span O (Set.range fun a => ∑ b, m a b • y b) = Submodule.span O (γ '' N)) :
    ∃ d : O, algebraMap O C d = m.det ∧ (idx K n L N).map j = Ideal.span {d} := by sorry
