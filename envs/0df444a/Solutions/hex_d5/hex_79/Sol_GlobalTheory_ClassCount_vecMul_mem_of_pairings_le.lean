-- Prove2me | solution 1 for GlobalTheory.ClassCount.vecMul_mem_of_pairings_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:18:42.399864+00:00
-- url     : https://prove2.me/submissions/a08528a6-ad6e-4ccc-8b7f-83083a753c48

import Mathlib
import Definitions.hex_b2.hex_22.Def_ReciprocityTheory_SemistableReduction_SemiAll
import Definitions.hex_98.hex_1b.Def_ReciprocityTheory_SemistableReduction_SemiDegZ
import Definitions.hex_91.hex_45.Def_ReciprocityTheory_SemistableReduction_LatTest
import Definitions.hex_83.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmApproximationTransference
import Definitions.hex_df.hex_89.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsThickPointHyperbolic
import Definitions.hex_af.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFinsetTypesOfBoundedBases
import Definitions.hex_52.hex_35.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFinsetSelfDualClassesHerm
import Theorems.hex_f9.hex_bb.Thm_GlobalTheory_BoundedBasis_det_gramOf_ne_zero
import Theorems.hex_c9.hex_b0.Thm_GlobalTheory_BoundedBasis_exists_vecMul_eq
import Theorems.hex_0d.hex_dc.Thm_GlobalTheory_BoundedBasis_herm_vecMul_left


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Module Submodule ReciprocityTheory.MultiplicativeHeights ComplexConjugate
open ReciprocityTheory.ChartRestriction.G.FD (herm cc fdeg dE)
open scoped ComplexOrder MatrixOrder
open GlobalTheory
open GlobalTheory.ClassCount
variable {K : Type} [Field K] [NumberField K] [IsCMField K] {r : ℕ}
open BoundedBasis
namespace GlobalTheory.ClassCount
theorem _root_.solution {G : Matrix (Fin r) (Fin r) K} (hG : G.det ≠ 0)
    {L L' : Submodule (𝓞 K) (Fin r → K)} {v w : Fin r → Fin r → K}
    (hint : ∀ x ∈ L, ∀ k, IsIntegral ℤ (herm G x (v k))) (hw : LinearIndependent K w)
    (hgram : gramOf G v = gramOf G w) (h : pairings G L v ≤ pairings G L' w) (c : Fin r → K)
    (hc : c ᵥ* Matrix.of v ∈ L) : c ᵥ* Matrix.of w ∈ L' := by
  obtain ⟨x, hx, hx'⟩ := h (x := fun k => ⟨_, hint _ hc k⟩) ⟨_, hc, fun _ => rfl⟩
  obtain ⟨d, rfl⟩ := exists_vecMul_eq hw x
  have h1 : (c - d) ᵥ* gramOf G w = 0 := by
    funext k
    rw [sub_vecMul, Pi.sub_apply, ← herm_vecMul_left G w d, ← hx' k, ← hgram, ← herm_vecMul_left]
    exact sub_self _
  rwa [sub_eq_zero.1 (Matrix.eq_zero_of_vecMul_eq_zero (det_gramOf_ne_zero hG hw) h1)]
end GlobalTheory.ClassCount
