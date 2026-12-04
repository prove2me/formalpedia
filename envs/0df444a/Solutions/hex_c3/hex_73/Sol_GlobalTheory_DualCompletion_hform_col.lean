-- Prove2me | solution 1 for GlobalTheory.DualCompletion.hform_col
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T21:31:40.364931+00:00
-- url     : https://prove2.me/submissions/c0211a1d-772a-449f-99f2-b9f6b9328fcd

import Mathlib
import Definitions.hex_36.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GlESymmApply
import Definitions.hex_81.hex_cf.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_LatSOfLocBasis
import Definitions.hex_2e.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryCompletionMapsDualLattices
import Theorems.hex_64.hex_22.Thm_GlobalTheory_DualCompletion_hform_mulVec_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.L2.Forms Formalism.UG Formalism.L2.GlobalTheoryTheory.LocalLatticeBases NumberField IsDedekindDomain Matrix GlobalTheory.LevelHecke
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.DualCompletion
open Formalism.L2.G.RelativeIndexFlags
namespace GlobalTheory.DualCompletion
theorem _root_.solution {A : Type} [CommRing A] {n : ℕ} (τ : A →+* A) (J B : Matrix (Fin n) (Fin n) A)
    (a : Fin n) (c : A) (x : Fin n → A) :
    hform τ J (B *ᵥ Pi.single a c) x = τ c * ((cT τ B * J) *ᵥ x) a := by
  rw [hform_mulVec_left, Finset.sum_eq_single a]
  · rw [Pi.single_eq_same]
  · intro b _ hb; rw [Pi.single_eq_of_ne hb, map_zero, zero_mul]
  · intro h; exact (h (Finset.mem_univ a)).elim
end GlobalTheory.DualCompletion
