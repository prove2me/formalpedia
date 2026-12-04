-- Prove2me | solution 1 for GlobalTheory.LoopC.RowGlue.forall_sumS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:21:38.36391+00:00
-- url     : https://prove2.me/submissions/0fcfe2ff-17fd-461a-99dd-3559dea76e17

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_8e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsometryOfUnimodularLatticesAtPlace
import Definitions.hex_43.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemOfPerpPerp
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_87.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SplitRowLatticeMiddleIffGluedLattice
import Theorems.hex_d5.hex_cf.Thm_GlobalTheory_LoopC_RowGlue_mem_sumS
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped Classical nonZeroDivisors
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.RowGlue
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] {r : ℕ}
variable {h : V →ₗ⋆[K] V →ₗ[K] K} {e f : Fin r → V}
variable {A B : Fin r → FractionalIdeal (𝓞 K)⁰ K} {L : Submodule (𝓞 K) V}
namespace GlobalTheory.LoopC.RowGlue
theorem _root_.solution (h : V →ₗ⋆[K] V →ₗ[K] K) (e : Fin r → V) (v : V) :
    (∀ y ∈ sumS A e, h y v ∈ (1 : Submodule (𝓞 K) K)) ↔
      ∀ a, ∀ x ∈ A a, star x * h (e a) v ∈ (1 : Submodule (𝓞 K) K) := by
  have e1 : ∀ (x : K) y, h (x • y) v = star x * h y v := fun x y => by
    rw [LinearMap.map_smulₛₗ, starRingEnd_apply, LinearMap.smul_apply, smul_eq_mul]
  constructor
  · intro H a x hx
    rw [← e1]
    exact H _ (Submodule.subset_span ⟨a, x, hx, rfl⟩)
  · intro H y hy
    obtain ⟨c, hc, rfl⟩ := (mem_sumS _ _ _).1 hy
    rw [map_sum, LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun a _ => by rw [e1]; exact H a _ (hc a)
end GlobalTheory.LoopC.RowGlue
