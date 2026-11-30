-- Prove2me | solution 1 for P2M_GlobalTheory_DetEqv_Transl_map_eq_zero_of_fiber__4365e03fa7db
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:54:21.374853+00:00
-- url     : https://prove2.me/submissions/432a47d4-e416-451b-b3e4-a8c53cfaccc5

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_4e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishAt
import Definitions.hex_48.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TranslationInvariantSchwartzBruhatMapFactorsInte
import Definitions.hex_27.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapEqZeroOfFiberIntegral
import Theorems.hex_05.hex_a0.Thm_P2M_GlobalTheory_DetEqv_Transl_slice_mem__6092324e8a13
import Theorems.hex_f5.hex_1c.Thm_P2M_GlobalTheory_DetEqv_Transl_tens_mem__e47de453bd8a
import Theorems.hex_f5.hex_75.Thm_P2M_GlobalTheory_DetEqv_Transl_transl_mem__2df87752be0c
import Theorems.hex_07.hex_5c.Thm_P2M_GlobalTheory_DetEqv_Transl_exists_subgroup_invariant__8e584f112700
import Theorems.hex_ff.hex_ec.Thm_P2M_GlobalTheory_DetEqv_Transl_exists_decomp__021cb1d149e4
import Theorems.hex_87.hex_a9.Thm_P2M_GlobalTheory_DetEqv_Transl_fiber_integral__be478c9983a2
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_6f.hex_8c.Thm_GlobalTheory_SplitWeil_HaarFactor_ind_mem
import Theorems.hex_f3.hex_f7.Thm_GlobalTheory_SplitWeil_HaarFactor_real_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel GlobalTheory.SplitWeil GlobalTheory.SplitWeil.HaarFactor
open scoped Topology
noncomputable section
open GlobalTheory GlobalTheory.DetEqv GlobalTheory.DetEqv.Transl
variable {A Z : Type*} [TopologicalSpace Z] [AddCommGroup A] [TopologicalSpace A]
variable [IsTopologicalAddGroup A]
variable [T2Space A] [MeasurableSpace A] [BorelSpace A] (μ : Measure A) [μ.IsAddHaarMeasure]
namespace GlobalTheory.DetEqv.Transl
theorem _root_.solution
    (hbasis : ∀ V ∈ 𝓝 (0 : A), ∃ U : AddSubgroup A, IsOpen (U : Set A) ∧ IsCompact (U : Set A) ∧ (U : Set A) ⊆ V)
    (L : SB (A × Z) →ₗ[ℂ] ℂ)
    (hL : ∀ (c : A) (G G' : SB (A × Z)), (∀ u z, G'.1 (u, z) = G.1 (u + c, z)) → L G' = L G)
    (G : SB (A × Z)) (hG : ∀ z, ∫ a, G.1 (a, z) ∂μ = 0) : L G = 0 := by
  obtain ⟨U, hUo, hUc, hinv⟩ := exists_subgroup_invariant' hbasis G.2
  obtain ⟨T, hT⟩ := exists_decomp' hUo G.2 hinv
  have hsum : ∀ z, ∑ q ∈ T, G.1 (q.out, z) = 0 := fun z => by
    have := (fiber_integral' μ hUo hUc T hT z).symm.trans (hG z)
    exact (mul_eq_zero.mp this).resolve_right (real_ne_zero μ hUo hUc)
  let H : A ⧸ U → SB (A × Z) := fun q =>
    ⟨fun y => G.1 (q.out, y.2) * (U : Set A).indicator (fun _ => (1 : ℂ)) y.1,
      tens_mem' (ind_mem hUo hUc) (slice_mem' G.2 q.out)⟩
  let Gq : A ⧸ U → SB (A × Z) := fun q =>
    ⟨fun y => (H q).1 (y.1 - q.out, y.2), transl_mem' (H q).2 q.out⟩
  have hdec : G = ∑ q ∈ T, Gq q := by
    apply Subtype.ext
    funext z
    rw [hT z, Submodule.coe_sum, Finset.sum_apply]
  have hq : ∀ q, L (Gq q) = L (H q) := fun q =>
    (hL q.out (Gq q) (H q) fun u z => by simp [Gq]).symm
  have hg : ∑ q ∈ T, H q = 0 := by
    apply Subtype.ext
    funext y
    rw [Submodule.coe_sum, Finset.sum_apply]
    show ∑ q ∈ T, G.1 (q.out, y.2) * (U : Set A).indicator (fun _ => (1 : ℂ)) y.1 = 0
    rw [← Finset.sum_mul, hsum, zero_mul]
  rw [hdec, map_sum, Finset.sum_congr rfl fun q _ => hq q, ← map_sum, hg, map_zero]
end GlobalTheory.DetEqv.Transl
