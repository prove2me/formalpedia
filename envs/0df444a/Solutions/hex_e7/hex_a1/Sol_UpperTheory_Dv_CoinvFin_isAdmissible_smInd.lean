-- Prove2me | solution 1 for UpperTheory.Dv.CoinvFin.isAdmissible_smInd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:28:58.222355+00:00
-- url     : https://prove2.me/submissions/fc9b0ffd-abf1-4b4e-b7ca-424a30bcba51

import Mathlib
import Definitions.hex_21.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SmoothPartStable
import Definitions.hex_09.hex_18.Def_Development_AutomorphicArithmetic_LocalEmbeddings_CoinvFin
import Theorems.hex_90.hex_a6.Thm_UpperTheory_Dv_CoinvFin_mem_fixed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep Topology Filter
open UpperTheory UpperTheory.Dv UpperTheory.Dv.CoinvFin
variable {G V W : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
namespace UpperTheory.Dv.CoinvFin
theorem _root_.solution [FiniteDimensional ℂ W] (P : Subgroup G) (σ : Representation ℂ P W) {C : Set G} (hC : IsCompact C)
    (hPC : ∀ x : G, ∃ p : P, ∃ w ∈ C, x = p * w) : IsAdmissible (smInd P σ) := by
  refine ⟨fun v => ?_, fun K o c => ?_⟩
  · have h : IsOpen {g | ind P σ g v.1 = v.1} := v.2
    convert h using 3
    exact Subtype.ext_iff
  · obtain ⟨t, -, ht⟩ := hC.elim_nhds_subcover (fun x => (fun y => x⁻¹ * y) ⁻¹' (K : Set G)) fun x _ =>
      (o.preimage (by fun_prop)).mem_nhds (by simp)
    let ev : fixed (smInd P σ) K →ₗ[ℂ] (t → W) :=
      { toFun := fun f x => f.1.1.1 x
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    refine FiniteDimensional.of_injective ev ((injective_iff_map_eq_zero ev).2 fun f hf => ?_)
    ext x
    obtain ⟨p, w, hw, rfl⟩ := hPC x
    obtain ⟨y, hy, hk⟩ := Set.mem_iUnion₂.1 (ht hw)
    have h1 : f.1.1.1 (y * (y⁻¹ * w)) = f.1.1.1 y :=
      congrArg (fun φ : smoothPart (ind P σ) => φ.1.1 y) (mem_fixed.1 f.2 _ hk)
    have h2 : f.1.1.1 y = 0 := congrFun hf ⟨y, hy⟩
    rw [mul_inv_cancel_left, h2] at h1
    have h3 := f.1.1.2 p w
    rw [h1, map_zero] at h3
    exact h3
end UpperTheory.Dv.CoinvFin
