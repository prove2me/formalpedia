-- Prove2me | solution 1 for GlobalTheory.KTypeExists.proj_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:28:05.453552+00:00
-- url     : https://prove2.me/submissions/7cb8c043-ade4-421c-bbe8-3a3cafe186d0

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_10.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsDerivedActionFiniteDimUnitaryRep
import Definitions.hex_f9.hex_93.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WeightCompactDominanceOfMemHighestWeightSpan
import Definitions.hex_78.hex_da.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsHighestWeightIrreducibleUnitaryRepU
import Definitions.hex_3d.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactTypeInCompactStableSubmodule
import Theorems.hex_6b.hex_8c.Thm_Formalism_REAL_Jm_conjTranspose
import Theorems.hex_cd.hex_70.Thm_Formalism_REAL_kFacts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Finset
open scoped InnerProductSpace ContDiff Topology
noncomputable section
open GlobalTheory GlobalTheory.KTypeExists
open Formalism.REAL GlobalTheory.UnitaryDerived GlobalTheory.UnitaryHighestWeight
open Formalism.MainNotions.S
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
namespace GlobalTheory.KTypeExists
theorem _root_.solution (hσ : IsURepOn (UJset ε) σ) (S : Submodule ℂ H) [FiniteDimensional ℂ S]
    (hS : IsKStableOn ε σ S) {k : Matrix (Fin n) (Fin n) ℂ} (hk : k ∈ Kset ε) (v : H) :
    S.starProjection (σ k v) = σ k (S.starProjection v) := by
  have hk' : kᴴ ∈ Kset ε := by
    refine ⟨Unitary.star_mem hk.1, ?_⟩
    have := congrArg conjTranspose hk.2
    rw [conjTranspose_mul, conjTranspose_mul, Jm_conjTranspose] at this
    exact this.symm
  have hkU : k ∈ UJset ε := (kFacts n ε).1 k hk
  have hkU' : kᴴ ∈ UJset ε := (kFacts n ε).1 _ hk'
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (hS k hk _ (Submodule.starProjection_apply_mem S v)) fun w hw => ?_
  have hkk : k * kᴴ = 1 := Matrix.mem_unitaryGroup_iff.1 hk.1
  have hw' : w = σ k (σ kᴴ w) := by
    have := hσ.1.2 k hkU _ hkU'
    rw [hkk, hσ.1.1] at this
    exact DFunLike.congr_fun this w
  rw [← map_sub, hw']
  have := LinearIsometry.inner_map_map (𝕜 := ℂ) ⟨(σ k).toLinearMap, hσ.2.1 k hkU⟩ (v - S.starProjection v) (σ kᴴ w)
  exact this.trans (Submodule.starProjection_inner_eq_zero v _ (hS _ hk' w hw))
end GlobalTheory.KTypeExists
