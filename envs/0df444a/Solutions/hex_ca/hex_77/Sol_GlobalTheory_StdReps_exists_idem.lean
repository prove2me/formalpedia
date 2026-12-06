-- Prove2me | solution 1 for GlobalTheory.StdReps.exists_idem
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:33:50.142916+00:00
-- url     : https://prove2.me/submissions/423291bf-0e74-4ced-8e8f-6cbb03a24b30

import Mathlib
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_a3.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_StrongApproximationUnitaryCongruence
import Definitions.hex_d6.hex_73.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_StandardDeterminantUnit
import Definitions.hex_5f.hex_47.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsUnitaryCarries
import Theorems.hex_79.hex_6e.Thm_GlobalTheory_StdReps_exists_sep
import Theorems.hex_24.hex_c5.Thm_GlobalTheory_UnApprox_tendsto_abv
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section Moves2
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end Moves2
end Formalism.L2.Col
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.StdReps
open Formalism.L2.Col Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
variable [StarRing E]
theorem solution {ST : Finset (HeightOneSpectrum (𝓞 E))} (hST : GlobalTheory.IndefiniteRowSideFullHecke.StandardDeterminantUnit.SplitNonConj ST)
    {P : HeightOneSpectrum (𝓞 E)} (hP : P ∈ ST) :
    ∃ e : ℕ → E, Tendsto (fun k => abv P (e k - 1)) atTop (𝓝 0) ∧
      (∀ Q ∈ ST, Q ≠ P → Tendsto (fun k => abv Q (e k)) atTop (𝓝 0)) ∧
      ∀ Q ∈ ST, Tendsto (fun k => abv Q (star (e k))) atTop (𝓝 0) := by
  classical
  obtain ⟨a, ha, hb⟩ := exists_sep P (ST.erase P ∪ ST.image conjPrime₂) (by
    simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_image, not_or]
    exact ⟨fun h => h.1 rfl, fun ⟨Q, hQ, h⟩ => hST Q hQ P hP h.symm⟩)
  have hc : IsCoprime a (1 - a) := ⟨1, 1, by ring⟩
  choose x y hxy using fun k : ℕ => (hc.pow : IsCoprime (a ^ k) ((1 - a) ^ k))
  refine ⟨fun k => ((x k * a ^ k : 𝓞 E) : E), ?_, fun Q hQ hne => ?_, fun Q hQ => ?_⟩
  · refine (GlobalTheory.UnApprox.tendsto_abv hb fun k => -y k).congr fun k => ?_
    congr 1
    have : -y k * (1 - a) ^ k = x k * a ^ k - 1 := by linear_combination -hxy k
    rw [this]
    push_cast
    rfl
  · exact GlobalTheory.UnApprox.tendsto_abv (ha Q (Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hne, hQ⟩))) x
  · have h1 : cO E a ∈ Q.asIdeal :=
      (mem_conjP Q a).1 (ha _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hQ)))
    refine (GlobalTheory.UnApprox.tendsto_abv h1 fun k => cO E (x k)).congr fun k => ?_
    congr 1
    rw [← map_pow, ← map_mul]
    rfl
