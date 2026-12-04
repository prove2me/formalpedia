-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TyFin.Bruhat.bruhat_parab_uni
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T16:37:44.471169+00:00
-- url     : https://prove2.me/submissions/d3742c88-0008-49b6-9e7b-052ca65cbcb2

import Mathlib
import Definitions.hex_d8.hex_35.Def_Development_WeilBound_CoreStatements_FiniteTypeHarishChandra_SupportExistsAll
import Definitions.hex_c4.hex_a7.Def_GroundTheory_AutomorphicForms_FiniteBruhat
import Definitions.hex_d6.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BruhatDecompositionTwoBlocks
import Theorems.hex_d0.hex_81.Thm_GlobalTheory_CompanionTheory_TyFin_Bruhat_pm_eq_permGL
import Theorems.hex_2b.hex_f2.Thm_GlobalTheory_CompanionTheory_TyFin_Bruhat_conj_mem_parab
import Theorems.hex_c5.hex_8d.Thm_GlobalTheory_CompanionTheory_TyFin_Bruhat_conj_diag_mem_borel
import Theorems.hex_93.hex_cd.Thm_GlobalTheory_CompanionTheory_TyFin_Bruhat_exists_diag_mul_uni
import Theorems.hex_05.hex_3d.Thm_GroundTheory_Automorphic_exists_mem_doubleCoset_permGL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Ty.Fin Formalism.IrreducibleCountingLemmas.TYPES GroundTheory.Automorphic
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TyFin GlobalTheory.CompanionTheory.TyFin.Bruhat
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {n : ℕ}
namespace GlobalTheory.CompanionTheory.TyFin.Bruhat
theorem _root_.solution {s : ℕ} (b : Fin n → Fin s) (g : GL (Fin n) K) :
    ∃ σ : Equiv.Perm (Fin n), ∃ β ∈ parab K b, ∃ u ∈ patSet K (fun i j : Fin n => i < j),
      g = β * pm K σ * u := by
  set τ := Tuple.sort b
  obtain ⟨ρ, hρ⟩ := exists_mem_doubleCoset_permGL ((pm K τ)⁻¹ * g)
  obtain ⟨x, hx, y, hy, hxy⟩ := DoubleCoset.mem_doubleCoset.1 hρ
  obtain ⟨t, ht, u, hu, hyu⟩ := exists_diag_mul_uni hy
  have hw := conj_diag_mem_borel ρ ht
  have hb : x * (pm K ρ * t * (pm K ρ)⁻¹)⁻¹ ∈ borel n K :=
    (borel n K).mul_mem hx ((borel n K).inv_mem hw)
  refine ⟨τ * ρ, _, conj_mem_parab b τ (Tuple.monotone_sort b) hb, u, hu, ?_⟩
  have hm : pm K (τ * ρ) = pm K τ * pm K ρ := by
    simp only [pm_eq_permGL, map_mul]
  have hg : g = pm K τ * (x * pm K ρ * (t⁻¹ * u)) := by
    rw [← hyu, pm_eq_permGL ρ, ← hxy]; group
  rw [hm, hg]
  group
end GlobalTheory.CompanionTheory.TyFin.Bruhat
