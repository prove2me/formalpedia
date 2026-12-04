-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.not_surjective_of_forall_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T15:59:51.000232+00:00
-- url     : https://prove2.me/submissions/675ef6ee-b76e-42b0-a9a8-efd8d8fd1c2c

import Mathlib
import Definitions.hex_8f.hex_72.Def_GroundTheory_AutomorphicForms_FiniteLengthLeviBlock
import Definitions.hex_7e.hex_3a.Def_GroundTheory_AutomorphicForms_FiniteLengthLevi
import Theorems.hex_16.hex_ec.Thm_GroundTheory_Automorphic_Parabolic_isCompl_isotypicPart_isotypicKernel
import Theorems.hex_f4.hex_b7.Thm_GroundTheory_Automorphic_Parabolic_not_surjective_of_le_isotypicKernel


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal Topology
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {m : ℕ}
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution {U V₀ : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V₀] [Module ℂ V₀] {ρ : Representation ℂ (GL (Fin m) F) U}
    {ω : GL (Fin m) F → ℂ} (hρ : IsSmooth ρ) (hωρ : HasCentralChar ρ ω)
    {π₀ : Representation ℂ (GL (Fin m) F) V₀} [π₀.IsIrreducible] (hπ₀ : IsSmooth π₀)
    (hsc : IsSupercuspidal π₀) (hzero : ∀ φ : Representation.IntertwiningMap π₀ ρ, φ = 0)
    (D : Subrepresentation ρ) (q : Representation.IntertwiningMap D.toRepresentation π₀) :
    ¬ Function.Surjective q := by
  intro hq
  have hωπ₀ : HasCentralChar π₀ ω := by
    intro z hz x
    obtain ⟨d, rfl⟩ := hq x
    rw [← Representation.IntertwiningMap.isIntertwining, (hωρ.toRepresentation D) z hz d,
      map_smul]
  have hpart : isotypicPart π₀ ρ = ⊥ := by
    rw [isotypicPart, eq_bot_iff]
    refine iSup_le fun φ => ?_
    rw [hzero φ, Representation.IntertwiningMap.zero_toLinearMap, LinearMap.range_zero]
  have hker_top : isotypicKernel π₀ ρ = ⊤ := by
    have h := (isCompl_isotypicPart_isotypicKernel hπ₀ hsc hωπ₀ hρ hωρ).sup_eq_top
    rwa [hpart, bot_sup_eq] at h
  exact not_surjective_of_le_isotypicKernel hπ₀ hsc hωπ₀ hρ hωρ D
    (by rw [hker_top]; exact le_top) q hq
end GroundTheory.Automorphic.Parabolic
