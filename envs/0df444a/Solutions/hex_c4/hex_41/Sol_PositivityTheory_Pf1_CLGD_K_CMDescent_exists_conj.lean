-- Prove2me | solution 1 for PositivityTheory.Pf1.CLGD.K.CMDescent.exists_conj
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:42:03.447748+00:00
-- url     : https://prove2.me/submissions/4eff4e69-db56-4404-b33b-5d20790cce12

import Definitions.hex_ce.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_IwahoriCompatibilityOfChains
import Definitions.hex_9c.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChebotarevDegreeOne
import Definitions.hex_16.hex_6b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_CMDescent
import Theorems.hex_8b.hex_3e.Thm_PositivityTheory_Pf1_CLGD_K_CMDescent_conj_mem_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped Pointwise
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.CLGD PositivityTheory.Pf1.CLGD.K PositivityTheory.Pf1.CLGD.K.CMDescent
open ComplexConjugate Polynomial
theorem solution {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (j : Ω →+* ℂ)
    (hj : ∀ x : F, conj (j (algebraMap F Ω x)) = j (algebraMap F Ω x)) :
    ∃ c : Ω ≃ₐ[F] Ω, ∀ x, j (c x) = conj (j x) := by
  choose g hg using conj_mem_range j hj
  let f : Ω →ₐ[F] Ω :=
    { toFun := g
      map_one' := j.injective (by simp [hg])
      map_mul' := fun x y ↦ j.injective (by rw [hg, map_mul, map_mul, map_mul, hg, hg])
      map_zero' := j.injective (by simp [hg])
      map_add' := fun x y ↦ j.injective (by rw [hg, map_add, map_add, map_add, hg, hg])
      commutes' := fun r ↦ j.injective (by rw [hg, hj]) }
  have : Algebra.IsAlgebraic F Ω := IsAlgClosure.isAlgebraic
  exact ⟨AlgEquiv.ofBijective f (Algebra.IsAlgebraic.algHom_bijective f), fun x ↦ hg x⟩
