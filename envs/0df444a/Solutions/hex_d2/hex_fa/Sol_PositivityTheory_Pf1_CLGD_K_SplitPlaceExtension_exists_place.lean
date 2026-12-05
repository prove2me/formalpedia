-- Prove2me | solution 1 for PositivityTheory.Pf1.CLGD.K.SplitPlaceExtension.exists_place
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:58:35.388076+00:00
-- url     : https://prove2.me/submissions/3339282c-dc88-4077-baf6-e696ca761586

import Mathlib
import Definitions.hex_ce.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_IwahoriCompatibilityOfChains
import Definitions.hex_69.hex_6f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_SplitPlaceExtension
import Theorems.hex_58.hex_d0.Thm_PositivityTheory_Pf1_CLGD_K_SplitPlaceExtension_algebraMap_int
import Theorems.hex_0f.hex_ed.Thm_PositivityTheory_Pf1_CLGD_K_SplitPlaceExtension_exists_isPlaceOver
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Pointwise
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory GlobalTheory.GalOfCusp GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.Pst GlobalTheory.UnitaryBC GlobalTheory.HeckeGal Neutral.B1 Formalism.L2.Host Formalism.MainNotions.N
open PositivityTheory.Pf1.CLGD.DescRes
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.CLGD PositivityTheory.Pf1.CLGD.K PositivityTheory.Pf1.CLGD.K.SplitPlaceExtension
variable {E M Ω : Type} [Field E] [NumberField E] [Field M] [NumberField M] [Field Ω]
  [Algebra E M] [Algebra E Ω] [Algebra M Ω] [IsScalarTower E M Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {w' : HeightOneSpectrum (𝓞 M)}
theorem solution (h : IsPlaceOver A w) : ∃ w'' : HeightOneSpectrum (𝓞 M), IsPlaceOver A w'' := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w.ne_bot
  refine exists_isPlaceOver A (algebraMap (𝓞 E) (𝓞 M) x) ?_ ?_
  · intro h0
    apply hx0
    have h1 : ((algebraMap (𝓞 E) (𝓞 M) x : 𝓞 M) : M) = 0 := by rw [h0]; simp
    have h2 : algebraMap E M (x : E) = 0 := h1
    rw [map_eq_zero_iff _ (algebraMap E M).injective] at h2
    simpa using h2
  · rw [algebraMap_int]
    exact (h x).2 hx
