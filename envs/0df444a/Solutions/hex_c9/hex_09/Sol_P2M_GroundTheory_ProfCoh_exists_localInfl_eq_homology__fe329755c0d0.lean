-- Prove2me | solution 1 for P2M_GroundTheory_ProfCoh_exists_localInfl_eq_homology__fe329755c0d0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:07:34.53956+00:00
-- url     : https://prove2.me/submissions/dbf15f0d-1d5d-4267-8905-8fea122af0be

import Mathlib
import Definitions.hex_de.hex_e2.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_ApplyCompletionEmbeddingOfLocalDecompHomEqOne
import Definitions.hex_43.hex_74.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_LocalTransition
import Definitions.hex_85.hex_b9.Def_GroundTheory_ProfiniteCohomology_FilteredHomology
import Definitions.hex_f9.hex_c9.Def_GroundTheory_ProfiniteCohomology_Factor
import Definitions.hex_48.hex_11.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_Colimit
import Theorems.hex_ef.hex_e8.Thm_GroundTheory_ProfCoh_localCochains_injective
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_62.hex_1b.Thm_GroundTheory_ProfCoh_exists_iCycles_eq_of_d_eq_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory IsDedekindDomain NumberField IntermediateField GroundTheory.Global
  GroundTheory.Global.SemiLocal FiniteSubfield
open scoped Pointwise
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
variable {K : FiniteSubfield} {v : HeightOneSpectrum (𝓞 K.1)}
  (ι : ℚ̄ →ₐ[K.1] AlgebraicClosure (v.adicCompletion K.1))
variable (F : FiniteSubfield) [Fact (K ≤ F)] [F.1.fixingSubgroup.Normal]
set_option maxHeartbeats 4000000
namespace GroundTheory.ProfCoh
theorem _root_.solution (n : ℕ)
    (z : (cochainsComplex (galUnitsZ (v.adicCompletion K.1)
      (AlgebraicClosure (v.adicCompletion K.1)))).cycles n)
    (y₀ : (cochainsComplex (localLevelRep ι F)).X n)
    (hy₀ : ((localCochainsInfl ι F).f n).hom y₀ = ((cochainsComplex (galUnitsZ (v.adicCompletion K.1)
      (AlgebraicClosure (v.adicCompletion K.1)))).iCycles n).hom z) :
    ∃ y : cohomology (localLevelRep ι F) n, (localInfl ι F n).hom y =
      ((cochainsComplex (galUnitsZ (v.adicCompletion K.1)
        (AlgebraicClosure (v.adicCompletion K.1)))).homologyπ n).hom z := by
  have hd : ((cochainsComplex (localLevelRep ι F)).d n (n + 1)).hom y₀ = 0 := by
    apply localCochains_injective ι F (n + 1)
    rw [map_zero, hom_f_d_apply, hy₀]
    exact iCycles_d_apply _ n (n + 1) z
  obtain ⟨w, hw⟩ := exists_iCycles_eq_of_d_eq_zero _ n y₀ hd
  refine ⟨((cochainsComplex (localLevelRep ι F)).homologyπ n).hom w,
    (homologyMap_homologyπ_apply (localCochainsInfl ι F) n w).trans (congrArg _ ?_)⟩
  apply (ModuleCat.mono_iff_injective ((cochainsComplex (galUnitsZ (v.adicCompletion K.1)
    (AlgebraicClosure (v.adicCompletion K.1)))).iCycles n)).1 inferInstance
  rw [iCycles_cyclesMap_apply, hw, hy₀]
end GroundTheory.ProfCoh
