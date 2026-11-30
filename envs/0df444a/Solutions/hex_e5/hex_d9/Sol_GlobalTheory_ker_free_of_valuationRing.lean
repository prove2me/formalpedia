-- Prove2me | solution 1 for GlobalTheory.ker_free_of_valuationRing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:00:46.189906+00:00
-- url     : https://prove2.me/submissions/a4ffa55f-5a95-4918-8ed5-edd5b937e33d

import Mathlib
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf
import Definitions.hex_4c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsBasisMapOfLiftBaseChangeSurjective
import Definitions.hex_db.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsFiniteProjectiveComplexQuasiIso
import Definitions.hex_dc.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ProjectiveOfIsLocallyConstantFinrankFiber
import Theorems.hex_fb.hex_ce.Thm_GlobalTheory_Semicont_ker_of_valuationRing
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct Module Function Filter Topology
open GlobalTheory
open CategoryTheory Limits Semicont
universe v u w
variable {R : Type u} [CommRing R] {ι : Type*} {c : ComplexShape ι}
namespace GlobalTheory
theorem _root_.solution {O : Type*} [CommRing O] [IsDomain O] [ValuationRing O]
    (F : Type*) [Field F] [Algebra O F] [IsFractionRing O F]
    {M₀ M₁ : Type*} [AddCommGroup M₀] [Module O M₀] [AddCommGroup M₁] [Module O M₁]
    [Module.Finite O M₀] [Module.Projective O M₀] [Module.Projective O M₁] (d : M₀ →ₗ[O] M₁) :
    Module.Finite O (LinearMap.ker d) ∧ Module.Free O (LinearMap.ker d) ∧
    (∃ N : Submodule O M₀, IsCompl (LinearMap.ker d) N) ∧
    Bijective (LinearMap.tensorKer F F d) ∧
    Injective (LinearMap.tensorKer (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField O) d) := by
  obtain ⟨-, h1, h2, h3, -⟩ := ker_of_valuationRing.{_, _, _, 0, 0} d
  have := IsLocalization.flat F (nonZeroDivisors O)
  exact ⟨h1, h2, h3, (LinearMap.tensorKerEquiv F F d).bijective,
    ((ker_of_valuationRing d).2.2.2.2 _ _).1⟩
end GlobalTheory
