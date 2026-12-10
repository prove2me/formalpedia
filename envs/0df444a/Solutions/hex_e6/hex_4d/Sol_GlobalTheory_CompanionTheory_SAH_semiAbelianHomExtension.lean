-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SAH.semiAbelianHomExtension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T04:47:34.799729+00:00
-- url     : https://prove2.me/submissions/69596c1f-b4c2-4fa4-97c6-bea0c19ff5c4

import Mathlib
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_a2.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueHomExtensionSemiAbelianNormal
import Definitions.hex_cf.hex_71.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsUniqueHomExtensionSemiAbelian
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_68.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenImmersionQuasiFiniteLocusOfIsIntegral
import Definitions.hex_4f.hex_db.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SemiAbelianHomExtension
import Theorems.hex_ef.hex_c1.Thm_GlobalTheory_HomExtNormal_existsUnique_hom_extension_of_dvr
import Theorems.hex_40.hex_f2.Thm_GlobalTheory_existsUnique_hom_extension_semiAbelian


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SAH
namespace GlobalTheory.CompanionTheory.SAH
theorem _root_.solution : GlobalTheory.Published.SemiAbelianHomExtension := by
  intro S _ hS U hU G H _ _ hG hH f hf
  have : IsDominant U.ι := ⟨by
    rw [DenseRange, Scheme.Opens.range_ι]
    exact hU⟩
  exact GlobalTheory.HomExtNormal.existsUnique_hom_extension_of_dvr
    GlobalTheory.existsUnique_hom_extension_semiAbelian S U U.ι hS G H hG hH f hf
end GlobalTheory.CompanionTheory.SAH
