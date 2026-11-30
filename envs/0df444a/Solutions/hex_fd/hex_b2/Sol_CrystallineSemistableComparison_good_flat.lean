-- Prove2me | solution 1 for CrystallineSemistableComparison.good_flat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:32:08.946317+00:00
-- url     : https://prove2.me/submissions/73e39427-cd04-4017-83ba-7c6afff5ed81

import Mathlib
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_24.hex_6b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsStrictlySemistable
import Definitions.hex_05.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsIntegrallyClosedOfReducedQuotientLocalizationStatement
import Definitions.hex_ff.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SemistableModelRingIsDomainStatement
import Definitions.hex_bb.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SemistableSpecialFibrePropertyStatement
import Definitions.hex_53.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SemistableGenericFibreLocalizationStatement
import Definitions.hex_68.hex_cb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_SmoothGaloisGeometry_NormLtOneOfIrreducible
import Definitions.hex_7e.hex_f1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_SmoothGaloisGeometry_SsModelAlgebraMapInjective
import Theorems.hex_f0.hex_20.Thm_CrystallineSemistableComparison_ssModel_flat
import Theorems.hex_5e.hex_fd.Thm_CrystallineSemistableComparison_OK_dvr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open CrystallineSemistableComparison
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} [FiniteDimensional ℚ_[l] K]
namespace CrystallineSemistableComparison
theorem _root_.solution (M : Model l K) (hM : M.Good) : Flat M.p := by
  haveI := OK_dvr (l := l) (K := K)
  obtain ⟨-, ϖ, hϖ, hss⟩ := hM
  choose U hU hx m r h1 h2 ψ hψ hc using hss
  refine HasRingHomProperty.of_iSup_eq_top (P := @Flat) (U := fun x => ⟨U x, hU x⟩) ?_ fun x => ?_
  · refine top_le_iff.mp fun y _ => ?_
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨y, hx y⟩
  · have e : (M.p.appLE ⊤ (U x) le_top) = (Scheme.ΓSpecIso (CommRingCat.of (OK l K))).hom ≫
        CommRingCat.ofHom ((ψ x).comp (algebraMap (OK l K) _)) := by
      rw [hc x]; simp
    show RingHom.Flat (M.p.appLE ⊤ (U x) le_top).hom
    rw [e, CommRingCat.hom_comp]
    refine RingHom.Flat.comp (RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso _)) ?_
    haveI : Etale (Spec.map (CommRingCat.ofHom (ψ x))) := HasRingHomProperty.Spec_iff.mpr (hψ x)
    have hf : RingHom.Flat (ψ x) := HasRingHomProperty.Spec_iff.mp (inferInstance : Flat (Spec.map (CommRingCat.ofHom (ψ x))))
    refine RingHom.Flat.comp ?_ hf
    exact RingHom.flat_algebraMap_iff.mpr (ssModel_flat (OK l K) ϖ hϖ (m x) (r x) (h1 x) (h2 x))
end CrystallineSemistableComparison
