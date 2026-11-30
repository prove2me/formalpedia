-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Approx.exists_fg_isClosed_preimage_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:47:47.967607+00:00
-- url     : https://prove2.me/submissions/8f58147b-869d-4006-ab87-5f8a49ae320d

import Mathlib
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_e2.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_AbelianSchemeQuotients_IsAbelianScheme
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_97.hex_5b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CubeTheorem_0981a103bc2b86e9
import Definitions.hex_d2.hex_77.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFgIsSeparated
import Definitions.hex_46.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsFgIsClosedPreimageRange
import Theorems.hex_10.hex_d5.Thm_GlobalTheory_SpreadSep_exists_isClosed_preimage_diff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Approx
open GlobalTheory.Spread GlobalTheory.SpreadSep
namespace GlobalTheory.CompanionTheory.Ar.Approx
theorem _root_.solution (k V : Type) [CommRing k] [IsNoetherianRing k] [CommRing V]
    [Algebra k V] (X P : Scheme.{0}) (j : X ⟶ P) (q : P ⟶ Sp k) (hj : IsImmersion j)
    (h₁ : LocallyOfFiniteType q) (h₂ : QuasiCompact q)
    (h : IsClosed (pullback.fst q (spMap (algebraMap k V)) ⁻¹' Set.range j)) :
    ∃ R : Subalgebra k V, R.FG ∧
      IsClosed (pullback.fst q (spMap (algebraMap k R)) ⁻¹' Set.range j) := by
  classical
  have : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian q
  have : CompactSpace ↥P := QuasiCompact.compactSpace_of_compactSpace q
  have : IsNoetherian P := {}
  have : QuasiSeparated q := (quasiSeparated_iff_quasiSeparatedSpace q).mpr inferInstance
  obtain ⟨U, Z, hU, hZ, eΔ⟩ := j.isLocallyClosed_range
  let s : (Finset V)ᵒᵖ := .op ∅
  let π : (bcDiagram q V).obj s ⟶ P := pullback.fst q _
  have : QuasiCompact π := inferInstanceAs (QuasiCompact (pullback.fst q _))
  let O : P.Opens := ⟨U, hU⟩
  let O' : P.Opens := ⟨Zᶜ, hZ.isOpen_compl⟩
  have key : ((π ⁻¹ᵁ O : Set _) \ (π ⁻¹ᵁ O' : Set _)) = π ⁻¹' Set.range j := by
    rw [eΔ]
    ext x
    change π x ∈ U ∧ ¬ π x ∉ Z ↔ π x ∈ U ∧ π x ∈ Z
    rw [not_not]
  obtain ⟨i, f, hi⟩ := exists_isClosed_preimage_diff (bcDiagram q V) (bcCone q V) (isLimitBcCone q V)
    (π ⁻¹ᵁ O) (π ⁻¹ᵁ O')
    (QuasiCompact.isCompact_preimage (f := π) _ O.2 (TopologicalSpace.NoetherianSpace.isCompact _))
    (QuasiCompact.isCompact_preimage (f := π) _ O'.2 (TopologicalSpace.NoetherianSpace.isCompact _))
    (by
      have e : (bcCone q V).π.app s ≫ π = pullback.fst q _ := bcMap_fst _ _
      rw [key, ← Set.preimage_comp, ← TopCat.coe_comp, ← Scheme.Hom.comp_base, e]
      exact h)
  refine ⟨Algebra.adjoin k (i.unop : Set V), Subalgebra.fg_adjoin_finset _, ?_⟩
  have e : (bcDiagram q V).map f ≫ π = pullback.fst q _ := bcMap_fst _ _
  rw [key, ← Set.preimage_comp, ← TopCat.coe_comp, ← Scheme.Hom.comp_base, e] at hi
  exact hi
end GlobalTheory.CompanionTheory.Ar.Approx
