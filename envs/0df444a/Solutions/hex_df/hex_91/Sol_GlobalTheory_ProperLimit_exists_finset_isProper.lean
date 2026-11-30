-- Prove2me | solution 1 for GlobalTheory.ProperLimit.exists_finset_isProper
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:17:29.653022+00:00
-- url     : https://prove2.me/submissions/ab32b0e1-fcf9-4b2d-9565-8afd8d8b8ae7

import Mathlib
import Definitions.hex_d2.hex_77.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFgIsSeparated
import Definitions.hex_20.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsProperOfPowerSeriesArcsOverAlgClosed
import Definitions.hex_51.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniversallyClosedOfIsClosedRange
import Theorems.hex_e3.hex_ec.Thm_GlobalTheory_ProperLimit_isLocallyClosed_range
import Theorems.hex_ef.hex_ea.Thm_GlobalTheory_ProperLimit_universallyClosed_snd_iff
import Theorems.hex_03.hex_af.Thm_GlobalTheory_ProperLimit_hasCover_univ
import Theorems.hex_10.hex_d5.Thm_GlobalTheory_SpreadSep_exists_isClosed_preimage_diff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.ProperLimit
open GlobalTheory.Spread GlobalTheory.SpreadSep
namespace GlobalTheory.ProperLimit
theorem _root_.solution (k V : Type) [CommRing k] [IsNoetherianRing k] [CommRing V]
    [Algebra k V] {X : Scheme.{0}} (p : X ⟶ Sp k) [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]
    [UniversallyClosed (pullback.snd p (spMap (algebraMap k V)))] :
    ∃ s : Finset V, IsProper (pullback.snd p (spMap (algebraMap k (Algebra.adjoin k (s : Set V))))) := by
  classical
  obtain ⟨Y, P, π₀, q₀, q, _, _, _, w, H⟩ := hasCover_univ p
  replace H := fun y => H y trivial
  have : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian q
  have : CompactSpace P := QuasiCompact.compactSpace_of_compactSpace q
  have : IsNoetherian P := {}
  obtain ⟨U, Z, hU, hZ, eΔ⟩ := isLocallyClosed_range H
  let s : (Finset V)ᵒᵖ := .op ∅
  let π : (bcDiagram q V).obj s ⟶ P := pullback.fst q _
  have : QuasiCompact π := inferInstanceAs (QuasiCompact (pullback.fst q _))
  let O : P.Opens := ⟨U, hU⟩
  let O' : P.Opens := ⟨Zᶜ, hZ.isOpen_compl⟩
  have key : ((π ⁻¹ᵁ O : Set _) \ (π ⁻¹ᵁ O' : Set _)) = π ⁻¹' Set.range q₀ := by
    rw [eΔ]
    ext x
    change π x ∈ U ∧ ¬ π x ∉ Z ↔ π x ∈ U ∧ π x ∈ Z
    rw [not_not]
  obtain ⟨j, f, hj⟩ := exists_isClosed_preimage_diff (bcDiagram q V) (bcCone q V) (isLimitBcCone q V)
    (π ⁻¹ᵁ O) (π ⁻¹ᵁ O')
    (QuasiCompact.isCompact_preimage (f := π) _ O.2 (TopologicalSpace.NoetherianSpace.isCompact _))
    (QuasiCompact.isCompact_preimage (f := π) _ O'.2 (TopologicalSpace.NoetherianSpace.isCompact _))
    (by
      have e : (bcCone q V).π.app s ≫ π = pullback.fst q _ := bcMap_fst _ _
      rw [key, ← Set.preimage_comp, ← TopCat.coe_comp, ← Scheme.Hom.comp_base, e]
      exact (universallyClosed_snd_iff w H _).mp ‹_›)
  have e : (bcDiagram q V).map f ≫ π = pullback.fst q _ := bcMap_fst _ _
  rw [key, ← Set.preimage_comp, ← TopCat.coe_comp, ← Scheme.Hom.comp_base, e] at hj
  have := (universallyClosed_snd_iff w H _).mpr hj
  exact ⟨j.unop, { }⟩
end GlobalTheory.ProperLimit
