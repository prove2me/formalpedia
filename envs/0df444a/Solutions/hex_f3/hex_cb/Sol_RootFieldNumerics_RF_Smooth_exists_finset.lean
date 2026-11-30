-- Prove2me | solution 1 for RootFieldNumerics.RF.Smooth.exists_finset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:48:04.182829+00:00
-- url     : https://prove2.me/submissions/00b53f54-c28b-4ed5-9634-2147b1a458b6

import Definitions.hex_c9.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemOfAevalEqZero
import Definitions.hex_50.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsPlaceWeightConjInvariantStatement
import Definitions.hex_07.hex_28.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HodgeIPIffHodgeFormConj
import Definitions.hex_ba.hex_ba.Def_Development_WeilBound_CoreStatements_FlagImmersions_ExistsUnitMetric

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.UnitChart
open RootFieldNumerics RootFieldNumerics.RF RootFieldNumerics.RF.Smooth
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]
namespace RootFieldNumerics.RF.Smooth
theorem _root_.solution {T : Type} (z : T → (Σ k, J k) → ℂ) (f : T → MRing J) (h : ∀ t, evC (z t) (f t) ≠ 0) :
    ∃ s : Finset T, ∀ t, ∃ t' ∈ s, evC (z t) (f t') ≠ 0 := by
  classical
  have hc : IsCompactElement (⨆ t, Ideal.span {f t}) :=
    (Submodule.fg_iff_compact _).1 (IsNoetherian.noetherian _)
  obtain ⟨s, hs⟩ := CompleteLattice.IsCompactElement.exists_finset_of_le_iSup _ hc
    (fun t => Ideal.span {f t}) le_rfl
  refine ⟨s, fun t => ?_⟩
  by_contra hno
  push_neg at hno
  let φ : MRing J →+* ℂ := (MvPolynomial.eval (z t)).comp (MvPolynomial.map (Int.castRingHom ℂ))
  have hle : (⨆ t' ∈ s, Ideal.span {f t'}) ≤ RingHom.ker φ :=
    iSup₂_le fun t' ht' => (Ideal.span_singleton_le_iff_mem _).2 (RingHom.mem_ker.2 (hno t' ht'))
  have hmem : f t ∈ RingHom.ker φ :=
    hle (hs (Ideal.mem_iSup_of_mem t (Ideal.mem_span_singleton_self _)))
  exact h t (RingHom.mem_ker.1 hmem)
end RootFieldNumerics.RF.Smooth
