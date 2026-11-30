-- Prove2me | solution 1 for PositivityTheory.HtPt.Ch.deg_le_of_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:59:18.282628+00:00
-- url     : https://prove2.me/submissions/7022a4c1-7a1e-4209-b3c1-a8fc151885ac

import Mathlib
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_08.hex_4a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GapCondExample
import Definitions.hex_b1.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_BundleDegreeEqSumValuationsStatement
import Definitions.hex_0d.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SubAndQuotientBundlesStatement
import Definitions.hex_83.hex_45.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DegreeInvariantLinearEquivStatement
import Definitions.hex_3c.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DegreeAdditiveSubQuotientStatement
import Definitions.hex_a4.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ShortExactFirstTermBundleStatement
import Definitions.hex_15.hex_77.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualLatticeDegreeNegStatement
import Definitions.hex_16.hex_8e.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_DegLeOfEquiv
import Theorems.hex_d3.hex_24.Thm_PositivityTheory_HtPt_Ch_deg_mono
import Theorems.hex_39.hex_47.Thm_GlobalTheory_T_degree_invariant_linear_equiv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Crv
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ch
namespace PositivityTheory.HtPt.Ch
theorem _root_.solution {K : Type} [Field K] {C : ACurve K} {V V' : Type} [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] [AddCommGroup V'] [Module K V'] [FiniteDimensional K V']
    {L : C.I → AddSubgroup V} {L' : C.I → AddSubgroup V'} (e : V ≃ₗ[K] V') (hL : IsBun C L)
    (hL' : IsBun C L') (h : ∀ i, ∀ x ∈ L i, e x ∈ L' i) : deg C L ≤ deg C L' := by
  obtain ⟨hM, hd⟩ := GlobalTheory.T.degree_invariant_linear_equiv K C V V' L
    (fun i => (L i).comap e.symm.toLinearMap.toAddMonoidHom) e hL (fun i x => by simp)
  rw [← hd]
  refine deg_mono K C V' _ _ hM hL' fun i y hy => ?_
  simpa using h i (e.symm y) hy
end PositivityTheory.HtPt.Ch
