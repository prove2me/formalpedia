-- Prove2me | solution 1 for UpperTheory.Lit.Full.EmbCusp.exists_central
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T22:53:55.611477+00:00
-- url     : https://prove2.me/submissions/5515d269-9779-4110-8cd8-6305dcda1adf

import Mathlib
import Definitions.hex_3b.hex_85.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_FirstIn
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_ec.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LanglandsClassificationCuspidalSupport
import Definitions.hex_ce.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LanglandsDistinctCuspidalPairEmbedding
import Definitions.hex_1d.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalMultiplicityProductZero
import Definitions.hex_19.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsEmbeddingParIndOfJacquetNontrivial
import Definitions.hex_71.hex_22.Def_GroundTheory_AutomorphicForms_CuspidalSplittingIsotypic
import Definitions.hex_c7.hex_7a.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_ExistsJacQuot
import Theorems.hex_be.hex_55.Thm_GlobalTheory_Dec_IsZEigen_smooth
import Theorems.hex_6b.hex_39.Thm_GlobalTheory_Dec_IsZFinite_smooth
import Theorems.hex_d6.hex_dd.Thm_GlobalTheory_LocGL_exists_smooth_hasCentralChar
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult UpperTheory.Lit.Cas UpperTheory.Lit.Red
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Full UpperTheory.Lit.Full.EmbCusp
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace UpperTheory.Lit.Full.EmbCusp
theorem _root_.solution (y : IrrGL k) :
    ∃ c : GL (Fin y.1) k → ℂ, GroundTheory.Automorphic.Parabolic.HasCentralChar y.rep c := by
  have h := exists_smooth_hasCentralChar (k := k) (n := Fin y.1) (π := y.rep) y.2.rep.smooth y.2.rep.irr
  obtain ⟨ω, -, hω⟩ := h
  have hex : ∀ z : GL (Fin y.1) k, ∃ c : ℂ, z ∈ Subgroup.center (GL (Fin y.1) k) →
      ∀ v, y.rep z v = c • v := by
    intro z
    by_cases hz : z ∈ Subgroup.center (GL (Fin y.1) k)
    · have hz' := hz
      rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hz'
      obtain ⟨t, rfl⟩ := hz'
      exact ⟨ω t, fun _ => hω t⟩
    · exact ⟨0, fun h => absurd h hz⟩
  choose c hc using hex
  exact ⟨c, hc⟩
end UpperTheory.Lit.Full.EmbCusp
