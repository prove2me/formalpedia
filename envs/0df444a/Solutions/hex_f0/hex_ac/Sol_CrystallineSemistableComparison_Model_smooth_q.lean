-- Prove2me | solution 1 for CrystallineSemistableComparison.Model.smooth_q
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T10:43:57.976573+00:00
-- url     : https://prove2.me/submissions/1d037a25-fdfe-42ed-b7d7-dc4382661f42

import Mathlib
import Definitions.hex_93.hex_af.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_SmoothGaloisGeometry_CompSm
import Definitions.hex_f4.hex_36.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_SmoothGaloisGeometry_SmoothSndOfIsStrictlySemistable
import Definitions.hex_7e.hex_f1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_SmoothGaloisGeometry_SsModelAlgebraMapInjective
import Definitions.hex_53.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SemistableGenericFibreLocalizationStatement
import Definitions.hex_cb.hex_c6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_SmoothGaloisGeometry_CompGood
import Theorems.hex_c7.hex_8d.Thm_CrystallineSemistableComparison_OK_away
import Theorems.hex_5e.hex_fd.Thm_CrystallineSemistableComparison_OK_dvr
import Theorems.hex_eb.hex_17.Thm_CrystallineSemistableComparison_smooth_snd_of_isStrictlySemistable
import Theorems.hex_55.hex_4d.Thm_GlobalTheory_T_semistable_generic_fibre_localization


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
open CrystallineSemistableComparison
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace CrystallineSemistableComparison
namespace Model
theorem _root_.solution [FiniteDimensional ℚ_[l] K] (M : Model l K) (hM : M.Good) : Smooth M.q := by
  obtain ⟨-, ϖ, hϖ, hss⟩ := hM
  have := OK_away hϖ
  have := OK_dvr (l := l) (K := K)
  exact smooth_snd_of_isStrictlySemistable ϖ M.p hss
    (fun m r h1 h2 ↦ GlobalTheory.T.semistable_generic_fibre_localization (OK l K) ϖ hϖ m r h1 h2 K)
end Model
end CrystallineSemistableComparison
