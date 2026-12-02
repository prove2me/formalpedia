-- Prove2me | solution 1 for CrystallineSemistableComparison.compGood
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T11:35:36.391101+00:00
-- url     : https://prove2.me/submissions/b986b8a9-8ce0-4cea-8581-2cc8b123210f

import Mathlib
import Definitions.hex_93.hex_af.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_SmoothGaloisGeometry_CompSm
import Definitions.hex_f4.hex_36.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_SmoothGaloisGeometry_SmoothSndOfIsStrictlySemistable
import Definitions.hex_7e.hex_f1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_SmoothGaloisGeometry_SsModelAlgebraMapInjective
import Definitions.hex_53.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SemistableGenericFibreLocalizationStatement
import Definitions.hex_cb.hex_c6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_SmoothGaloisGeometry_CompGood
import Theorems.hex_f0.hex_ac.Thm_CrystallineSemistableComparison_Model_smooth_q
import Theorems.hex_91.hex_aa.Thm_CrystallineSemistableComparison_Model_good_sub
import Theorems.hex_3f.hex_1b.Thm_CrystallineSemistableComparison_Model_noetherianSpace
import Theorems.hex_04.hex_07.Thm_CrystallineSemistableComparison_compM_of
import Theorems.hex_fd.hex_b2.Thm_CrystallineSemistableComparison_good_flat
import Theorems.hex_c0.hex_9c.Thm_CrystallineSemistableComparison_good_isLocallyNoetherian
import Theorems.hex_98.hex_20.Thm_CrystallineSemistableComparison_good_isNormalScheme
import Theorems.hex_f0.hex_94.Thm_CrystallineSemistableComparison_isOpenImmersion_gen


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
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (K : IntermediateField ℚ_[l] (PadicAlgCl l)) [FiniteDimensional ℚ_[l] K],
    CompM (Model.Good (l := l) (K := K)) := by
  intro l _ K _
  refine compM_of _ isOpenImmersion_gen (fun M hM U hU ↦ M.good_sub hM U hU) (fun M hM ↦ M.noetherianSpace hM) ?_
  intro M hM
  have := good_flat M hM
  exact ⟨good_isNormalScheme M hM, good_isLocallyNoetherian M hM, Flat.generalizingMap M.p, M.smooth_q hM⟩
end CrystallineSemistableComparison
