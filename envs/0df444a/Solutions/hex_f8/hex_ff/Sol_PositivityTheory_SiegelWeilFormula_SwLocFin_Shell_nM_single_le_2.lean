-- Prove2me | solution 2 for PositivityTheory.SiegelWeilFormula.SwLocFin.Shell.nM_single_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:50:00.84949+00:00
-- url     : https://prove2.me/submissions/c5d431bb-8ff1-4d1c-9030-e653185ea997

import Definitions.hex_51.hex_ce.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_MeasurePreservingOfAddEquiv
import Definitions.hex_db.hex_51.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_ShellInv
import Definitions.hex_a7.hex_ee.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_ShellNu
import Definitions.hex_b4.hex_28.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_SetIntegralCharEqZero
import Theorems.hex_36.hex_10.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_nA_nonneg
import Theorems.hex_4f.hex_4f.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_nA_zero
import Theorems.hex_8d.hex_59.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_nM_le_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.SwLocFin
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc PositivityTheory.SiegelWeilFormula.Gen Filter Topology
open scoped TensorProduct Matrix
open PositivityTheory.SiegelWeilFormula.SwLocFin.Shell
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {v : HeightOneSpectrum (𝓞 F)} {σ : E →ₐ[F] E}
namespace PositivityTheory.SiegelWeilFormula.SwLocFin.Shell
theorem _root_.solution {p q : ℕ} (i : Fin p) (j : Fin q) (w : Fv F v ⊗[F] E) :
    nM v (Matrix.single i j w) ≤ nA v w := by
  refine (nM_le_iff (nA_nonneg w)).2 fun i' j' => ?_
  by_cases h : i = i' ∧ j = j'
  · rw [Matrix.single_apply, if_pos h]
  · rw [Matrix.single_apply, if_neg h, nA_zero]; exact nA_nonneg w
end PositivityTheory.SiegelWeilFormula.SwLocFin.Shell
