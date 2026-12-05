-- Prove2me | Theorems.hex_1a.hex_98.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_Shell_max_le_product_bound
-- name    : PositivityTheory.SiegelWeilFormula.SwLocFin.Shell.max_le_product_bound
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T23:13:12.55073+00:00
-- url     : https://prove2.me/theorems/1a98da35-fc91-5367-9e9e-09b5155ab6d7
-- title:
--   Shell: max le product bound
-- statement:
--   The Shell construction uses the max le product bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalCharacterIntegrals/SetIntegralCharEqZero.lean#L197-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalCharacterIntegrals/SetIntegralCharEqZero.lean#L197-L207

import Definitions.hex_51.hex_ce.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_MeasurePreservingOfAddEquiv
import Definitions.hex_db.hex_51.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_ShellInv
import Definitions.hex_a7.hex_ee.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_ShellNu
import Definitions.hex_b4.hex_28.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_SetIntegralCharEqZero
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

theorem PositivityTheory.SiegelWeilFormula.SwLocFin.Shell.max_le_product_bound {Cm Cs a β t1 t2 t3 : ℝ} (hCm : 0 ≤ Cm) (hCs : 0 ≤ Cs) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hb : 0 ≤ β) (h1 : t1 ≤ Cm * (Cs * a) * β) (h2 : t2 ≤ Cm * β * a) (h3 : t3 ≤ Cm * t1 * a) :
    max (max t1 t2) t3 ≤ (Cm * Cs + Cm + Cm * Cm * Cs) * a * β := by sorry
