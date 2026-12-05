-- Prove2me | Theorems.hex_30.hex_9a.Thm_GlobalTheory_HatLocalChart_smul_mem_hat
-- name    : GlobalTheory.HatLocalChart.smul_mem_hat
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T22:48:49.754335+00:00
-- url     : https://prove2.me/theorems/309a3bdf-8252-59e5-bb92-6ef421ffee40
-- title:
--   Hat Local Chart: smul mem hat
-- statement:
--   The Hat Local Chart construction uses the smul mem hat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsLocalMatrixChartSplitIdempotentCompletion.lean#L19-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsLocalMatrixChartSplitIdempotentCompletion.lean#L19-L42

import Mathlib
import Definitions.hex_c7.hex_e0.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RealPoints
import Definitions.hex_ef.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryLatticeSelfDualTraceForm
import Definitions.hex_a5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvolutionSphericalHeckeAnti
import Definitions.hex_0c.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPlaceHeckeDoubleCosetCardGaussBinom
import Definitions.hex_c3.hex_87.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsMatrixOfIsLattice
import Definitions.hex_1e.hex_86.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLocalMatrixChartSplitIdempotentCompletion
import Theorems.hex_4b.hex_98.Thm_GlobalTheory_AdLat_Scale_smul_mem_hat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT Formalism.L2.Pj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open NumberField
open IsDedekindDomain Formalism.L2.NTheta
open scoped Matrix
open GlobalTheory GlobalTheory.HatLocalChart
open scoped TensorProduct

theorem GlobalTheory.HatLocalChart.smul_mem_hat (D : D7) {n : ℕ} (L : Submodule (𝓞 D.host.E) (Fin n → D.host.E))
    {a : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af D.host.F ⊗[D.host.F] D.host.E} (ha : a ∈ intAE D)
    {y : Fin n → GlobalTheory.AdLat.RA D.host.F D.host.E} (hy : y ∈ GlobalTheory.AdLat.hat D.host.F (L : Set (Fin n → D.host.E))) :
    a • y ∈ GlobalTheory.AdLat.hat D.host.F (L : Set (Fin n → D.host.E)) := by sorry
