-- Prove2me | Theorems.hex_0a.hex_5f.Thm_GlobalTheory_Dec_PsiEig_hasDerivAt_slice
-- name    : GlobalTheory.Dec.PsiEig.hasDerivAt_slice
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:08:23.411777+00:00
-- url     : https://prove2.me/theorems/0a5fab01-9874-5eee-9dfe-c6a395a4e214
-- title:
--   Psi Eig: has Deriv At slice
-- statement:
--   The Psi Eig construction uses the has Deriv At slice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/PsiEntriesCentreEigenfunctionsDiscreteSeries.lean#L356-L362
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/PsiEntriesCentreEigenfunctionsDiscreteSeries.lean#L356-L362

import Mathlib
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_cc.hex_7a.Def_Formalism_RealPlaceAnalysis_QuotientSettingHolds
import Definitions.hex_bd.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PhiCentreEigenfunctionDiscreteSeriesStatement
import Definitions.hex_38.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiRestrictionHolomorphicNearOneStatement
import Definitions.hex_55.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiEntriesRealAnalyticStatement
import Definitions.hex_b4.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiEntriesCentreEigenfunctionsDiscreteSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ContDiff
noncomputable section
open GlobalTheory GlobalTheory.Dec GlobalTheory.Dec.PsiEig
variable {n : ℕ}
local notation "Mt" => Matrix (Fin n) (Fin n) ℂ
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem GlobalTheory.Dec.PsiEig.hasDerivAt_slice {G : (Mt × Mt) × Mt → ℂ} (hG : AnalyticOnNhd ℂ G (Om3 n)) (p : Mt × Mt)
    (z X : Mt) (s : ℂ) (hs : (p, z * NormedSpace.exp (s • X)) ∈ Om3 n) :
    HasDerivAt (fun t : ℂ => G (p, z * NormedSpace.exp (t • X)))
      (Dz X G (p, z * NormedSpace.exp (s • X))) s := by sorry
