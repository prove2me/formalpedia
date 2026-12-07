-- Prove2me | Theorems.hex_07.hex_93.Thm_GlobalTheory_PMonII_sh_le_sh_nsmul
-- name    : GlobalTheory.PMonII.sh_le_sh_nsmul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:45:27.453739+00:00
-- url     : https://prove2.me/theorems/07939297-dd58-5111-8590-a78f70f8ecfa
-- title:
--   PMon II: sh le sh nsmul
-- statement:
--   The PMon II construction uses the sh le sh nsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsNonzeroFrobVectorResidueZero.lean#L18-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsNonzeroFrobVectorResidueZero.lean#L18-L37

import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_90.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FiltrationZeroMembership
import Definitions.hex_db.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ImportsAlt
import Definitions.hex_8d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBcrisPlusSeriesWithThetaResiduesStatement
import Definitions.hex_f9.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UntiltFrobeniusSeriesLinearIndependentOfFirstTerStatement
import Definitions.hex_50.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSortedNormalizedOrthBasisComplexPAdicStatement
import Definitions.hex_51.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsOrthogonalFamilyResidueZerosStatement
import Definitions.hex_6f.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BcrisPlusFrobeniusStableSubringInFilZero
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_d0.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNonzeroFrobVectorResidueZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon TensorProduct
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PMonII
open GlobalTheory.PSer

theorem GlobalTheory.PMonII.sh_le_sh_nsmul {l : ℕ} [Fact l.Prime] (y : Formalism.Per.Fl l) (n : ℕ) (hn : ¬ l ∣ n) :
    ‖sh y‖ ≤ ‖sh (n • y)‖ := by sorry
