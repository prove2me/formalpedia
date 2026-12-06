-- Prove2me | Theorems.hex_3b.hex_48.Thm_GlobalTheory_TateChiQ_tate_chiQ
-- name    : GlobalTheory.TateChiQ.tate_chiQ
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:39:46.470285+00:00
-- url     : https://prove2.me/theorems/3b4815fb-d8c2-577a-af85-2cfc1e670660
-- title:
--   Tate Chi Q: tate chi Q
-- statement:
--   The Tate Chi Q construction uses the tate chi Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TateNoTwistedInvariantsComplexPadic.lean#L245-L255
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TateNoTwistedInvariantsComplexPadic.lean#L245-L255

import Mathlib
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_2c.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDeRhamFilGradedSymbolToTateTwist
import Definitions.hex_07.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyThetaDeRhamFilZeroConcretePeriod
import Definitions.hex_9e.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfTateTwistInvariantFiniteExtension
import Definitions.hex_b7.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_NormOfVOne
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_29.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateNoTwistedInvariantsComplexPadic
import Theorems.hex_c3.hex_1d.Thm_P2M_GlobalTheory_MemLoc_TateTwist__C_algebraMap_2466d7673880

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.TateChiQ
open GlobalTheory.MemLoc.TateTwist (σC_algebraMap)

theorem GlobalTheory.TateChiQ.tate_chiQ : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P), LocTied l P AI → ∀ (K : FinExt l) (m : ℤ), m ≠ 0 → ∀ x : ℂ_[l], (∀ g : ↥(GK K), Per.σC (g : GQ l) x = ((((P.χQ (g : GQ l)) ^ m : ℚ_[l]ˣ) : ℚ_[l]) : ℂ_[l]) * x) → x = 0 := by sorry
