-- Prove2me | solution 1 for GlobalTheory.TateFilQuot.tate_fil_quot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T16:11:59.561927+00:00
-- url     : https://prove2.me/submissions/8e1e3f59-dddc-4143-84ae-2d707b1b8f71

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_76.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamDieudonneSpansTensorDeRhamPeriods
import Definitions.hex_05.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamComparisonIsFiltered
import Definitions.hex_d3.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateDeRhamFiltrationQuotientInvariants
import Theorems.hex_26.hex_71.Thm_GlobalTheory_TateFilQuot_tied_invariant_mod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
open scoped Formalism.Per
open GlobalTheory GlobalTheory.TateFilQuot
open GlobalTheory.DRFil
namespace GlobalTheory.TateFilQuot
theorem _root_.solution : ∀ D : D7, Formalism.MainNotions.LocalSituation.adm5 D := by
  intro D l _ K LL _ _ _ O _ _ hO A hA a b z hz hg
  haveI := hO.2.1
  exact tied_invariant_mod l (D.loc l) (D.locA l) (D.locT l) K LL A.V A.ρ hA a b z hz hg
end GlobalTheory.TateFilQuot
