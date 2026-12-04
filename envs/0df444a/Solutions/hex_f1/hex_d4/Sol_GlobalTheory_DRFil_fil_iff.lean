-- Prove2me | solution 1 for GlobalTheory.DRFil.fil_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T09:48:13.721974+00:00
-- url     : https://prove2.me/submissions/6411f12c-0226-479f-9d87-9691e101eb2d

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_fb.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CLTateInvariantsFiniteExtensionMem
import Definitions.hex_9e.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfTateTwistInvariantFiniteExtension
import Definitions.hex_07.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyThetaDeRhamFilZeroConcretePeriod
import Definitions.hex_38.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFinExt
import Definitions.hex_66.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamDieudonneSpansTensorDeRhamPeriodsStatement
import Definitions.hex_05.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamComparisonIsFiltered

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct
open scoped Formalism.Per
open GlobalTheory GlobalTheory.DRFil
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P}
namespace GlobalTheory.DRFil
theorem _root_.solution (K K' : FinExt l) (a : ℤ) (x : P.R.BdR) :
    x ∈ (P.PD K).Fil a ↔ x ∈ (P.PD K').Fil a := by
  rw [← SetLike.mem_coe, P.PD_Fil K K' a, SetLike.mem_coe]
end GlobalTheory.DRFil
