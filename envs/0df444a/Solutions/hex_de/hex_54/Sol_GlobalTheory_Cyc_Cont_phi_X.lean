-- Prove2me | solution 1 for GlobalTheory.Cyc.Cont.phi_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T06:17:51.026481+00:00
-- url     : https://prove2.me/submissions/c6ce441e-6a29-4edc-a08a-f1bc56b73ece

import Mathlib
import Definitions.hex_30.hex_31.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemEurOfTeichmullerSeries
import Definitions.hex_f8.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GeomSumOneAddPrime
import Definitions.hex_4a.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvariantBasis
import Definitions.hex_98.hex_71.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicFrobeniusSystemContinuationOpenDisc
import Theorems.hex_c8.hex_1c.Thm_GlobalTheory_Cyc_act_nat_X


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Cyc PowerSeries
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.Cont
variable (l : ℕ) [hl : Fact l.Prime]
namespace GlobalTheory.Cyc.Cont
theorem _root_.solution (O : Type) [CommRing O] [Algebra ℤ_[l] O] : phi l O X = (1 + X : O⟦X⟧) ^ l - 1 :=
  act_nat_X l O l
end GlobalTheory.Cyc.Cont
