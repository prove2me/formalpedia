-- Prove2me | solution 1 for Formalism.BasicNotions.CmpTie.Incl.eq_toBdR_of_isCrisDRF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T09:50:03.64864+00:00
-- url     : https://prove2.me/submissions/058978b0-8e45-4dec-b21a-fee27c1691e9

import Definitions.hex_40.hex_1d.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_ContinuousToBdRPlus
import Definitions.hex_99.hex_6a.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_IsCrisDRAToBdRPlusIff
import Definitions.hex_a7.hex_eb.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_Bridge
import Theorems.hex_6b.hex_68.Thm_Formalism_BasicNotions_CmpTie_Incl_eval_eq_of_isCrisDRF
import Theorems.hex_df.hex_fb.Thm_Formalism_BasicNotions_CmpTie_Incl_isCrisDRA_toBdRPlus_iff
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_PAdicHodge_IsAdicSum_congr
import Theorems.hex_20.hex_40.Thm_Reformulated_AutPerF_Acris_ext_eval
import Theorems.hex_97.hex_4c.Thm_Reformulated_AutPerF_BdRPlus_ext_eval


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.CmpTie Formalism.BasicNotions.CmpTie.Incl
open Reformulated.AutPerF Ideal
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [Fact ¬IsUnit (p : R)]
  [IsAdicComplete (span {(p : R)}) R] [IsDomain R] [ValuationRing R] [CharZero R]
  [IsAlgClosed (FractionRing R)]
namespace Formalism.BasicNotions.CmpTie.Incl
theorem _root_.solution {f : Bcris p R →+* BdR p R} (hf : IsCrisDRF f) : f = Bcris.toBdR p R := by
  rw [← isCrisDRA_toBdRPlus_iff]
  intro x
  obtain ⟨N0, hN0⟩ := hf.bdd 0
  obtain ⟨y, -, hy, -⟩ := hN0 x
  rw [hy]
  congr 1
  exact BdRPlus.ext_eval fun n => eval_eq_of_isCrisDRF hf x y hy n
end Formalism.BasicNotions.CmpTie.Incl
