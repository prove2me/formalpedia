-- Prove2me | solution 1 for GlobalTheory.AdjDatumMove.fin_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:28:14.317396+00:00
-- url     : https://prove2.me/submissions/f5e7e094-05d5-46e3-a793-85284cf8595b

import Mathlib
import Definitions.hex_34.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDetInt
import Definitions.hex_7b.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdjointHalfDatumStabilizerPairMove
import Theorems.hex_09.hex_52.Thm_GlobalTheory_AdjDatumMove_frGL_move
import Theorems.hex_25.hex_8b.Thm_GlobalTheory_VecInv_finE_val


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.VecInv
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.AdjDatumMove
variable {D : D7}
namespace GlobalTheory.AdjDatumMove
theorem _root_.solution (V : HSp D) (β : GL (Fin V.rank) (Lev.EAf D)) {g : GA D V}
    {y : GL (Fin V.rank) (Formalism.L2.Herm.intAf D.host.F D.host.E)} (hy : frGL β y = finE V g) :
    (β⁻¹).val * (Formalism.L2.Theta.mt V g).map (toEAf D) = (intGL _ _ _ y).val * (β⁻¹).val ∧
      (Formalism.L2.Theta.mt V g).map (toEAf D) * β.val = β.val * (intGL _ _ _ y).val := by
  obtain ⟨h1, h2⟩ := frGL_move β y
  rw [hy] at h1 h2
  have e1 := congrArg Units.val h1
  have e2 := congrArg Units.val h2
  rw [Units.val_mul, Units.val_mul] at e1 e2
  have f := GlobalTheory.VecInv.finE_val V g
  exact ⟨(congrArg (fun M => (β⁻¹).val * M) f).symm.trans e1, (congrArg (fun M => M * β.val) f).symm.trans e2⟩
end GlobalTheory.AdjDatumMove
