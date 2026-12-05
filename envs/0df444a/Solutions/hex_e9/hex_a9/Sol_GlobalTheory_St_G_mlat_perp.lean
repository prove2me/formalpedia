-- Prove2me | solution 1 for GlobalTheory.St.G.mlat_perp
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:06:53.70976+00:00
-- url     : https://prove2.me/submissions/85df383a-dd94-461b-a3c9-5852052c89a1

import Mathlib
import Definitions.hex_a9.hex_84.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LevelMatchIff
import Definitions.hex_66.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FrLink
import Definitions.hex_d2.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MiddleLatticeSelfDualAnisotropicPairingStatement
import Definitions.hex_fe.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryDatumLevelPrimeSplitDegreeGramFactsStatement
import Definitions.hex_ef.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrthogonalHyperbolicFrameAnisotropicMemSpanTransStatement
import Definitions.hex_93.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianDualVectorNormInvNotMemLocalStatement
import Definitions.hex_69.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TransportedColumnLatticeHasLevelAndDualGenerator
import Theorems.hex_84.hex_b5.Thm_GlobalTheory_St_G_mlat_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St GlobalTheory.St.G
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.St GlobalTheory.St.G
variable {D : D7} {X : HidaSetting D} {u : D.what₂.Word} {wt : (VS D).V ≃ₗ[D.host.E] (VS D).V}
theorem solution (hW : WittX X u wt) (j : Fin (D.R.N 0)) :
    (∀ a, (VS D).hT (X.eX a) (qFr wt j) = 0 ∧ (VS D).hT (X.fY a) (qFr wt j) = 0) ∧
      (VS D).hT (X.zu u) (qFr wt j) = 0 := by
  refine ⟨fun a => ⟨?_, ?_⟩, ?_⟩
  · rw [← hW.1, hW.2.1, mlat_symm]; simp [qFr, xFr, (D.sp.hyp_orthX a _).1]
  · rw [← hW.1, hW.2.2.1, mlat_symm]; simp [qFr, xFr, (D.sp.hyp_orthX a _).2]
  · rw [← hW.1, hW.2.2.2, mlat_symm]
    simp only [qFr, LinearEquiv.apply_symm_apply, xFr, D7.zmOf, map_smul, map_smulₛₗ]
    simp [D.sp.zm_orth]
