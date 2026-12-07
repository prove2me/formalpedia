-- Prove2me | solution 1 for GlobalTheory.DblKInfFin.op_dOp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:54:29.831517+00:00
-- url     : https://prove2.me/submissions/cf8077cd-34cb-4939-8e5a-3179c822b218

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_44.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAut
import Definitions.hex_ba.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegFamOfContinuousAt
import Definitions.hex_72.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoxC
import Definitions.hex_69.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DOpMemDStep
import Definitions.hex_59.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActsDIffDOp
import Definitions.hex_e5.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchOperatorCompactUnitaryW
import Definitions.hex_75.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialFockSpaceStableArchimedeanMaximalCompa
import Definitions.hex_59.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockVacuaSpanFiniteDimensionalDualPair
import Definitions.hex_fd.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalArchimedeanSchwartzFockOperator
import Definitions.hex_ce.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingPairUnfoldingOrbit
import Theorems.hex_79.hex_27.Thm_GlobalTheory_DblKInfFin_actsD_mul
import Theorems.hex_c2.hex_ef.Thm_GlobalTheory_KInfPol_at_mul_right
import Theorems.hex_b0.hex_be.Thm_GlobalTheory_ThK_EvAt0_PolD_at_mul_right
import Theorems.hex_be.hex_53.Thm_GlobalTheory_ThK_EvAt0_PolEv_actsD_iff_dOp
import Theorems.hex_f2.hex_b3.Thm_GlobalTheory_ThK_EvAt0_PolEv_arc_liftA
import Theorems.hex_a3.hex_74.Thm_GlobalTheory_ThK_EvAt0_PolEv_at_symm
import Theorems.hex_95.hex_0a.Thm_GlobalTheory_VacAny_at_mul_right
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling GlobalTheory.ThK.DblKer
open GlobalTheory.DblDatum
noncomputable section
open GlobalTheory GlobalTheory.DblKInfFin
open GlobalTheory.ThK.EvAt0.PolD Formalism.BasicNotions.TH GlobalTheory.RealLift GlobalTheory.KInfPol
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n d : ℕ} {X : Spc F E n} {W : Spc F E d}
namespace GlobalTheory.DblKInfFin
theorem _root_.solution {ψ : AddChar (AF F) ℂ} (hψ : IsStd ψ) {M : Model σ X W} {χX χW : Chr F E} {om : Rep σ X W}
    (hw : M.IsWeil ψ χX χW om) (k : UA σ W.J) (A : SInf F (Fin n × Fin d) →ₗ[ℂ] SInf F (Fin n × Fin d))
    (hA : ∀ f : SInf F (Fin n × Fin d), Acts (evI F) (om (1, k)) ⇑f ⇑(A f))
    (a b : Fin n × Fin d → mixedEmbedding.mixedSpace F) :
    ∃ a' b' : Fin n × Fin d → mixedEmbedding.mixedSpace F, ∀ f, A (dOp a b f) = dOp a' b' (A f) := by
  have hu := GlobalTheory.ThK.EvAt0.PolEv.at_symm M a b
  refine ⟨_, _, fun f => (GlobalTheory.ThK.EvAt0.PolEv.actsD_iff_dOp hψ M _ (GlobalTheory.KInfPol.at_mul_right hu (mat k)ᵀ) _ _).1
    (actsD_mul hψ hw k A hA _ hu f _ ?_)⟩
  refine (GlobalTheory.ThK.EvAt0.PolEv.actsD_iff_dOp hψ M _ hu _ _).2 ?_
  rw [LinearEquiv.apply_symm_apply, GlobalTheory.ThK.EvAt0.PolEv.arc_liftA, GlobalTheory.ThK.EvAt0.PolEv.arc_liftA]
end GlobalTheory.DblKInfFin
