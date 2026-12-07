-- Prove2me | solution 1 for PositivityTheory.ThKW.cutDet_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:23:28.966012+00:00
-- url     : https://prove2.me/submissions/66602972-46b1-46af-8f8a-ba85813d5cdf

import Definitions.hex_f0.hex_2b.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_AutTrace
import Definitions.hex_8d.hex_65.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_AutReal
import Definitions.hex_ca.hex_58.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_AutEta
import Definitions.hex_3d.hex_12.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_AutProd
import Definitions.hex_5c.hex_a3.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_AutGen
import Definitions.hex_98.hex_2d.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_AutSubst
import Definitions.hex_d4.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDistributionInvariantRationalTarget
import Definitions.hex_bf.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicPointEqRealMulFiniteBothOrdersStatement
import Definitions.hex_b5.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFunctionHeisenbergInvariantStatement
import Definitions.hex_75.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFormRealCoordinateMatrixHermitianDetNeZStatement
import Definitions.hex_09.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealCoordinateActionUnitaryPreservesHermitianForStatement
import Definitions.hex_e8.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRealChartAdeleTensorAdmissibleCMBaseStatement
import Definitions.hex_80.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardTraceAddCharIsStandardCharOfAdmissibleCMStatement
import Definitions.hex_99.hex_64.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_IsScalarOneOfComm
import Theorems.hex_95.hex_a8.Thm_PositivityTheory_ThKW_cutRat_val
import Theorems.hex_9e.hex_e3.Thm_Formalism_IndefR_Bridge_ClassPres_det_ne
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_56.hex_50.Thm_GlobalTheory_SplitDetCharF_cutDet_val
import Theorems.hex_e8.hex_3c.Thm_GlobalTheory_SplitDetCharacter_cutDet_val
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Topology Kronecker ComplexOrder Classical
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Matrix
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF MeasureTheory GlobalTheory.FinWeil GlobalTheory.FinLatF GlobalTheory.RealWeilF GlobalTheory.WeilPartsF
open PositivityTheory PositivityTheory.ThKW
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {B : Base F E} {nS nT : ℕ} {JS : Matrix (Fin nS) (Fin nS) E} {JT : Matrix (Fin nT) (Fin nT) E}
  {ξ₀ : E} {θ : InfinitePlace F → (Ainf F ⊗[F] E →+* ℂ)} {ι : (InfinitePlace F → ℂ) →+ AEF F E}
  {Λ : Submodule (𝓞 E) (Matrix (Fin nT) (Fin nS) E)} {hc : HeisClosedF σ JS JT ξ₀ B.ψ} {w : 𝓞 E} {lam : ℕ →* ℂ}
  {Om : GAF σ JS × GAF σ JT →* Module.End ℂ (thetaSubF σ JS JT ξ₀ B.ψ)}
  {s : Matrix (IxF F nS nT) (IxF F nS nT) ℂ}
variable {η : (AEF F E)ˣ →* Circle} {ε : AEF F E} {of oi : GAF σ JS × GAF σ JT →* Module.End ℂ (WOF F E nS nT → ℂ)}
namespace PositivityTheory.ThKW
theorem _root_.solution {n : ℕ} {J : Matrix (Fin n) (Fin n) E} (hJ : IsHermND σ J) {g : GAF σ J} {a} (h : IsRatF σ J g a)
    (x : AEF F E) (hx : x * x = x) : GlobalTheory.SplitDetCharF.cutDet σ J x hx g = cutRat x hx (Units.mk0 _ (h.det_ne hJ)) :=
  Units.ext (by
    rw [GlobalTheory.SplitDetCharF.cutDet_val, cutRat_val, show mtF σ J g = _ from h, Units.val_mk0, RingHom.map_det]
    rfl)
end PositivityTheory.ThKW
