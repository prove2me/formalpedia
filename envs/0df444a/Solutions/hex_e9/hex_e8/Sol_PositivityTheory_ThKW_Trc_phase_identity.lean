-- Prove2me | solution 1 for PositivityTheory.ThKW.Trc.phase_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:04:15.143481+00:00
-- url     : https://prove2.me/submissions/623b005a-d024-4894-9ba9-96dbf93abb14

import Definitions.hex_c8.hex_6c.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_AutSer
import Definitions.hex_a4.hex_dc.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_HermitianFormRealCoordinateMatrixHermitianDetNeZ
import Definitions.hex_28.hex_ed.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilPairData_StandardTraceAddCharIsStandardCharOfAdmissibleCM
import Definitions.hex_bd.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldPoincareSeriesLatticeFourierStatement
import Definitions.hex_c8.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumOpTransversal
import Definitions.hex_ac.hex_db.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_AutTraceA
import Theorems.hex_75.hex_0d.Thm_PositivityTheory_ThKW_Trc_sgsg
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_3b.hex_69.Thm_GlobalTheory_FinLatF_symplOHF_add_self
import Theorems.hex_6e.hex_2d.Thm_GlobalTheory_FinLatF_symplOHF_skew
import Theorems.hex_e3.hex_6b.Thm_GlobalTheory_FinLatF_symplOHF_smul
import Theorems.hex_32.hex_4f.Thm_GlobalTheory_HeisDerivCM_symplOHF_add_left
import Theorems.hex_72.hex_dc.Thm_GlobalTheory_HeisDerivCM_symplOHF_add_right
import Theorems.hex_3a.hex_63.Thm_GlobalTheory_HeisLineDiffF_symplOHF_add_right
import Theorems.hex_4e.hex_4a.Thm_GlobalTheory_HeisLineF_symplOF_self
import Theorems.hex_8e.hex_97.Thm_GlobalTheory_HeisLineF_symplOHF_add_left
import Theorems.hex_15.hex_74.Thm_GlobalTheory_HeisLineF_symplOHF_add_right
import Theorems.hex_eb.hex_64.Thm_GlobalTheory_HeisThetaF_symplOHF_add_left
import Theorems.hex_d9.hex_e3.Thm_GlobalTheory_HeisThetaF_symplOHF_add_right
import Theorems.hex_9e.hex_a5.Thm_PositivityTheory_ThKW_AutLatA_sgsg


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
open PositivityTheory PositivityTheory.ThKW PositivityTheory.ThKW.Trc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {B : Base F E} {nS nT : ℕ} {JS : Matrix (Fin nS) (Fin nS) E} {JT : Matrix (Fin nT) (Fin nT) E}
  {ξ₀ : E} {θ : InfinitePlace F → (Ainf F ⊗[F] E →+* ℂ)} {ι : (InfinitePlace F → ℂ) →+ AEF F E}
  {Λ : Submodule (𝓞 E) (Matrix (Fin nT) (Fin nS) E)} {hc : HeisClosedF σ JS JT ξ₀ B.ψ} {w : 𝓞 E} {lam : ℕ →* ℂ}
  {Om : GAF σ JS × GAF σ JT →* Module.End ℂ (thetaSubF σ JS JT ξ₀ B.ψ)}
  {s : Matrix (IxF F nS nT) (IxF F nS nT) ℂ}
namespace PositivityTheory.ThKW.Trc
theorem _root_.solution (C : Ctx σ B JS JT ξ₀ θ ι) {W : AEF F E} (hW : W + cAF σ W = 1) (U Y : WOF F E nS nT)
    (hi : symplOHF σ JS JT ξ₀ (W • (U + Y)) (U + Y) = symplOHF σ JS JT ξ₀ (W • Y) Y) :
    symplOHF σ JS JT ξ₀ (W • U) U + symplOHF σ JS JT ξ₀ (U + Y) Y = symplOF σ JS JT ξ₀ (cAF σ W • U) Y := by
  have hσ := sgsg C
  have h1 : symplOHF σ JS JT ξ₀ Y Y = 0 := by
    unfold symplOHF; rw [GlobalTheory.HeisLineF.symplOF_self σ JS JT hσ C.hS C.hT ξ₀ C.hξ, mul_zero]
  have h2 : symplOHF σ JS JT ξ₀ U Y = symplOHF σ JS JT ξ₀ (W • U) Y + symplOHF σ JS JT ξ₀ (cAF σ W • U) Y := by
    rw [← GlobalTheory.HeisLineF.symplOHF_add_left, ← add_smul, hW, one_smul]
  have h3 : symplOHF σ JS JT ξ₀ (W • Y) U = -symplOHF σ JS JT ξ₀ (cAF σ W • U) Y := by
    rw [symplOHF_smul σ JS JT hσ, symplOHF_skew σ JS JT hσ C.hS C.hT ξ₀ C.hξ]
  rw [smul_add, GlobalTheory.HeisLineF.symplOHF_add_left, GlobalTheory.HeisLineF.symplOHF_add_right,
    GlobalTheory.HeisLineF.symplOHF_add_right] at hi
  rw [GlobalTheory.HeisLineF.symplOHF_add_left, ← symplOHF_add_self]
  linear_combination hi + h1 + h2 - h3
end PositivityTheory.ThKW.Trc
