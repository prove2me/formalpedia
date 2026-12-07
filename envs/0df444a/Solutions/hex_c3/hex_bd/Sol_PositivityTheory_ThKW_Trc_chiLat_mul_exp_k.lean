-- Prove2me | solution 1 for PositivityTheory.ThKW.Trc.chiLat_mul_exp_k
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T03:21:10.031689+00:00
-- url     : https://prove2.me/submissions/9f503c9e-ae90-40f9-89e7-8f6764f2971c

import Definitions.hex_ac.hex_db.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_AutTraceA
import Definitions.hex_98.hex_4e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_SplitStab
import Definitions.hex_28.hex_ef.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_IsLatRepL
import Definitions.hex_97.hex_23.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_RedWpAutDef
import Definitions.hex_2f.hex_e2.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_GamQFEqOneIffK
import Definitions.hex_c2.hex_4a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_RedWpAutLat
import Definitions.hex_c8.hex_69.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_IsStdCharFOfIsGoodK
import Definitions.hex_18.hex_8e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_HermitianFormSelfadjointGlobal
import Definitions.hex_2e.hex_72.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_RedWpAutSer
import Definitions.hex_dd.hex_52.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_RedWpAutTraceA
import Theorems.hex_4c.hex_0e.Thm_PositivityTheory_ThKW_Trc_symplOHF_act_k
import Theorems.hex_8e.hex_ff.Thm_PositivityTheory_ThKW_Trc_beta_fin_k
import Theorems.hex_20.hex_dc.Thm_PositivityTheory_ThKW_Trc_phase_identity_k
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_da.hex_ce.Thm_Formalism_MainNotions_Lnk_latF
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_c8.hex_45.Thm_GlobalTheory_FinLatF_cAF_intAF
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_30.hex_6f.Thm_GlobalTheory_RatTrace_act_finRat
import Theorems.hex_56.hex_58.Thm_GlobalTheory_ThetaUnfold_unfold
import Theorems.hex_99.hex_91.Thm_PositivityTheory_ThKW_Trc_act_finRat
import Theorems.hex_2c.hex_b7.Thm_PositivityTheory_ThKW_finRatF_mem_iff_k
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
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
variable {g : GAF σ JS} {h : GAF σ JT} {a : Matrix (Fin nS) (Fin nS) E} {b : Matrix (Fin nT) (Fin nT) E}
namespace PositivityTheory.ThKW.Trc
theorem _root_.solution (C : _root_.PositivityTheory.ThKW.Ctx_k σ B JS JT ξ₀ θ ι) (hG : GoodLat Λ) (hR : RatSD σ JS JT ξ₀ Λ)
    (hA : SelfDual (gamFF σ JS JT ξ₀ B.ψ) (latF F E nS nT Λ)) (ha : IsRatF σ JS g a) (hb : IsRatF σ JT h⁻¹ b)
    (hw : w + sgOF σ w = 1) (y : Matrix (Fin nT) (Fin nS) E) :
    chiLatF σ JS JT ξ₀ B.ψ Λ w (ratWF (b * y * a - y)) = gaussQF σ JS JT ξ₀ B.ψ Λ w a b y *
      Complex.exp (-(Real.pi * Complex.I) *
        (omV (HMF JS JT ξ₀ (tauB B)) (infRatF (tauB B) (b * y * a)) (infRatF (tauB B) y) : ℝ)) := by
  have hm : ∀ z, finIdem F E • ratWF (F := F) z ∈ latOF F E nS nT Λ ↔ z ∈ Λ := fun z =>
    _root_.PositivityTheory.ThKW.finRatF_mem_iff_k C hG hR hA z
  unfold chiLatF gaussQF
  by_cases hy : b * y * a - y ∈ Λ
  · rw [if_pos ((hm _).2 hy), if_pos hy]
    show B.ψ (symplOHF σ JS JT ξ₀ (intAF F w • (finRatF F (b * y * a - y) : WOF F E nS nT))
      (finRatF F (b * y * a - y))) = _
    have e : (finRatF F (b * y * a - y) : WOF F E nS nT) + finRatF F y = finRatF F (b * y * a) := by
      rw [← XFF.coe_add, ← map_add, sub_add_cancel]
    have h1 := _root_.PositivityTheory.ThKW.Trc.phase_identity_k C (W := intAF F w) (by rw [cAF_intAF, ← map_add, hw, map_one])
      (finRatF F (b * y * a - y) : WOF F E nS nT) (finRatF F y)
      (by rw [e, ← act_finRat ha hb, ← actOF_smul, _root_.PositivityTheory.ThKW.Trc.symplOHF_act_k C])
    have h2 : gamQF σ JS JT ξ₀ B.ψ (sgOF σ w • (b * y * a - y)) y =
        B.ψ (symplOF σ JS JT ξ₀ (cAF σ (intAF F w) • (finRatF F (b * y * a - y) : WOF F E nS nT)) (finRatF F y)) := by
      rw [gamQF, gamFF, map_smul, cAF_intAF]
      rfl
    rw [h2, ← h1, e, AddChar.map_add_eq_mul, mul_assoc, _root_.PositivityTheory.ThKW.Trc.beta_fin_k C, mul_one]
  · rw [if_neg (fun h => hy ((hm _).1 h)), if_neg hy, zero_mul]
end PositivityTheory.ThKW.Trc
