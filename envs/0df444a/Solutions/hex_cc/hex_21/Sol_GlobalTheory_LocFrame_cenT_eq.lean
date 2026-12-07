-- Prove2me | solution 1 for GlobalTheory.LocFrame.cenT_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T21:46:41.761417+00:00
-- url     : https://prove2.me/submissions/8d83b27f-d49c-4095-ac59-5e43cf8835bc

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_4c.hex_28.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_StandardOrderExtendedBasisApplyLowBlock
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_21.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SmoothPartStable
import Definitions.hex_56.hex_2d.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_FourierJacobiAverage
import Definitions.hex_0e.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinPartIdemMulMemIff
import Definitions.hex_95.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnipotentRadicalBasic
import Definitions.hex_75.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableOfMemSB
import Definitions.hex_b1.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExDownExUpAndExUpExDown
import Definitions.hex_ba.hex_10.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SymplecticValTauCompat
import Definitions.hex_d5.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StandardAdelicCharacterLocalComponentNeOne
import Definitions.hex_13.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_MemLevelFunOfIsAutFun
import Definitions.hex_e6.hex_6b.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsHermitianAuxiliaryVectorSystemBesselVectors
import Theorems.hex_88.hex_e0.Thm_GlobalTheory_LocFrame_smul_dot_inv
import Theorems.hex_af.hex_22.Thm_GlobalTheory_LocFrame_cA_ratV
import Theorems.hex_49.hex_ad.Thm_GlobalTheory_LocFrame_hO_vecMulVec
import Theorems.hex_05.hex_de.Thm_P2M_GlobalTheory_LocFrame_incA_hQ__879669f7232b
import Theorems.hex_f8.hex_a0.Thm_GlobalTheory_LocFrame_incAdj_yZero
import Theorems.hex_3c.hex_ba.Thm_GlobalTheory_LocFrame_cA_inv_dot
import Theorems.hex_d4.hex_46.Thm_GlobalTheory_LocFrame_conj_xi_inv
import Theorems.hex_5d.hex_55.Thm_GlobalTheory_AdelicU_isCMExt_host
import Theorems.hex_5d.hex_53.Thm_GlobalTheory_MixModel_adj_gA
import Theorems.hex_d3.hex_c4.Thm_GlobalTheory_MixModel_symplOH_eq
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.MixModel.adj_gA



set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.SplitWeil
open GlobalTheory.AdelicU (splitProj compFin splitEquiv splitEquivIn splitHom isCMExt_host)
open GlobalTheory.EmbChart (tensAt atPlace idem)
open GlobalTheory.StepData (LatFrame reGL)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LocFrame
variable {D : D7} {v : HeightOneSpectrum (𝓞 D.host.F)}
open GlobalTheory.RootEx (N embX)
open Finset (range)
variable {V X : HSp D} {τ : D.host.E →ₐ[D.host.F] Fv D.host.F v} {n : Type} [Fintype n] [DecidableEq n] {c : ℕ}
  {jX : Matrix (Fin V.rank) (Fin X.rank) D.host.E} {a : ℕ → Fin V.rank → D.host.E}
  {γ : LatFrame (Fv D.host.F v) n (Fin X.rank)} {β : LatFrame (Fv D.host.F v) (n ⊕ Fin c) (Fin V.rank)}
  {κ : ℕ → D.host.E} {t : ℕ → Fv D.host.F v}
variable (ψ : AddChar (AF D.host.F) ℂ) {V₀ A L : HSp D} {ρ : ℕ} (d : HypDec V V₀ ρ) (o : OrthDec V₀ A L)
  {ζ : Fin L.rank → D.host.E}
namespace GlobalTheory.LocFrame
theorem _root_.solution {σ : ℕ} (d : HypDec V V₀ (σ + 1)) (ζ : Fin L.rank → D.host.E) (g : GA D V) :
    cenT d L (yZero L (σ + 1) ζ) g =
      trHalf D (incA D (-(D.host.xi0⁻¹ * D.host.xi0⁻¹ * hQ L ζ ζ)) * hA V g (colN d.e' σ) (colN d.e' σ)) := by
  have h3 := smul_dot_inv (cA D) (giA_mul_gA L) (adj_gA L) (incA D D.host.xi0⁻¹) (ratV (star ζ))
  rw [cA_ratV, star_star, incA_hQ', conj_xi_inv, ← map_mul (incA D), ← map_mul (incA D), neg_mul, mul_neg, ← mul_assoc] at h3
  rw [cenT, incAdj_yZero, mul_vecMulVec, symplOH_eq, hO_vecMulVec, cA_inv_dot, mul_comm]
  exact congrArg (fun x => trHalf D (x * _)) h3
end GlobalTheory.LocFrame
