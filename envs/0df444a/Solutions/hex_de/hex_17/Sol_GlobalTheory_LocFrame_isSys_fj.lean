-- Prove2me | solution 1 for GlobalTheory.LocFrame.isSys_fj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T00:00:41.598346+00:00
-- url     : https://prove2.me/submissions/e4572ff9-73b1-45a2-a0ff-be1f47100a8a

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
import Theorems.hex_77.hex_f3.Thm_GlobalTheory_LocFrame_colN_eq_mulVec
import Theorems.hex_c7.hex_c6.Thm_GlobalTheory_LocFrame_perp_of_gram
import Theorems.hex_cc.hex_43.Thm_GlobalTheory_LocFrame_hQ_XX
import Theorems.hex_d0.hex_3e.Thm_GlobalTheory_LocFrame_hQ_YY
import Theorems.hex_b5.hex_80.Thm_GlobalTheory_LocFrame_hQ_XY
import Theorems.hex_f0.hex_0d.Thm_GlobalTheory_LocFrame_hQ_YX
import Theorems.hex_5d.hex_55.Thm_GlobalTheory_AdelicU_isCMExt_host
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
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
variable (ψ : AddChar (AF D.host.F) ℂ) {V V₀ A L : HSp D} {ρ : ℕ} (d : HypDec V V₀ ρ) (o : OrthDec V₀ A L)
  (ζ : Fin L.rank → D.host.E)
variable (ψv : AddChar (Fv D.host.F v) Circle) (τ : D.host.E →ₐ[D.host.F] Fv D.host.F v)
  {n : Type} [Fintype n] [DecidableEq n] {c : ℕ} (β : LatFrame (Fv D.host.F v) (n ⊕ Fin c) (Fin V.rank))
namespace GlobalTheory.LocFrame
theorem _root_.solution : IsHermitianAuxiliaryVectorSystem (2 * ρ) V V₀ d.i₀ (fourierJacobiVectors d) fun _ => 1 where
  iso := d.iso
  perp i hi := by
    unfold fourierJacobiVectors
    split_ifs with h1
    · rw [colN_eq_mulVec _ h1, perp_of_gram d.i₀e]
    · rw [colN_eq_mulVec _ (show 2 * ρ - 1 - i < ρ by omega), perp_of_gram d.i₀e']
  pair i hi l hl := by
    unfold fourierJacobiVectors
    rcases lt_or_ge l ρ with h | h <;> rcases lt_or_ge i ρ with h' | h'
    · rw [if_pos h, if_neg (by omega), hQ_XY d h (by omega)]
      exact if_congr (by omega) rfl rfl
    · rw [if_pos h, if_pos (by omega), hQ_XX d h (by omega), if_neg (by omega)]
    · rw [if_neg (by omega), if_neg (by omega), hQ_YY d (by omega) (by omega), if_neg (by omega)]
    · rw [if_neg (by omega), if_pos (by omega), hQ_YX d (by omega) (by omega)]
      exact if_congr (by omega) rfl rfl
  ne _ _ := one_ne_zero
  card := d.rank_add
end GlobalTheory.LocFrame
