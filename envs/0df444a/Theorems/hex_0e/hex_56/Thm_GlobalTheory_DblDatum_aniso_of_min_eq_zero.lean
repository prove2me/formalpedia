-- Prove2me | Theorems.hex_0e.hex_56.Thm_GlobalTheory_DblDatum_aniso_of_min_eq_zero
-- name    : GlobalTheory.DblDatum.aniso_of_min_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-14T05:56:22.162544+00:00
-- url     : https://prove2.me/theorems/0e56051d-9eb0-53fd-a3fc-51f7b90d6367
-- title:
--   Dbl Datum: aniso of min eq zero
-- statement:
--   The Dbl Datum construction uses the aniso of min eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoublingSeesawPolynomialData.lean#L30-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoublingSeesawPolynomialData.lean#L30-L37

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ae.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspW
import Definitions.hex_3f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegFamConst
import Definitions.hex_84.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelEisensteinDoubled_03f092312831c73b
import Definitions.hex_25.hex_34.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelWeilAnisotropicHermitian_e6c9af4f652c6ec5
import Definitions.hex_92.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfDualLatticeCartanInvolutionStatement
import Definitions.hex_fe.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxCoordinatesDoubledSpaceStatement
import Definitions.hex_ca.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingDarbouxPairSettingStatement
import Definitions.hex_ff.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxSymplecticDoubledHermitianStatement
import Definitions.hex_dd.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingPolarizedDataIntegralStatement
import Definitions.hex_5d.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnisotropicOfDefinite
import Definitions.hex_9b.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnisotropicFundamentalDomainHaarSecond
import Definitions.hex_68.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnisotropicUnitaryIntegralConverges
import Definitions.hex_ae.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainLineDerivativeIntegral
import Definitions.hex_0b.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardTraceAddCharIsStandardCharOfAdmissibleCM
import Definitions.hex_55.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingSeesawPolynomialData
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
open GlobalTheory.Doubling
noncomputable section
open GlobalTheory GlobalTheory.DblDatum
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {B : Base F E}
  {n d : ℕ} {X : Spc F E n} {W : Spc F E d}

theorem GlobalTheory.DblDatum.aniso_of_min_eq_zero {r s : ℕ} (hB : B.IsGood σ) (hX : X.IsHerm σ B r s) (h : min r s = 0) :
    ∀ x, form σ X.J x x = 0 → x = 0 := by sorry
