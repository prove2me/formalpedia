-- Prove2me | Theorems.hex_0a.hex_78.Thm_P2M_GlobalTheory_ThK_ZonePolynomials_I_om_one__76ad1f40b918
-- name    : P2M_GlobalTheory_ThK_ZonePolynomials_I_om_one__76ad1f40b918
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:56:24.464648+00:00
-- url     : https://prove2.me/theorems/0a781ad5-2265-528e-b083-10061da4d9c4
-- title:
--   P2 M Global Theory Th K Zone Polynomials I om one  76ad1f40b918: P2 M Global Theory Th K Zone Polynomials I om one  76ad1f40b918
-- statement:
--   The P2 M Global Theory Th K Zone Polynomials I om one  76ad1f40b918 construction uses the P2 M Global Theory Th K Zone Polynomials I om one  76ad1f40b918 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentralElementActsByScalar.lean#L122-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentralElementActsByScalar.lean#L122-L127

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_5d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFundamentalDomainMulRight
import Definitions.hex_2b.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZfinOfThetaSub
import Definitions.hex_40.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabT
import Definitions.hex_35.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerSkewPlaneUniqueDual
import Definitions.hex_94.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLinePolynomialEquivarianceStatement
import Definitions.hex_3a.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftRealLineDerivativeStatement
import Definitions.hex_71.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLineCorrespondsToLineStatement
import Definitions.hex_21.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialDataCountableRankStatement
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_37.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsConstOfPolConst
import Definitions.hex_20.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilConvergenceOfKernelStatement
import Definitions.hex_19.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzOrbitContinuousStatement
import Definitions.hex_a0.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalMatchingExistsStatement
import Definitions.hex_bb.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegralIteratedRealDerivativesStatement
import Definitions.hex_0f.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralElementActsByScalar
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability GlobalTheory.ThetaCplV
open GlobalTheory.WeakHolFamily GlobalTheory.ThK.FiniteLevelDerivatives
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.ZonePolynomials
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {a a' : ℕ}

theorem P2M_GlobalTheory_ThK_ZonePolynomials_I_om_one__76ad1f40b918 {n d : ℕ} {Y : Spc F E n} {W : Spc F E d} (M : Model σ Y W) (om : Rep σ Y W)
    (Φ : (Fin n × Fin d → AF F) → ℂ) (k h : UA σ W.J) : M.I om (om (1, k) Φ) h = M.I om Φ (h * k) := by sorry

alias «GlobalTheory».«ThK».«ZonePolynomials».«I_om_one'» := P2M_GlobalTheory_ThK_ZonePolynomials_I_om_one__76ad1f40b918
