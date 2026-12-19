-- Prove2me | Theorems.hex_2d.hex_8a.Thm_UpperTheory_V_Cu2_AlgType_good_mul
-- name    : UpperTheory.V.Cu2.AlgType.good_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T15:45:01.47456+00:00
-- url     : https://prove2.me/theorems/2d8a4fe9-7a29-52e4-8bd7-008adffc8456
-- title:
--   Alg Type: good mul
-- statement:
--   The Alg Type construction uses the good mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CuspidalTwists/FiniteOrderCongruences/PAlgType.lean#L36-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CuspidalTwists/FiniteOrderCongruences/PAlgType.lean#L36-L40

import Definitions.hex_8c.hex_aa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_FiniteOrderCongruences_TwistIne
import Definitions.hex_9b.hex_10.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ConclusionAbsPow_62651d105448ad37
import Definitions.hex_96.hex_c2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_FiniteOrderCongruences_PAlgType
import Theorems.hex_1b.hex_fb.Thm_CCRuleCW_good_mul
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_21.hex_f2.Thm_Formalism_FourierDecayAlt_P_MinorPolynomials_good_mul
import Theorems.hex_dc.hex_e5.Thm_Formalism_FourierDecayAlt_P_NFRO_good_mul
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_01.hex_9d.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_Len_good_mul
import Theorems.hex_df.hex_b5.Thm_Formalism_L2_SG_NormCut_good_mul
import Theorems.hex_af.hex_4d.Thm_PI_Mk_good_mul
import Theorems.hex_eb.hex_00.Thm_PI_NglqJacSplitW_good_mul
import Theorems.hex_48.hex_5d.Thm_PI_PoleLengthCount_good_mul
import Theorems.hex_94.hex_b4.Thm_PI_UnitaryDimensionFormula_NormCutK_good_mul
import Theorems.hex_22.hex_59.Thm_PI_UnitaryGroupMassFormula_ScXuExists_good_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N IsLocalRing Polynomial
open UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement GlobalTheory.CuspRep GlobalTheory.HeckeGal GlobalTheory.GalOfCusp UpperTheory.V.Af UpperTheory.V.Ws UpperTheory.V.Sd UpperTheory.V.Sd.S3
open UpperTheory.V.Cu
open scoped Matrix
open UpperTheory UpperTheory.V UpperTheory.V.Cu2
open UpperTheory.V.Cu2.AlgType
variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] {l : ℕ} [Fact l.Prime]

theorem UpperTheory.V.Cu2.AlgType.good_mul {art : Ideles K →* Gab K Ω} {ι : Qbar l ≃+* ℂ} {t t' : (K →+* ℂ) → ℤ}
    {ψ ψ' : G K Ω →* (Qbar l)ˣ} (h : Good art ι t ψ) (h' : Good art ι t' ψ') : Good art ι (t + t') (ψ * ψ') := by sorry
