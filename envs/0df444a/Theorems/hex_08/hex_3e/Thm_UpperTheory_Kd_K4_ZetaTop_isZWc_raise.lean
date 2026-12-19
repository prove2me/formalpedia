-- Prove2me | Theorems.hex_08.hex_3e.Thm_UpperTheory_Kd_K4_ZetaTop_isZWc_raise
-- name    : UpperTheory.Kd.K4.ZetaTop.isZWc_raise
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T19:54:07.661027+00:00
-- url     : https://prove2.me/theorems/083eded8-a615-5ff3-b12f-1e5ca6ffa138
-- title:
--   Zeta Top: is ZWc raise
-- statement:
--   The Zeta Top construction uses the is ZWc raise property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/IwahoriReduction/NormProducts/AdmissibleWeightedDataMonoCoef.lean#L61-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/IwahoriReduction/NormProducts/AdmissibleWeightedDataMonoCoef.lean#L61-L75

import Definitions.hex_4f.hex_d4.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_NormProducts_Ml
import Definitions.hex_f9.hex_9c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_EulerFactorBounds_KatoTameRelationProjected
import Definitions.hex_f9.hex_1d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_FrobeniusHodgeTateLaws_SmoothedZetaClassHodgeTateLawStatement
import Definitions.hex_7d.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormSubMulAddLeOfUltrametricReplace
import Definitions.hex_de.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormEqOneOfIsUnitToZModPow
import Definitions.hex_b8.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoefSpanFinset
import Definitions.hex_cd.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ZetaSystemExponentRaiseOfPrimePowSmul
import Definitions.hex_d9.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ShCocWsumProps
import Definitions.hex_90.hex_38.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_NormProducts_AdmissibleWeightedDataMonoCoef
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_7c.hex_32.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_cw
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_86.hex_64.Thm_GlobalTheory_SS_FrobLB_Fix_gm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.K4 GlobalTheory.KA
open scoped Matrix MatrixGroups
open UpperTheory UpperTheory.Kd UpperTheory.Kd.K4 UpperTheory.Kd.K4.ZetaTop
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ} {l : ℕ} [Fact l.Prime]

theorem UpperTheory.Kd.K4.ZetaTop.isZWc_raise {X : Tower Ω ε} {pr : X.Fn l → Fin 2 → Qbar l} {W : R2 Ω l} {e : ℕ} {ψ : ZMod l → Qbar l}
    {N : ℕ} [NeZero N] {cw : ZMod N → Qbar l} {c d k : ℕ} {gm : (ZMod l)ˣ → SL(2, ℤ)} {cf : Coef l} {c₀ : ℕ}
    {Y : ∀ r : ℕ, (Ω ≃ₐ[ℚ] Ω) → (ZMod (l ^ r))ˣ → Fin 2 → Qbar l} (m : ℕ)
    (hadd : ∀ b b', pr (b + b') = pr b + pr b')
    (hsm : ∀ (a : ℤ_[l]) b, pr (a • b) = algebraMap ℚ_[l] (Qbar l) (a : ℚ_[l]) • pr b)
    (h : IsZWc X l pr W e ψ N cw c d k gm cf c₀ Y) :
    IsZWc X l pr W e ψ N cw c d k gm cf (c₀ + m) (fun r s y => ((l : Qbar l) ^ m) • Y r s y) := by sorry
