-- Prove2me | Theorems.hex_45.hex_82.Thm_UpperTheory_Kd_K4_liftH
-- name    : UpperTheory.Kd.K4.liftH
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T19:03:12.752998+00:00
-- url     : https://prove2.me/theorems/4582d88c-f7f6-502d-a1f9-589b4a089f90
-- title:
--   K4: lift H
-- statement:
--   The K4 construction uses the lift H property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/IwahoriReduction/NormProducts/TraceHeckeCongruenceVanish.lean#L92-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/IwahoriReduction/NormProducts/TraceHeckeCongruenceVanish.lean#L92-L200

import Definitions.hex_da.hex_e7.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_NormProducts_LUnH
import Definitions.hex_88.hex_bd.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_NormProducts_GamMono
import Definitions.hex_c5.hex_3a.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_NormProducts_EvalSmulCong
import Definitions.hex_2f.hex_bb.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_NormProducts_SlFixPoly
import Definitions.hex_78.hex_e6.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_NormProducts_NegOneNot
import Definitions.hex_f3.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFunctionTowerIntegrality
import Definitions.hex_68.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlMulToRingEquiv
import Definitions.hex_d8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerUnitClassModPrimePowProperties
import Definitions.hex_b8.hex_5b.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_NormProducts_TraceHeckeCongruenceVanish
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_80.hex_7f.Thm_GlobalTheory_NRows_Inputs_lam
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
open GlobalTheory.KZ GlobalTheory.K4 UpperTheory.Kd.K4 Polynomial
open scoped Matrix MatrixGroups
open UpperTheory.Kd.K4.LiftH

theorem UpperTheory.Kd.K4.liftH :
    ∀ {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε), ∀ (l : ℕ) [Fact l.Prime] (N w : ℕ), l ≠ 2 → 0 < N → Nat.Coprime l N → Odd w → ∃ c : ℕ, ∀ (n : ℕ) (H : Subgroup SL(2, ℤ)) (M : ℕ), 0 < M →
      CongruenceSubgroup.Gamma M ≤ H → H ≤ Gam N l ⊓ CongruenceSubgroup.Gamma (l ^ n) → ∀ (ι : Type) [Fintype ι] (γ : ι → SL(2, ℤ)), IsTr H (Gam N l) γ →
      ∀ (lam : Fin 2 → ℤ) (a : X.Kˣ) (x : X.Khat l), a ∈ X.Un (l ^ n) → InvH X H (l ^ n) a → Rep X l n a x →
        ∃ b, LiftB X l N w n c (trH X l w γ lam x) b := by sorry
