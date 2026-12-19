-- Prove2me | Theorems.hex_20.hex_3f.Thm_UpperTheory_Kd_K4_lim
-- name    : UpperTheory.Kd.K4.lim
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T17:51:32.407488+00:00
-- url     : https://prove2.me/theorems/203f890d-e554-552e-a34d-6be31f4f0a2c
-- title:
--   K4: lim
-- statement:
--   The K4 construction uses the lim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/IwahoriReduction/NormProducts/CauchyFar.lean#L119-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/IwahoriReduction/NormProducts/CauchyFar.lean#L119-L189

import Mathlib
import Definitions.hex_da.hex_e7.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_NormProducts_LUnH
import Definitions.hex_df.hex_e5.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_NormProducts_CauchyFar
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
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

theorem UpperTheory.Kd.K4.lim :
    ∀ {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε), ∀ (l : ℕ) [Fact l.Prime] (N w : ℕ), ∃ c : ℕ, ∀ (n : ℕ) (t : ℕ → X.Fn l), (∀ k, PolMod X l w (n + k) (t k)) →
      (∀ k, CgF X l (n + k) (t (k + 1)) (t k)) → (∀ k, ∀ γ ∈ Gam N l, CgF X l (n + k) (X.act l (γ : Matrix (Fin 2) (Fin 2) ℤ) (t k)) (t k)) →
      ∃ b, LiftB X l N w n c (t 0) b := by sorry
