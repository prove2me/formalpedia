-- Prove2me | Theorems.hex_2d.hex_cf.Thm_Formalism_MainNotions_RamifiedCoefficientChains_lagrange_of_val
-- name    : Formalism.MainNotions.RamifiedCoefficientChains.lagrange_of_val
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:36:52.30135+00:00
-- url     : https://prove2.me/theorems/2dcf8889-7e9d-592e-84df-5d2eea111650
-- title:
--   Ramified Coefficient Chains: lagrange of val
-- statement:
--   The Ramified Coefficient Chains construction uses the lagrange of val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsPosConstLagrangeCondition.lean#L68-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsPosConstLagrangeCondition.lean#L68-L108

import Mathlib
import Definitions.hex_1c.hex_49.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamifiedCoefficientChains
import Definitions.hex_b7.hex_62.Def_Formalism_JumpKernelCokernel_LengthTheoremsWithEarlier
import Definitions.hex_d0.hex_a7.Def_Formalism_EisensteinCokernelLengths_FactorialValuationBounds_LagrangeIdealSgProof
import Definitions.hex_49.hex_28.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsPosConstLagrangeCondition
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {LL O : Type} [Field LL] [CommRing O] [Algebra O LL] (v : AddValuation LL (WithTop ℚ))

theorem Formalism.MainNotions.RamifiedCoefficientChains.lagrange_of_val (p : ℕ) [Fact p.Prime] [IsDomain O]
    (hinj : Function.Injective (algebraMap O LL)) (hvp : v (p : LL) = 1)
    (hO : ∀ x : LL, 0 ≤ v x → ∃ a : O, algebraMap O LL a = x)
    (S₁ S₂ : Finset ℤ) (sg : ℕ) (c : ℤ → O) (hd : Disjoint S₁ S₂)
    (hc : ∀ a ∈ S₁ ∪ S₂, ∀ b ∈ S₁ ∪ S₂, a ≠ b →
      v (algebraMap O LL (c a - c b)) = ((sg + padicValInt p (a - b) : ℕ) : WithTop ℚ))
    (E : ℕ) (hE : ∀ a ∈ S₁,
      v (algebraMap O LL ((∏ b ∈ S₂, (Polynomial.X - Polynomial.C (c b))).eval (c a))) +
        v (algebraMap O LL ((Polynomial.derivative
          (∏ b ∈ S₁, (Polynomial.X - Polynomial.C (c b)))).eval (c a))) ≤ (E : WithTop ℚ)) :
    Polynomial.C (((p : ℕ) : O) ^ E) ∈
        Ideal.span ({∏ b ∈ S₁, (Polynomial.X - Polynomial.C (c b)),
          ∏ b ∈ S₂, (Polynomial.X - Polynomial.C (c b))} : Set (Polynomial O)) := by sorry
