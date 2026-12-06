-- Prove2me | solution 2 for GlobalTheory.T.H0_vanish_of_zero_multiplicity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T20:44:31.632419+00:00
-- url     : https://prove2.me/submissions/1658cc4a-b045-44fc-92e2-d20297e3469c

import Mathlib
import Definitions.hex_43.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_H0VanishOfZeroMultiplicity
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_74.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_H0VanishOfZeroMultiplicityStatement
import Theorems.hex_d0.hex_b7.Thm_GlobalTheory_InvJump_h0V_eq_bot_of_multV_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.ConjugateSelfDual ReciprocityTheory.Gal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P), LocTied l P AI → ∀ (K LL : FinExt l) (V : Type) [AddCommGroup V] [Module ↥LL.1 V] [Module ℚ_[l] V] [IsScalarTower ℚ_[l] ↥LL.1 V] [FiniteDimensional ↥LL.1 V] (ρ : Representation ↥LL.1 ↥(GK K) V) (τ : ↥K.1 →ₐ[ℚ_[l]] ↥LL.1), IsDR (P.PD K) ρ → multV (P.PD K) ρ τ 0 = 0 → H0V ρ = ⊥ := by
  first | exact @GlobalTheory.InvJump.h0V_eq_bot_of_multV_zero | exact GlobalTheory.InvJump.h0V_eq_bot_of_multV_zero | (intros; apply GlobalTheory.InvJump.h0V_eq_bot_of_multV_zero <;> assumption)
end _root_.GlobalTheory.T
