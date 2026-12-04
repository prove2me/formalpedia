-- Prove2me | Theorems.hex_32.hex_a9.Thm_GlobalTheory_CapelliRoots_term_eq
-- name    : GlobalTheory.CapelliRoots.term_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:57:47.791429+00:00
-- url     : https://prove2.me/theorems/32a901ee-64a6-53a0-b60a-fb717cc3d7b1
-- title:
--   Capelli Roots: term eq
-- statement:
--   The Capelli Roots construction uses the term eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HighestWeightFunctionalCharacter.lean#L145-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HighestWeightFunctionalCharacter.lean#L145-L209

import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_b0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HighestWeightFunctionalCharacter
import Theorems.hex_79.hex_64.Thm_Formalism_FN_WDiv_term_eq
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar UEquiv gelfVal)
open GlobalTheory.Orb (IsPseudoCoeff ujMat ujRep)
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CapelliRoots
open Formalism.REAL

theorem GlobalTheory.CapelliRoots.term_eq {V : Type} [AddCommGroup V] [Module ℂ V] {m : ℕ} (E : Fin (m+2) → Fin (m+2) → Module.End ℂ V)
    (hE : Formalism.REAL.GlRel E) (p q : Fin (m+2)) (ℓ : V →ₗ[ℂ] ℂ) (α β : ℂ)
    (h1 : ∀ b, b ≠ p → ∀ v, ℓ (E p b v) = 0) (h2 : ∀ a, a ≠ q → ∀ v, ℓ (E a q v) = 0)
    (h3 : ∀ v, ℓ (E p p v) = α * ℓ v) (h4 : ∀ v, ℓ (E q q v) = β * ℓ v)
    (τ σ : Equiv.Perm (Fin (m+2))) (hτ0 : τ 0 = q) (hτl : τ (Fin.last (m+1)) = p) (u : ℂ) (v : V) :
    ℓ ((List.ofFn fun k : Fin (m+2) => Formalism.REAL.Tm E (u - ((k : ℕ) : ℂ)) (τ (σ k)) (τ k)).prod v) =
      (u + β) * (u - ((m : ℂ) + 1) + α) *
        (if σ 0 = 0 ∧ σ (Fin.last (m+1)) = Fin.last (m+1) then
          ℓ ((List.ofFn fun i : Fin m => Formalism.REAL.Tm E (u - (((i.castSucc.succ : Fin (m+2)) : ℕ) : ℂ))
              (τ (σ i.castSucc.succ)) (τ i.castSucc.succ)).prod v) else 0) := by sorry
