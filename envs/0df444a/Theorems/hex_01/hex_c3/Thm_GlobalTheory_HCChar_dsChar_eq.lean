-- Prove2me | Theorems.hex_01.hex_c3.Thm_GlobalTheory_HCChar_dsChar_eq
-- name    : GlobalTheory.HCChar.dsChar_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T09:08:29.321337+00:00
-- url     : https://prove2.me/theorems/01c3ed71-7a68-5a68-a53a-ca7e3eae3c35
-- title:
--   HCChar: ds Char eq
-- statement:
--   The HCChar construction uses the ds Char eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/DiscreteSeriesCharacter.lean#L204-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/DiscreteSeriesCharacter.lean#L204-L215

import Mathlib
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Definitions.hex_2e.hex_f4.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsStandardIndModule
import Definitions.hex_a2.hex_70.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacter
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Matrix Polynomial GlobalTheory.Orb GlobalTheory.OpTrace
open GlobalTheory.AutomorphicL2Unitary (descend LeftInv mk measurable_mk)
open Formalism.REAL (UJ KG muK Jm)
open Formalism.QuantumDeterminants (IsHCParam IsCRepOn)
open Formalism.MainNotions.S (IsURepOn IsIrredOn IsDS UJset)
open GlobalTheory.FlagMeas (IsIsoFlag flagM)
open GlobalTheory.RealInd (IsIrrAdm IsIndModel IndModule Flag groupRep indFun leviOne mats)
open scoped ENNReal NNReal Topology
noncomputable section
open GlobalTheory GlobalTheory.HCChar
variable {n : ℕ}

theorem GlobalTheory.HCChar.dsChar_eq (ε : Fin n → Bool) {lam : Fin n → ℝ} {m : Fin n → ℤ} (hm : ∀ a, lam a + ((n : ℝ) - 1) / 2 = m a)
    (θ : Fin n → ℝ) : dsChar ε lam θ = (-1) ^ halfDim ε *
      (∑ w ∈ compactWeyl ε, ((Equiv.Perm.sign w : ℤ) : ℂ) * ∏ a, Complex.exp (θ a * Complex.I) ^ m (w.symm a)) /
        ∏ a, ∏ b ∈ Finset.Ioi a, (Complex.exp (θ a * Complex.I) - Complex.exp (θ b * Complex.I)) := by sorry
