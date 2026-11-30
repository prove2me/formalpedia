-- Prove2me | Theorems.hex_2f.hex_1a.Thm_UpperTheory_V_Alg_M_ift_holds
-- name    : UpperTheory.V.Alg.M.ift_holds
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T14:34:35.822437+00:00
-- url     : https://prove2.me/theorems/2f1ada76-9b90-5843-8735-b0bbdb34f0e2
-- title:
--   M: ift holds
-- statement:
--   The M construction uses the ift holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/GradedModulesLength/IftSubstLow.lean#L93-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/GradedModulesLength/IftSubstLow.lean#L93-L166

import Definitions.hex_dc.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GradedModulesLength_ToDegInjective
import Definitions.hex_e5.hex_9b.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_SolveV
import Definitions.hex_38.hex_e3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GradedModulesLength_IftSubstLow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Filter Formalism.MainNotions.V.Pf.V2.Calc UpperTheory.V.Alg UpperTheory.V.Alg.M
open MvPowerSeries Formalism.FG.SolveVAux

theorem UpperTheory.V.Alg.M.ift_holds :
    ∀ (E τ ι X : Type) [Field E] [Fintype τ] [Fintype ι] [AddCommGroup X] (wt : τ → X) (z : ι → MvPowerSeries τ E),
      (∀ k, z k ∈ wtPart E wt 0 ∧ MvPowerSeries.constantCoeff (z k) = 0) → Nat.card {i // wt i = 0} = Fintype.card ι →
      (∀ i, wt i = 0 → ∃ c : ι → E, ∀ i', MvPowerSeries.coeff (Finsupp.single i' 1) (∑ k, c k • z k) =
        MvPowerSeries.coeff (Finsupp.single i' 1) (MvPowerSeries.X i : MvPowerSeries τ E)) →
      ∃ ψ : MvPowerSeries τ E →ₐ[E] MvPowerSeries {i // wt i ≠ 0} E,
        (∀ j, ∀ g ∈ wtPart E wt j, ψ g ∈ wtPart E (fun i : {i // wt i ≠ 0} => wt i) j) ∧ (∀ k, ψ (z k) = 0) ∧
        (∀ g, MvPowerSeries.constantCoeff (ψ g) = MvPowerSeries.constantCoeff g) ∧
        ∀ g (i : {i // wt i ≠ 0}), MvPowerSeries.coeff (Finsupp.single i 1) (ψ g) = MvPowerSeries.coeff (Finsupp.single i.1 1) g := by sorry
