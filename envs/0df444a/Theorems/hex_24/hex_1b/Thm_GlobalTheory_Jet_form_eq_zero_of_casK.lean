-- Prove2me | Theorems.hex_24.hex_1b.Thm_GlobalTheory_Jet_form_eq_zero_of_casK
-- name    : GlobalTheory.Jet.form_eq_zero_of_casK
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:14:42.486771+00:00
-- url     : https://prove2.me/theorems/241b7adb-f6da-5849-a69e-c22ce8198d2f
-- title:
--   Jet: form eq zero of cas K
-- statement:
--   The Jet construction uses the form eq zero of cas K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/KHighestEqSmulOfMinusKilled.lean#L17-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/KHighestEqSmulOfMinusKilled.lean#L17-L137

import Mathlib
import Definitions.hex_ee.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ActSingleNeZero
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_eb.hex_7f.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_FirstSlotSliceSlotMixedCasimirZero
import Definitions.hex_1f.hex_9c.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IsCompactInvariantOrthogonalInf
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_cc.hex_7a.Def_Formalism_RealPlaceAnalysis_QuotientSettingHolds
import Definitions.hex_d7.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SymmetricKMapEqZeroOfVminusSlices
import Definitions.hex_3d.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_KHighestEqSmulOfMinusKilled
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.Jet
open scoped InnerProductSpace ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.Jet

theorem GlobalTheory.Jet.form_eq_zero_of_casK (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] (n : ℕ) (ε : Fin n → Bool)
    (E : Fin n → Fin n → Module.End ℂ V) (lam : Fin n → ℝ) (g : ℝ) (u : V) (j : ℕ) (hE : GlRel E)
    (hU : IsUnitary ε E) (hu : KHighest ε E (LamOf ε lam) u) (hfd : FiniteDimensional ℂ (kSpan ε E u))
    (hgap : ∀ a b : Fin n, a < b → ε a ≠ ε b → g ≤ lam a - lam b) (hg : 2 * (n : ℝ) < g)
    (T : Arr V n (j + 1) →ₗ[ℂ] ℂ)
    (hTc : ∀ F ∈ arrV0 ε E u (j + 1),
      T (CasK ε (arrE E (j + 1)) F - ((ckv ε (LamOf ε lam) : ℝ) : ℂ) • F) = 0)
    (hTs : ∀ F ∈ arrV0 ε E u (j + 1), ∀ s : Equiv.Perm (Fin (j + 1)), T (permArr V n s F) = T F)
    (hTm : ∀ F ∈ arrV0 ε E u (j + 1), (∀ α', sliceLin V n α' F ∈ Vminus ε E (LamOf ε lam) u) → T F = 0) :
    ∀ F ∈ arrV0 ε E u (j + 1), T F = 0 := by sorry
