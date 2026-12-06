-- Prove2me | solution 1 for GlobalTheory.StdInfChar.exists_ker_sup_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T20:44:11.964613+00:00
-- url     : https://prove2.me/submissions/c79fa581-ce8a-407f-bdae-dbd0239f6e83

import Mathlib
import Definitions.hex_33.hex_82.Def_Formalism_PeriodIntegrals_DSInfCharCap
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_99.hex_4f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LanglandsClassification
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_ba.hex_d5.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_GeneratorPowUpperVanishHolds
import Definitions.hex_eb.hex_7f.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_FirstSlotSliceSlotMixedCasimirZero
import Definitions.hex_1f.hex_9c.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IsCompactInvariantOrthogonalInf
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_ac.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoefExtendsHolomorphically
import Definitions.hex_42.hex_de.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmoothCycOfKFinSmooth
import Definitions.hex_dc.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GlRelationsOnKFiniteVectorsStatement
import Definitions.hex_bf.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfinitesimalCharacterFactor
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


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
open PI.DSInfCharCap (actU Egl)
noncomputable section
open GlobalTheory GlobalTheory.StdInfChar
namespace GlobalTheory.StdInfChar
theorem _root_.solution {M : Type} [AddCommGroup M] [Module ℂ M] (φ : Module.End ℂ M)
    (S : Submodule ℂ M → Prop) (hS : ∀ i : ℕ, S (LinearMap.range (φ ^ i))) (l : ℕ)
    (hl : ∀ (r : ℕ) (Y : Fin (r + 1) → Submodule ℂ M), (∀ i, S (Y i)) → StrictMono Y → r ≤ l) :
    ∃ N : ℕ, LinearMap.ker (φ ^ (N + 1)) ⊔ LinearMap.range (φ ^ (N + 1)) = ⊤ := by
  have hsucc : ∀ i : ℕ, LinearMap.range (φ ^ (i + 1)) = (LinearMap.range (φ ^ i)).map φ := fun i => by
    rw [pow_succ', Module.End.mul_eq_comp, LinearMap.range_comp]
  have hle : ∀ i : ℕ, LinearMap.range (φ ^ (i + 1)) ≤ LinearMap.range (φ ^ i) := fun i => by
    rw [pow_succ, Module.End.mul_eq_comp]
    exact LinearMap.range_comp_le_range _ _
  obtain ⟨N, hN⟩ : ∃ N : ℕ, LinearMap.range (φ ^ (N + 1)) = LinearMap.range (φ ^ N) := by
    by_contra h
    push Not at h
    have ha : StrictAnti fun i : ℕ => LinearMap.range (φ ^ i) :=
      strictAnti_nat_of_succ_lt fun i => lt_of_le_of_ne (hle i) (h i)
    have := hl (l + 1) (fun i => LinearMap.range (φ ^ (l + 1 - i.val))) (fun i => hS _) fun i j hij =>
      ha (by have := j.2; have : i.val < j.val := hij; omega)
    omega
  have hst : ∀ m : ℕ, LinearMap.range (φ ^ (N + m)) = LinearMap.range (φ ^ N) := fun m => by
    induction m with
    | zero => rfl
    | succ m ih => rw [← add_assoc, hsucc, ih, ← hsucc, hN]
  refine ⟨N, eq_top_iff.2 fun v _ => ?_⟩
  have : (φ ^ (N + 1)) v ∈ LinearMap.range (φ ^ (N + (N + 2))) := by
    rw [hst, ← hN]; exact ⟨v, rfl⟩
  obtain ⟨w, hw⟩ := this
  refine Submodule.mem_sup.2 ⟨v - (φ ^ (N + 1)) w, ?_, _, ⟨w, rfl⟩, sub_add_cancel _ _⟩
  rw [LinearMap.mem_ker, map_sub, ← hw, ← Module.End.mul_apply, ← pow_add,
    show N + 1 + (N + 1) = N + (N + 2) by omega, sub_self]
end GlobalTheory.StdInfChar
