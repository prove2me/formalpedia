-- Prove2me | solution 1 for GlobalTheory.UnipRadUnit.decomp
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:03:19.779621+00:00
-- url     : https://prove2.me/submissions/8b498a46-f9ae-4584-bfbc-b2b53418c96a

import Mathlib
import Definitions.hex_33.hex_82.Def_Formalism_PeriodIntegrals_DSInfCharCap
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_ba.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HyperbolicPairInFirstFlagSpace
import Theorems.hex_0e.hex_73.Thm_GlobalTheory_UnipRadUnit_RadCond_add
import Theorems.hex_1f.hex_3e.Thm_GlobalTheory_UnipRadUnit_RadCond_smul
import Theorems.hex_3d.hex_c5.Thm_GlobalTheory_UnipRadUnit_RadCond_sub
import Theorems.hex_40.hex_cc.Thm_GlobalTheory_UnipRadUnit_expG_mem_flagN
import Theorems.hex_1e.hex_56.Thm_GlobalTheory_UnipRadUnit_im_mem
import Theorems.hex_f4.hex_28.Thm_GlobalTheory_UnipRadUnit_re_mem
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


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
open GlobalTheory GlobalTheory.UnipRadUnit
variable {n : ℕ}
theorem solution {ε : Fin n → Bool} {a : ℕ} {j : Fin a → ℕ}
    {W : Fin (a + 1) → Submodule ℂ (Fin n → ℂ)} (h : 0 < a) (hW : IsIsoFlag ε j W) (hj : j ⟨0, h⟩ = 1)
    {e : Fin n → ℂ} (he : e ∈ W ⟨1, Nat.succ_lt_succ h⟩) (he0 : e ≠ 0)
    {Z : Matrix (Fin n) (Fin n) ℂ} (hZ : RadCond ε e Z) (hθ : RadCond ε e (theta ε Z)) :
    ∃ X X' : Matrix (Fin n) (Fin n) ℂ, X ∈ lieSet ε ∧ X' ∈ lieSet ε ∧ (∀ t, expG ε X t ∈ flagN ε W) ∧
      (∀ t, expG ε X' t ∈ flagN ε W) ∧ Z = X + Complex.I • X' := by
  refine ⟨(2⁻¹ : ℂ) • (Z + theta ε Z), (Complex.I / 2) • (theta ε Z - Z), re_mem ε Z, im_mem ε Z,
    expG_mem_flagN h hW hj he he0 (re_mem ε Z) ((hZ.add hθ).smul _),
    expG_mem_flagN h hW hj he he0 (im_mem ε Z) ((hθ.sub hZ).smul _), ?_⟩
  rw [smul_smul, show Complex.I * (Complex.I / 2) = -2⁻¹ by rw [← mul_div_assoc, Complex.I_mul_I]; ring]
  module
