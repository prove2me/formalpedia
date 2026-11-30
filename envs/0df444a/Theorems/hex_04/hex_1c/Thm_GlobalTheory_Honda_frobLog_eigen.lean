-- Prove2me | Theorems.hex_04.hex_1c.Thm_GlobalTheory_Honda_frobLog_eigen
-- name    : GlobalTheory.Honda.frobLog_eigen
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T08:47:21.220137+00:00
-- url     : https://prove2.me/theorems/041c71a5-684b-5dd6-a9e2-0560764c7a03
-- title:
--   Honda: frob Log eigen
-- statement:
--   The Honda construction uses the frob Log eigen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HondaFrobeniusTwistLogEigenModPrime.lean#L45-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HondaFrobeniusTwistLogEigenModPrime.lean#L45-L134

import Mathlib
import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_57.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SubstCongrModPrimeOfIntegralDerivativeStatement
import Definitions.hex_bc.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PowPrimePowSubFrobeniusTwistNormLeStatement
import Definitions.hex_c8.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HondaFrobeniusTwistLogEigenModPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.Honda
open GlobalTheory GlobalTheory.Honda

theorem GlobalTheory.Honda.frobLog_eigen : ∀ (K : Type) [NormedField K] [IsUltrametricDist K] [CharZero K] (l : ℕ) (σ : K →+* K),
    Unr K l σ → ∀ (f e : K⟦X⟧), IntLog f e → ∀ w : K, CoefLe 1 (Formalism.L2.Th1.C.mulBy f e w) →
    ∀ (i : ℕ), 0 < i → CoefLe ‖(l : K)‖ ((frobOp σ l i f).subst (Formalism.L2.Th1.C.mulBy f e w) -
      C ((σ ^ i) w) * frobOp σ l i f) := by sorry
