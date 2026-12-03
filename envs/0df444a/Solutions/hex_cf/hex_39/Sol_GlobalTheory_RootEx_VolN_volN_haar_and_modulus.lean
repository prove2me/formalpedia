-- Prove2me | solution 1 for GlobalTheory.RootEx.VolN.volN_haar_and_modulus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T05:35:13.868282+00:00
-- url     : https://prove2.me/submissions/88668daf-c3a1-48e1-bdf4-76350051cc7e

import Mathlib
import Definitions.hex_49.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SimpleSum
import Definitions.hex_62.hex_14.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SimpleSumRowCol
import Definitions.hex_33.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SecondCountableAndT2LocalField
import Definitions.hex_2b.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LinearChangeOfVariablesLocalFieldMatrix
import Definitions.hex_79.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RootExchangeUnipotentHaarAndModulus
import Theorems.hex_6c.hex_80.Thm_GlobalTheory_RootEx_VolN_isClosed_N
import Theorems.hex_7b.hex_06.Thm_GlobalTheory_RootEx_VolN_isClosed_R
import Theorems.hex_6f.hex_80.Thm_GlobalTheory_RootEx_VolN_isHaarMeasure_volN
import Theorems.hex_90.hex_3a.Thm_GlobalTheory_RootEx_VolN_isMulRightInvariant_volN
import Theorems.hex_71.hex_f8.Thm_GlobalTheory_RootEx_VolN_integral_conj_volN

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.RootEx
noncomputable section
open GlobalTheory GlobalTheory.RootEx GlobalTheory.RootEx.VolN
namespace GlobalTheory.RootEx.VolN
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [MeasurableSpace k] [BorelSpace k] (n : Type) [Fintype n] [DecidableEq n] (c p : ℕ) (_ : 1 ≤ p) (_ : p ≤ c) (ν : Measure k) [ν.IsAddHaarMeasure], IsClosed (N k n c p : Set (GL (n ⊕ Fin c) k)) ∧ IsClosed (R k n c p : Set (GL (n ⊕ Fin c) k)) ∧ (volN ν n c p).IsHaarMeasure ∧ (volN ν n c p).IsMulRightInvariant ∧ ∀ (x : GL n k) (f : GL (n ⊕ Fin c) k → ℂ), ∫ u : N k n c p, f (embX c x * (u : GL (n ⊕ Fin c) k) * (embX c x)⁻¹) ∂(volN ν n c p) = (nabs k (Matrix.GeneralLinearGroup.det x) ^ (-((c : ℝ) + 1 - 2 * p))) • ∫ u : N k n c p, f u ∂(volN ν n c p) :=
  fun _ _ _ _ _ _ _ _ _ _ _ p h1 hp ν _ =>
    ⟨isClosed_N p, isClosed_R p, isHaarMeasure_volN ν p, isMulRightInvariant_volN ν p,
      integral_conj_volN ν h1 hp⟩
end GlobalTheory.RootEx.VolN
