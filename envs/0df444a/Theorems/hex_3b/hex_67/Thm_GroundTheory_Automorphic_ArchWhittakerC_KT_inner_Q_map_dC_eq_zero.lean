-- Prove2me | Theorems.hex_3b.hex_67.Thm_GroundTheory_Automorphic_ArchWhittakerC_KT_inner_Q_map_dC_eq_zero
-- name    : GroundTheory.Automorphic.ArchWhittakerC.KT.inner_Q_map_dC_eq_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:42:18.127825+00:00
-- url     : https://prove2.me/theorems/3b67abdb-bdf6-5997-a9fc-150408933740
-- title:
--   KT: inner Q map d C eq zero
-- statement:
--   The KT construction uses the inner Q map d C eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/ComplexWhittaker/MultOneC.lean#L103-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/ComplexWhittaker/MultOneC.lean#L103-L124

import Mathlib
import Definitions.hex_a0.hex_ac.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_ComplexWhittaker_IsClosedDivisorComponent
import Definitions.hex_31.hex_20.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_ComplexWhittaker_MultOneC
import Theorems.hex_b8.hex_d5.Thm_GroundTheory_Automorphic_ArchWhittaker_eq_smul_one_of_commute
import Theorems.hex_10.hex_e4.Thm_GroundTheory_Automorphic_ArchWhittaker_eq_zero_of_forall_inner_map
import Theorems.hex_a7.hex_fa.Thm_GroundTheory_Automorphic_ArchWhittaker_topologicalClosure_span_orbit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.ArchWhittakerC
open GroundTheory.Automorphic.ArchWhittakerC.KT
open Matrix MeasureTheory Complex Finset
open GroundTheory.Automorphic.ArchWhittaker (topologicalClosure_span_orbit eq_zero_of_forall_inner_map
  eq_smul_one_of_commute)
open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexConjugate
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (σ : UnitaryRep GL2C H)

theorem GroundTheory.Automorphic.ArchWhittakerC.KT.inner_Q_map_dC_eq_zero (n : ℕ) (q : ℤ) {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) (hij : i ≠ j)
    (d₁ d₂ : ℝ) (h₁ : 0 < d₁) (h₂ : 0 < d₂) (x y : H) :
    ⟪Q σ n q j y, σ (dC d₁ d₂ h₁ h₂) (Q σ n q i x)⟫_ℂ = 0 := by sorry
