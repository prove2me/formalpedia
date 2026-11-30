-- Prove2me | Theorems.hex_3c.hex_7e.Thm_UpperTheory_V_Z_Tf_L4_not_intertwine
-- name    : UpperTheory.V.Z.Tf.L4.not_intertwine
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:23:31.083562+00:00
-- url     : https://prove2.me/theorems/3c7e9209-37fc-5a66-9671-a674a4a2c97d
-- title:
--   L4: not intertwine
-- statement:
--   The L4 construction uses the not intertwine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GL4HoweTheory/InjMat.lean#L195-L247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GL4HoweTheory/InjMat.lean#L195-L247

import Definitions.hex_96.hex_d4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_HoweSpace
import Definitions.hex_f5.hex_76.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL4HoweTheory_InjMat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Tf UpperTheory.V.Z.Tf.L4
variable {E : Type} [Field E] [ValuativeRel E] {n : ℕ} {r s t : ValueGroupWithZero E} {A B M N : Matrix (Fin n) (Fin n) E}
variable [TopologicalSpace E] [IsNonarchimedeanLocalField E]

theorem UpperTheory.V.Z.Tf.L4.not_intertwine (p : Eˣ) (hp : valuation E (p : E) < 1) (ψ : AddChar E Circle)
    (hψ : ∀ x : E, valuation E ((p : E) * p) < valuation E x → ∃ y, valuation E y ≤ valuation E x ∧ ψ y ≠ 1)
    (u : GL (Fin n) E) (hu : u ∈ GlobalTheory.SmGL.unipB E (Fin n)) (h : ¬ Bd (valuation E (p : E)) ((u : Matrix (Fin n) (Fin n) E) - 1)) :
    ∃ k : GL (Fin n) E, Bd (valuation E (p : E)) ((k : Matrix (Fin n) (Fin n) E) - 1) ∧
      Bd (valuation E (p : E)) (((u * k * u⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) - 1) ∧
      ψ (GlobalTheory.Whittaker.superDiag (u * k * u⁻¹)) ≠ ψ (GlobalTheory.Whittaker.superDiag k) := by sorry
