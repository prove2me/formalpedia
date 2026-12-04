-- Prove2me | Theorems.hex_3d.hex_1f.Thm_GlobalTheory_RowTypeInv_red_ent_mul
-- name    : GlobalTheory.RowTypeInv.red_ent_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T07:24:38.138695+00:00
-- url     : https://prove2.me/theorems/3d1ff983-999a-539d-8221-3d8af5a0e9c6
-- title:
--   Row Type Inv: red ent mul
-- statement:
--   The Row Type Inv construction uses the red ent mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LambdaCharMulInvEqOne.lean#L254-L263
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LambdaCharMulInvEqOne.lean#L254-L263

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_35.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharMulInvEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
open GlobalTheory
open GlobalTheory.RowTypeInv
open Formalism.L2.Col.Loc Formalism.L2.Col.LocE
variable {E : Type} [Field E] [NumberField E] [StarRing E] (P : HeightOneSpectrum (𝓞 E)) (q : ℕ)
variable {P q} {k₀ r t n : ℕ} {g : Sp E (n + 0) ≃ₗ[E] Sp E (n + 0)}

theorem GlobalTheory.RowTypeInv.red_ent_mul (hg : g ∈ JG P q k₀ r t n 0) (p : ℕ) (hp : p < n) (p' : ℕ) (hp' : p' < n) :
    ∑ l ∈ Finset.range n, redP P (ent g.toLinearMap p l) * redP P (ent (g⁻¹).toLinearMap l p') =
      if p = p' then 1 else 0 := by sorry
