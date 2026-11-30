-- Prove2me | Theorems.hex_29.hex_dd.Thm_UpperTheory_V_CA_f_gma
-- name    : UpperTheory.V.CA.f_gma
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:11:17.659213+00:00
-- url     : https://prove2.me/theorems/29dd08b7-4534-5066-81e6-ef06d2651cf1
-- title:
--   CA: f gma
-- statement:
--   The CA construction uses the f gma property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebraHeight/FgChi.lean#L33-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebraHeight/FgChi.lean#L33-L75

import Definitions.hex_7e.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_FinDefs
import Definitions.hex_c0.hex_1c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DUnit
import Definitions.hex_f3.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DLiftIdem
import Definitions.hex_cb.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DIdemRank
import Definitions.hex_74.hex_40.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_HomTwo
import Definitions.hex_08.hex_7a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_FgChi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct IsLocalRing Polynomial UpperTheory.V.W UpperTheory.V.Alg UpperTheory.V.CA

theorem UpperTheory.V.CA.f_gma :
    ∀ {n : ℕ} {B E k : Type} [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [IsAdicComplete (maximalIdeal B) B] [Ring E] [Algebra B E] [Field k] [Algebra B k] [IsLocalHom (algebraMap B k)] (D : Det n B E) (π : E →ₐ[B] (Fin n → k)), D.IsCH → Function.Surjective π → (∀ x, (D.chi x).map (algebraMap B k) = ∏ i, (X - C (π x i))) → (∀ x, π x = 0 ↔ x ∈ Ring.jacobson E) ∧ ∃ e : Fin n → E, IsGMA D e ∧ ∀ i, π (e i) = Pi.single i 1 := by sorry
