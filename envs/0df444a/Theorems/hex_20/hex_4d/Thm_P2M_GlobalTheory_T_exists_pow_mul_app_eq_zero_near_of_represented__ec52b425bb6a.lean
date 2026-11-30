-- Prove2me | Theorems.hex_20.hex_4d.Thm_P2M_GlobalTheory_T_exists_pow_mul_app_eq_zero_near_of_represented__ec52b425bb6a
-- name    : P2M_GlobalTheory_T_exists_pow_mul_app_eq_zero_near_of_represented__ec52b425bb6a
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:33:17.118442+00:00
-- url     : https://prove2.me/theorems/204db06f-db04-43c6-8e9b-b3652162cb01
-- title:
--   P2 M Global Theory T exists pow mul app eq zero near of represented  ec52b425bb6a: P2 M Global Theory T exists pow mul app eq zero near of represented  ec52b425bb6a
-- statement:
--   The P2 M Global Theory T exists pow mul app eq zero near of represented  ec52b425bb6a construction uses the P2 M Global Theory T exists pow mul app eq zero near of represented  ec52b425bb6a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPowMulAppEqZeroNearOfRepresentedStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPowMulAppEqZeroNearOfRepresentedStatement.lean#L6-L7

import Mathlib
import Definitions.hex_ae.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowMulAppEqZeroNearOfRepresented
import Mathlib
import Definitions.hex_80.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowMulAppEqZeroNearOfRepresentedStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory TopologicalSpace
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_exists_pow_mul_app_eq_zero_near_of_represented__ec52b425bb6a : ∀ (S : Scheme.{0}) (Φ : ∀ (T : Scheme.{0}), (T ⟶ S) → Prop), (∀ (T T' : Scheme.{0}) (t : T ⟶ S) (u : T' ⟶ T), Φ T t → Φ T' (u ≫ t)) → ∀ (U : S.Opens) (Z : Scheme.{0}) (i : Z ⟶ U), IsClosedImmersion i → (∀ (T : Scheme.{0}) (t : T ⟶ U), Φ T (t ≫ U.ι) ↔ ∃ z : T ⟶ Z, z ≫ i = t) → ∀ (W : S.Opens) (s c : Γ(S, W)), (∀ (T : Scheme.{0}) (t : T ⟶ S), Φ T t → (t.app (S.basicOpen s)).hom ((S.presheaf.map (homOfLE (S.basicOpen_le s)).op).hom c) = 0) → ∀ y : S, y ∈ U → y ∈ W → ∃ (V : S.Opens) (hV : V ≤ W), y ∈ V ∧ ∃ n : ℕ, ∀ (T : Scheme.{0}) (t : T ⟶ S), Φ T t → (t.app V).hom ((S.presheaf.map (homOfLE hV).op).hom (s ^ n * c)) = 0 := by sorry

alias «GlobalTheory».«T».«exists_pow_mul_app_eq_zero_near_of_represented'» := P2M_GlobalTheory_T_exists_pow_mul_app_eq_zero_near_of_represented__ec52b425bb6a
