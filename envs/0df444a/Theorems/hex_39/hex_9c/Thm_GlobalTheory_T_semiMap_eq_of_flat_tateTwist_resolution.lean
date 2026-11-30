-- Prove2me | Theorems.hex_39.hex_9c.Thm_GlobalTheory_T_semiMap_eq_of_flat_tateTwist_resolution
-- name    : GlobalTheory.T.semiMap_eq_of_flat_tateTwist_resolution
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T00:14:13.915568+00:00
-- url     : https://prove2.me/theorems/399ccf9d-2c83-519b-a3a6-77f70d763a51
-- title:
--   T: semi Map eq of flat tate Twist resolution
-- statement:
--   The T construction uses the semi Map eq of flat tate Twist resolution property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemiMapEqOfFlatTateTwistResolutionStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemiMapEqOfFlatTateTwistResolutionStatement.lean#L8-L9

import Mathlib
import Definitions.hex_7a.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiMapEqOfFlatTateTwistResolution
import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_34.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiMapEqOfFlatTateTwistResolutionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.semiMap_eq_of_flat_tateTwist_resolution : ∀ (Q q : ℕ) [NeZero Q], q ∣ Q → ∀ (k : ℤ) {T : Cx (ZMod Q)} (e : ∀ U : Scheme.{0}, Prim Q Γ(U, ⊤) → Sec (T.X 0) U), IsTwRes Q k T e → (∀ t, FlatS (T.X t)) → ∀ σ σ' : SemiMap T (res _ (tw q k)), (∀ (U : Scheme.{0}) (ζ : Prim Q Γ(U, ⊤)), σ.app U 0 (e U ζ) = σ'.app U 0 (e U ζ)) → ∀ (E : Spc) (n : ℤ) (x : CohomologyClass ((chains (ZMod Q)).obj E) T n), σ.op.app E n x = σ'.op.app E n x := by sorry
