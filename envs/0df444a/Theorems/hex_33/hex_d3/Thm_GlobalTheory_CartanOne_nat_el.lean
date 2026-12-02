-- Prove2me | Theorems.hex_33.hex_d3.Thm_GlobalTheory_CartanOne_nat_el
-- name    : GlobalTheory.CartanOne.nat_el
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T10:37:41.075758+00:00
-- url     : https://prove2.me/theorems/33d32f38-afa9-55e8-9b66-16eb19930e01
-- title:
--   Cartan One: nat el
-- statement:
--   The Cartan One construction uses the nat el property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CartanQuasiIsoOfLocalQuasiIsoBoundedBelowDescent.lean#L12-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CartanQuasiIsoOfLocalQuasiIsoBoundedBelowDescent.lean#L12-L15

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_fc.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartanZero
import Definitions.hex_30.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeMapFApply
import Definitions.hex_bf.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExactAtOfProd
import Definitions.hex_b3.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartanQuasiIsoOfLocalQuasiIsoBoundedBelowDescent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
open GlobalTheory GlobalTheory.CartanOne
variable {T : Type 1} [Category.{0} T]

theorem GlobalTheory.CartanOne.nat_el {C D : T ⥤ AbCx} (φ : C ⟶ D) {U V : T} (g : U ⟶ V) (n : ℤ) (c : (C.obj U).X n) :
    (φ.app V).f n ((C.map g).f n c) = (D.map g).f n ((φ.app U).f n c) := by sorry
