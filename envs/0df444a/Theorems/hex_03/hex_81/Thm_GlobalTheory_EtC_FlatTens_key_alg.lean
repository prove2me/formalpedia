-- Prove2me | Theorems.hex_03.hex_81.Thm_GlobalTheory_EtC_FlatTens_key_alg
-- name    : GlobalTheory.EtC.FlatTens.key_alg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:23:54.219641+00:00
-- url     : https://prove2.me/theorems/03817b98-0281-594d-8c9c-80bc2686f25e
-- title:
--   Flat Tens: key alg
-- statement:
--   The Flat Tens construction uses the key alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatTensorOfFlatComplexes.lean#L164-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatTensorOfFlatComplexes.lean#L164-L196

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_96.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocForallFinset
import Definitions.hex_a7.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatTensorOfFlatComplexes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open scoped DirectSum TensorProduct
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.FlatTens
open TensorProduct LinearMap

theorem GlobalTheory.EtC.FlatTens.key_alg {S A B I J : Type*} [CommRing S] [AddCommGroup A] [Module S A] [AddCommGroup B] [Module S B]
    [AddCommGroup I] [Module S I] [AddCommGroup J] [Module S J] (f : A →ₗ[S] I) (g : B →ₗ[S] J) (y : A ⊗[S] B)
    (hy : TensorProduct.map f g y = 0) :
    ∃ (A0 : Submodule S A) (B0 : Submodule S B) (I1 : Submodule S I) (J1 : Submodule S J) (hA : A0 ≤ I1.comap f)
      (hB : B0 ≤ J1.comap g) (y0 : A0 ⊗[S] B0), I1.FG ∧ J1.FG ∧ TensorProduct.map A0.subtype B0.subtype y0 = y ∧
      TensorProduct.map (f.restrict hA) (g.restrict hB) y0 = 0 := by sorry
