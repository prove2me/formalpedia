-- Prove2me | Theorems.hex_1d.hex_0b.Thm_GlobalTheory_EtC_TrGal_splitBy_of_equiv
-- name    : GlobalTheory.EtC.TrGal.splitBy_of_equiv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:57:54.897148+00:00
-- url     : https://prove2.me/theorems/1d0b2aa4-7524-583a-9066-54dbd2f10e70
-- title:
--   Tr Gal: split By of equiv
-- statement:
--   The Tr Gal construction uses the split By of equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTraceFiniteEtaleGaloisCoverLadic.lean#L15-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTraceFiniteEtaleGaloisCoverLadic.lean#L15-L27

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_06.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Divisors_E5
import Definitions.hex_b6.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTraceOfFiniteEtaleDegree
import Definitions.hex_19.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTraceFiniteEtaleGaloisCoverLadic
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
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.TrGal
open GlobalTheory.EtC.Tr GlobalTheory.EtC.TrDeg
variable (R : Type) [CommRing R]

theorem GlobalTheory.EtC.TrGal.splitBy_of_equiv {Y X V : Scheme.{0}} (f : Y ⟶ X) (y : V ⟶ X) {G : Type} {m : ℕ} (e : Fin m ≃ G)
    (a : G → (V ⟶ Y)) (ha : ∀ g, a g ≫ f = y)
    (h : IsIso (Sigma.desc (fun g => pullback.lift (a g) (𝟙 V) (by rw [ha g, Category.id_comp])) :
      ∐ (fun _ : G => V) ⟶ pullback f y)) : SplitBy f y (fun j => a (e j)) := by sorry
