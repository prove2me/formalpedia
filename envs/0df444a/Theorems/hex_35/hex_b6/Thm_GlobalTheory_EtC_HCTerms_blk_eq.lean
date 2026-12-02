-- Prove2me | Theorems.hex_35.hex_b6.Thm_GlobalTheory_EtC_HCTerms_blk_eq
-- name    : GlobalTheory.EtC.HCTerms.blk_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T10:25:23.851364+00:00
-- url     : https://prove2.me/theorems/35b6f0ff-1643-5995-986e-f01ada734cbd
-- title:
--   HCTerms: blk eq
-- statement:
--   The HCTerms construction uses the blk eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HCXBijective.lean#L46-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HCXBijective.lean#L46-L50

import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_b9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HCXBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.HCTerms
variable (R : Type) [CommRing R]
variable {R}

theorem GlobalTheory.EtC.HCTerms.blk_eq {E : Spc} {F : Shv R} {n : ℤ} (g : ∀ k : ℕ, (free R).obj (E.obj (op (SimplexCategory.mk k))) ⟶ (res R F).X (n - k))
    (k m : ℕ) (hm : m = k) (h1 : -(k : ℤ) = -(m : ℤ)) (h2 : n - m = n - k) :
    blk g (-(k : ℤ)) (n - k) m h1 h2 = (chainsXIso R E k).hom ≫ g k := by sorry
