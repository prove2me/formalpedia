-- Prove2me | Theorems.hex_31.hex_83.Thm_GlobalTheory_MatrixBundle_eq_one_of_unimodular
-- name    : GlobalTheory.MatrixBundle.eq_one_of_unimodular
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:45:19.323456+00:00
-- url     : https://prove2.me/theorems/3183cac0-8dfd-495e-a9a4-d27df2a0593b
-- title:
--   Matrix Bundle: eq one of unimodular
-- statement:
--   The Matrix Bundle construction uses the eq one of unimodular property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/EqOneOfUnimodular.lean#L91-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/EqOneOfUnimodular.lean#L91-L101

import Mathlib
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_af.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LineBundleIsoLinCombSymmBiadditiveSubstitution
import Definitions.hex_6a.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaLinComb
import Definitions.hex_fa.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EqOneOfUnimodular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.MatrixBundle
variable {H M : Type*} [CommGroup H] [AddCommGroup M] {n : ℕ}
variable {B : H → H → M} (hB : ∀ x x' y, B (x * x') y = B x y + B x' y) (hs : ∀ x y, B x y = B y x)
include hB hs
omit hB hs

theorem GlobalTheory.MatrixBundle.eq_one_of_unimodular {E : Matrix (Fin n) (Fin n) ℤ} (hE : E.det = 1) (x : Fin n → H)
    (h : ∀ v, ∏ u, x u ^ E u v = 1) (u : Fin n) : x u = 1 := by sorry
