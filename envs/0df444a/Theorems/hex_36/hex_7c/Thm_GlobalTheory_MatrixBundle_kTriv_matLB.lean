-- Prove2me | Theorems.hex_36.hex_7c.Thm_GlobalTheory_MatrixBundle_kTriv_matLB
-- name    : GlobalTheory.MatrixBundle.kTriv_matLB
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:47:39.980412+00:00
-- url     : https://prove2.me/theorems/367cce09-5891-4b58-8076-4358297b6bcb
-- title:
--   Matrix Bundle: k Triv mat LB
-- statement:
--   The Matrix Bundle construction uses the k Triv mat LB property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/EqOneOfUnimodular.lean#L191-L245
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/EqOneOfUnimodular.lean#L191-L245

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
open CechPic
variable {S : Scheme.{0}} {A G : Over S} {n : ℕ}
variable [GrpObj A] [IsCommMonObj A] [GrpObj G] {P : LB (A ⊗ A).left} (hP : P.IsLB) {pr : Fin n → (G ⟶ A)}
  {W : Matrix (Fin n) (Fin n) ℤ}
variable (hb : IsSymBilin (cls P hP)) (hpr : ∀ u, IsMonHom (pr u))
include hb hpr

theorem GlobalTheory.MatrixBundle.kTriv_matLB (hu : ∀ (T : Over S) (y : Fin n → (T ⟶ A)), ∃! x : T ⟶ G, ∀ u, x ≫ pr u = y u)
    (hW : (W + W.transpose).det = 1)
    (hnd : ∀ (T : Over S) (x : T ⟶ A), (∃ t : (P.pull (lift (snd A T ≫ x) (fst A T)).left).Gen, t.IsGen) → x = 1) :
    Out.KTriv G (matLB P pr W) := by sorry
