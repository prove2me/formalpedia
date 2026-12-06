-- Prove2me | Theorems.hex_26.hex_8f.Thm_GlobalTheory_RaynaudTorsionMap_exists_lim_affine
-- name    : GlobalTheory.RaynaudTorsionMap.exists_lim_affine
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:50:53.04608+00:00
-- url     : https://prove2.me/theorems/268fa779-1239-5e15-899b-1c1b5bbf8f3a
-- title:
--   Raynaud Torsion Map: exists lim affine
-- statement:
--   The Raynaud Torsion Map construction uses the exists lim affine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTorsionMap.lean#L22-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTorsionMap.lean#L22-L36

import Mathlib
import Definitions.hex_eb.hex_26.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLatBasisHtLatIffSpanEq
import Definitions.hex_45.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsAdicCompleteOfFiniteBasis
import Definitions.hex_d0.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdicCompleteDualNumber
import Definitions.hex_c4.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsionMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open NumberField IsDedekindDomain
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.L2.Pj GlobalTheory.HTLat GlobalTheory.EigenSplit GlobalTheory.Frames GlobalTheory.AllWt GlobalTheory.CompHt
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.RaynaudTorsionMap
open GlobalTheory.KernelNoTorsion GlobalTheory.TangentPow GlobalTheory.TorsionCharacter GlobalTheory.HTLat.OmegaRank

theorem GlobalTheory.RaynaudTorsionMap.exists_lim_affine {p : ℕ} {O A B : Type} [CommRing O] [CommRing A] [Algebra O A] [CommRing B]
    [Algebra O B] (hc : IsAdicComplete (Ideal.span {(p : B)}) B)
    (y : ∀ m : ℕ, specO O (B ⧸ Ideal.span {(p : B) ^ m}) ⟶ specO O A)
    (hy : ∀ m : ℕ, ptMap (Ideal.Quotient.factorₐ O (Ideal.span_singleton_le_span_singleton.mpr
      (pow_dvd_pow (p : B) (Nat.le_succ m)))) ≫ y (m + 1) = y m) :
    ∃ Q : specO O B ⟶ specO O A, ∀ m, ptMap (redR p O B m) ≫ Q = y m := by sorry
