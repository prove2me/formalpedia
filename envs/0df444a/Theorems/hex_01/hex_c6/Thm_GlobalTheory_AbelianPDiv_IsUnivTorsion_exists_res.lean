-- Prove2me | Theorems.hex_01.hex_c6.Thm_GlobalTheory_AbelianPDiv_IsUnivTorsion_exists_res
-- name    : GlobalTheory.AbelianPDiv.IsUnivTorsion.exists_res
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T20:55:03.787319+00:00
-- url     : https://prove2.me/theorems/01c6b66f-8e48-57ee-bfdc-3cbbcbaf2cc9
-- title:
--   Is Univ Torsion: exists res
-- statement:
--   The Is Univ Torsion construction uses the exists res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsPullbackBaseChange.lean#L289-L325
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsPullbackBaseChange.lean#L289-L325

import Mathlib
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsionTowersOfDivisibleGroup
import Definitions.hex_71.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFiniteAndFlatTorsion
import Definitions.hex_83.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CardTorsionPointsUnconditional
import Definitions.hex_dd.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_NatCardAlgHomEqFinrankOfIsReducedOfIsFractionRin
import Definitions.hex_bd.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPullbackBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj TensorProduct Coalgebra Bialgebra WithConv
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap)
open ReciprocityTheory.ChartRestriction.G.Semi (IsAbelianScheme mulN)
open GlobalTheory.DeRham (spOver spOver_comp)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbelianPDiv
open PDiv
variable {O : Type} [CommRing O] {A : Over (Sp O)} [GrpObj A]
open GlobalTheory.AbelianPDiv.IsUnivTorsion
variable {N : ℕ} {R : Type} [CommRing R] [Algebra O R] {y : SpAlg O R ⟶ A} (h : IsUnivTorsion N y)
  {B : Type} [CommRing B] [Algebra O B]
include h
variable [IsCommMonObj A]

theorem GlobalTheory.AbelianPDiv.IsUnivTorsion.exists_res {M : ℕ} {S : Type} [CommRing S] [Algebra O S] {x : SpAlg O S ⟶ A} (h' : IsUnivTorsion M x)
    (hy : y ^ M = 1) : letI := h.hopfAlgebra; letI := h'.hopfAlgebra; haveI := h'.isCocomm;
    ∃ r : S →ₐc[O] R, Function.Surjective r ∧ RingHom.ker r = torsionIdeal O S N ∧
      spOver (r : S →ₐ[O] R) ≫ x = y := by sorry
