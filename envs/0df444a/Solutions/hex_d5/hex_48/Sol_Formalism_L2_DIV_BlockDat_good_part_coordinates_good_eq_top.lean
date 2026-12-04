-- Prove2me | solution 1 for Formalism.L2.DIV.BlockDat.good_part_coordinates_good_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:39:24.189278+00:00
-- url     : https://prove2.me/submissions/0931f4dc-fed5-4be2-808d-1e0e0dca189e

import Mathlib
import Definitions.hex_ee.hex_78.Def_Formalism_LocalToGlobal_Divisibility_RowLat
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_14.hex_05.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_SecondStepGluing
import Definitions.hex_78.hex_dd.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_PlaceSumSquares
import Definitions.hex_47.hex_f2.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_LocBasis
import Definitions.hex_c0.hex_97.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ConjTransposeEqOfPosDef
import Definitions.hex_8c.hex_29.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ReductionLemmaFirst
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Theorems.hex_6c.hex_ea.Thm_Formalism_L2_DIV_BlockDat_mem_goodPart_iff
import Theorems.hex_2d.hex_ae.Thm_Formalism_L2_DIV_BlockDat_gaOp_mul
import Theorems.hex_e1.hex_9b.Thm_Formalism_L2_DIV_BlockDat_gaOp_fix
import Theorems.hex_1f.hex_f2.Thm_Formalism_L2_DIV_BlockDat_mem_goodF
import Theorems.hex_69.hex_45.Thm_Formalism_L2_DIV_good_at_spec
import Theorems.hex_7c.hex_b6.Thm_Formalism_L2_DIV_idemOf_mul_self
import Theorems.hex_d0.hex_ec.Thm_Formalism_L2_DIV_level_idempotent_bot


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.L2.Indef
open Formalism.L2.DIV.BlockDat
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
  (B : BlockDat K G Pl0) (ℓ : Lvl K G)
namespace Formalism.L2.DIV.BlockDat
theorem _root_.solution {v0 : InfinitePlace K} (hv0 : IsConjAt v0) (hX : ∀ χ ∈ ℓ.X, IsAbsIrrChar χ) :
    B.inV0 ℓ (B.goodF ℓ.X) = ⊤ := by
  rw [eq_top_iff]
  intro u _
  rw [mem_goodPart_iff, B.mem_goodF hv0 hX]
  have hidem : goodAt ℓ.X ℓ.P ℓ.ψ * goodAt ℓ.X ℓ.P ℓ.ψ = goodAt ℓ.X ℓ.P ℓ.ψ :=
    (good_at_spec K v0 hv0 G ℓ.X hX ℓ.P ℓ.ψ).idem
  have ha0a : goodAt ℓ.X (⊥ : Subgroup G) 1 * goodAt ℓ.X ℓ.P ℓ.ψ = goodAt ℓ.X ℓ.P ℓ.ψ := by
    rw [goodAt, goodAt, level_idempotent_bot K G 1, mul_one, ← mul_assoc, idemOf_mul_self ℓ.X hX]
  have hAφ := B.gaOp_fix ℓ hidem u
  conv_lhs => rw [← hAφ]
  rw [← gaOp_mul, ha0a, hAφ]
end Formalism.L2.DIV.BlockDat
