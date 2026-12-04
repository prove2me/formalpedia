-- Prove2me | solution 1 for Formalism.L2.DIV.BlockDat.lvlNab_lat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T09:47:43.173514+00:00
-- url     : https://prove2.me/submissions/61e0f39f-2c75-4d7a-be1b-6ea32589582c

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
import Theorems.hex_ac.hex_55.Thm_Formalism_L2_DIV_BlockDat_nab_lat
import Theorems.hex_53.hex_6f.Thm_Formalism_DivisionValues_exponent_index_lattice_cut_isLattice
import Theorems.hex_d1.hex_75.Thm_Formalism_L2_DIV_image_idempotent_spec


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
variable {B ℓ} {Z : Submodule K B.S.Forms} {v0 : InfinitePlace K} (hv0 : IsConjAt v0) {s : ℕ} (h : B.Ok s)
  (hX : ∀ χ ∈ ℓ.X, IsAbsIrrChar χ)
include hv0 h hX
namespace Formalism.L2.DIV.BlockDat
theorem _root_.solution : Submodule.IsLattice K (B.S.lvlNab B.r ℓ.P ℓ.ψ) :=
  exponent_index_lattice.cut_isLattice _ (image_idempotent_spec K B.S.dim (B.S.gaMat B.r (lvlIdem ℓ.P ℓ.ψ))).1 _
    (nab_lat (ℓ := ℓ) hv0 h hX)
end Formalism.L2.DIV.BlockDat
