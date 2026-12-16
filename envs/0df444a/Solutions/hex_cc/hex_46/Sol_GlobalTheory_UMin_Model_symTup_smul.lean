-- Prove2me | solution 1 for GlobalTheory.UMin.Model.symTup_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T19:58:23.754506+00:00
-- url     : https://prove2.me/submissions/3b4d2058-87fa-4895-852e-5e243e84bc53

import Mathlib
import Definitions.hex_24.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SymTupOne
import Definitions.hex_0d.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGeneratorThetaPointNormalisedThetaConstant
import Definitions.hex_18.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGeneratorThetaConstantsOverAlgClosedExtens
import Definitions.hex_7f.hex_70.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_ExistsGeneratorOfIsField
import Definitions.hex_b3.hex_db.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TorsionPointsFieldExtension
import Definitions.hex_41.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SecCoordBcScaleUnique
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_3f.hex_06.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsGrpObjPolarised
import Definitions.hex_a8.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaCoordinatesExistUniqueSeparatePoints
import Definitions.hex_e8.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomExtOfSecCoord
import Definitions.hex_52.hex_23.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SymAtOfThList
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_65.hex_46.Thm_GlobalTheory_UT_SmallPoint_Ev_mul_pow
import Theorems.hex_59.hex_51.Thm_GlobalTheory_ZH_GlobalGen_IsSec_mul_pow
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZM GlobalTheory.Ex.OneGen GlobalTheory.ThetaPtMove
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.UMin GlobalTheory.UMin.Model
namespace GlobalTheory.UMin.Model
theorem _root_.solution {R : Type} [CommRing R] {N : ℕ} (c : Fin N → R) (t : R) (j : Fin N) :
    symTup (fun a => t * c a) j = t ^ N.factorial * symTup c j := by
  have hd : ((j : ℕ) + 1) * (N.factorial / ((j : ℕ) + 1)) = N.factorial :=
    Nat.mul_div_cancel' (Nat.dvd_factorial (Nat.succ_pos _) j.2)
  have : (Finset.univ.val.map fun a => t * c a).esymm ((j : ℕ) + 1) =
      t ^ ((j : ℕ) + 1) * (Finset.univ.val.map c).esymm ((j : ℕ) + 1) := by
    rw [Finset.esymm_map_val, Finset.esymm_map_val, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.1 hs).2]
  rw [symTup, symTup, this, mul_pow, ← pow_mul, hd]
end GlobalTheory.UMin.Model
