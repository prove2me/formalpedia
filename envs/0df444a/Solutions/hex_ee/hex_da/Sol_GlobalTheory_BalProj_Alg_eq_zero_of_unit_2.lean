-- Prove2me | solution 2 for GlobalTheory.BalProj.Alg.eq_zero_of_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T22:27:08.782569+00:00
-- url     : https://prove2.me/submissions/964da2c8-a2e6-4ae8-a84a-b2c8ecdbc2b4

import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_43.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidChart
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_d5.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigRank
import Definitions.hex_03.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BalancedSymmetricLieTensorsFiniteProjectiveRank
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj Matrix TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.KS (rsT pbT C1 IsCoc IsCob)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.RayEv (Ray)
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.LogKSChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.BalProj GlobalTheory.BalProj.Alg
open Module
variable {O R J : Type} [CommRing R] [Fintype J] {n : ℕ} {A : O → Matrix (Fin n) (Fin n) R} {χ : J → O → R}
  {P : J → Matrix (Fin n) (Fin n) R}
namespace GlobalTheory.BalProj.Alg
theorem _root_.solution {M : Type} [AddCommGroup M] [Module R M] {x y : R} (h : IsUnit (x - y)) {v : M}
    (hv : x • v = y • v) : v = 0 := by
  rw [← sub_eq_zero, ← sub_smul] at hv
  exact (h.smul_eq_zero).1 hv
end GlobalTheory.BalProj.Alg
