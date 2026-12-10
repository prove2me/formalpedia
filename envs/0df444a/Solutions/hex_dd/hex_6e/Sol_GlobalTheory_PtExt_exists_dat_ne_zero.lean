-- Prove2me | solution 1 for GlobalTheory.PtExt.exists_dat_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T10:48:29.482644+00:00
-- url     : https://prove2.me/submissions/15787fe0-3abf-4f04-ac05-7015204bb8b3

import Mathlib
import Definitions.hex_39.hex_e4.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsUniquePairsToTower_c0fcb6aee1943f7a
import Definitions.hex_23.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFormPrimNeZero
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDatNeZero
import Theorems.hex_69.hex_ef.Thm_GlobalTheory_PtExt_prim_dlog_ne_zero
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR IsTangent)
open ReciprocityTheory.ChartRestriction.G.Semi (IsAbelianScheme LB RigLB CubicalStr Theta thφ thε thK x3)
open GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.PDiv
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PtExt
variable {R : Type} [CommRing R]
variable {A : Over (Sp R)} [GrpObj A] {p : ℕ} {G : PDivGroup p R}
variable {t : G.TorsionTower A} {c : primDR A} (d : Dat t c)
namespace GlobalTheory.PtExt
theorem _root_.solution (R : Type) [CommRing R] [Nontrivial R] (p : ℕ) [Fact p.Prime] :
    ∃ c, Nonempty (Dat (PDivGroup.muTower p R) c) ∧ c ≠ 0 :=
  ⟨_, ⟨Dat.dlog p R⟩, prim_dlog_ne_zero⟩
end GlobalTheory.PtExt
