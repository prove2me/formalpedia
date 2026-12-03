-- Prove2me | solution 1 for Formalism.L2.DIV.BlockDat.lf_exists_occurs_of_mem_resSet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:07:36.106185+00:00
-- url     : https://prove2.me/submissions/15b08508-f7af-4dec-8b39-1bc4538b7782

import Mathlib
import Definitions.hex_dd.hex_d9.Def_Formalism_LocalToGlobal_Divisibility_LiftLat
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_a1.hex_60.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ConjugateWeightLatticeOfGeneral
import Definitions.hex_33.hex_5b.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_CommutingTwist
import Definitions.hex_dc.hex_f7.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ClassSumDualGeOfFamily
import Definitions.hex_78.hex_6c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IndexBasic
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_4e.hex_83.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_RamBasic
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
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
open CyclotomicLifting
open CyclotomicLifting
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef
open Formalism.L2.DIV.BlockDat
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
  (B : BlockDat K G Pl0)
namespace Formalism.L2.DIV.BlockDat
theorem _root_.solution {X : Finset (G → K)} {Sg : Pl0 → K[X]} (h : Sg ∈ B.resSet X) :
    ∃ x, B.HasRes Sg x ∧ Col.Occurs B.op x := by
  by_contra hcon
  push Not at hcon
  apply h.2
  have hbot : B.partF Sg = ⊥ := by
    unfold BlockDat.partF Col.eigSum
    refine iSup₂_eq_bot.2 fun x hx => ?_
    by_contra hne
    exact hcon x hx hne
  have hinj : Function.Injective (B.vE (Lvl.full X)).mulVec :=
    (image_idempotent_spec K B.S.dim (B.S.gaMat B.r (goodAt (Lvl.full X).X (Lvl.full X).P (Lvl.full X).ψ))).1
  unfold BlockDat.inV0 BlockDat.coord
  rw [hbot, Submodule.map_bot, eq_bot_iff]
  intro u hu
  have hu' : (B.vE (Lvl.full X)).mulVec u = 0 := (Submodule.mem_bot K).1 hu
  rw [Submodule.mem_bot]
  exact hinj (by rw [hu', Matrix.mulVec_zero])
end Formalism.L2.DIV.BlockDat
