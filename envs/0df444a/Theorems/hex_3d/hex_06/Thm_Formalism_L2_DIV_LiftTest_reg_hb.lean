-- Prove2me | Theorems.hex_3d.hex_06.Thm_Formalism_L2_DIV_LiftTest_reg_hb
-- name    : Formalism.L2.DIV.LiftTest.reg_hb
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T09:43:04.197915+00:00
-- url     : https://prove2.me/theorems/3d062f93-8fc0-50c6-9b19-54dee38c75c4
-- title:
--   Lift Test: reg hb
-- statement:
--   The Lift Test construction uses the reg hb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/LiftLatLemmas.lean#L1183-L1211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/LiftLatLemmas.lean#L1183-L1211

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
open Formalism Formalism.L2 Formalism.L2.DIV Formalism.L2.DIV.LiftTest
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.Col Formalism.L2.DIV.Test
variable (G : Type) [Group G] [Fintype G]

theorem Formalism.L2.DIV.LiftTest.reg_hb (u : Fin (regCSD ℚ G).dim → ℚ) (hu : (regE G).mulVec u = u)
    (hN : ((Fintype.card G : ℕ) : ℚ) • u ∈ (regCSD ℚ G).nabLat) :
    ∃ y ∈ (regCSD ℚ G).lvlNab (regAct ℚ G) ⊥ 1,
      (regE G).mulVec (((regCSD ℚ G).lvlE (regAct ℚ G) ⊥ 1).mulVec y) = u := by sorry
