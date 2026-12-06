-- Prove2me | solution 2 for GlobalTheory.LevelEquivCompare.equivariance_typings_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:21:43.618571+00:00
-- url     : https://prove2.me/submissions/2a05dd23-63ce-4271-993d-49e2b039bdf7

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_f1.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_FWTie
import Definitions.hex_34.hex_6c.Def_Formalism_LocalToGlobal_ProjectiveLattices_FnDefC
import Definitions.hex_1b.hex_f2.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ColumnDataLaws
import Definitions.hex_37.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ActLevAndActBC
import Definitions.hex_d6.hex_41.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsEmbExt
import Definitions.hex_37.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WeightExponentsEmbeddingsDegree
import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquivAtRecordOfEquivRow
import Theorems.hex_60.hex_93.Thm_GlobalTheory_LevelEquivCompare_match_rowOf
import Theorems.hex_1b.hex_53.Thm_GlobalTheory_LevelEquivCompare_match_omOf
import Theorems.hex_1b.hex_60.Thm_GlobalTheory_LevelEquivCompare_equivAt_iff_big
import Theorems.hex_7b.hex_c7.Thm_GlobalTheory_LevelEquivCompare_tiesFirst_iff
import Theorems.hex_7b.hex_13.Thm_GlobalTheory_LevelEquivCompare_forall_equivAt_iff_of_ties
import Theorems.hex_f4.hex_2d.Thm_GlobalTheory_LevelEquivCompare_rowFirst_iff
import Theorems.hex_55.hex_77.Thm_GlobalTheory_LevelEquivCompare_rowFirstFrame_iff
import Theorems.hex_54.hex_f1.Thm_GlobalTheory_LevelEquivCompare_rowFirstFrame_of_equivRow
import Theorems.hex_3d.hex_5f.Thm_GlobalTheory_LevelEquivCompare_rowFirst_of_equivRowBare
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp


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
open GlobalTheory GlobalTheory.LevelEquivCompare
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism Formalism.IndefR Formalism.IndefR.FWT Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links
  Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.FieldBC GlobalTheory.IndefiniteRowSideFullHecke.ColumnDataLaws
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.LevelEquivCompare
theorem _root_.solution :
    (∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T0 : Type) (A : FamIn D.what₂.LL G Pl0 T0 D.R.m) (T : CoreJ D)
      [Algebra T.Q.c.F D.what₂.LL] (R : RealDat D A T.Q.c.F) (F : Face D A) (i : Fin D.R.m),
      (∀ (Tp : Type) (tup : Tp → T0) (O : OMDat T.toCore R i Tp tup), Match O (rowOf O)) ∧
      (∀ Y : RowDat T G i, Match (omOf R Y) Y) ∧
      ∀ (Tp : Type) (tup : Tp → T0) (O : OMDat T.toCore R i Tp tup) (Y : RowDat T G i), Match O Y →
        (TiesFirst O F ↔ Y.Ties R F) ∧
        (Y.Ties R F →
          (∀ (cc : Y.U.Comp → ℂ) (κ : WeightFamilies.Wt D ((i : ℕ) + 1)), O.EquivAt κ cc ↔ ClauseBig Y R cc (wtA κ) κ.n) ∧
          (∀ cc : Y.U.Comp → ℂ,
            (∀ κ : WeightFamilies.Wt D ((i : ℕ) + 1), κ.n = (Vc D i).rank → O.EquivAt κ cc) ↔ Y.LevelEquiv R cc) ∧
          ((∃ cc : Y.U.Comp → ℂ, CUnit cc ∧ ∀ κ : WeightFamilies.Wt D ((i : ℕ) + 1), κ.n = (Vc D i).rank → O.EquivAt κ cc) ↔
            Y.EquivAt R) ∧
          ((∃ cc : Y.U.Comp → ℂ, CUnit cc ∧ Y.FrameConst R cc ∧
            ∀ κ : WeightFamilies.Wt D ((i : ℕ) + 1), κ.n = (Vc D i).rank → O.EquivAt κ cc) ↔ Y.EquivFrameAt R))) ∧
    (RowFirst ↔ RowSecond) ∧ (RowFirstFrame ↔ RowSecondFrame) ∧
    (EquivRowBare → RowFirst) ∧ (EquivRow → RowFirstFrame) :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ F _ => ⟨fun _ _ O => match_rowOf O, match_omOf, fun _ _ _ _ hM => ⟨tiesFirst_iff hM F, fun h =>
      ⟨fun cc κ => equivAt_iff_big h.laws.pins.2.1.2 hM (fun g => (h.lev g).imp fun _ hk => hk.1) h.act κ cc,
        forall_equivAt_iff_of_ties hM h,
        exists_congr fun cc => and_congr_right fun _ => forall_equivAt_iff_of_ties hM h cc,
        exists_congr fun cc => and_congr_right fun _ => and_congr_right fun _ => forall_equivAt_iff_of_ties hM h cc⟩⟩⟩,
    rowFirst_iff, rowFirstFrame_iff, rowFirst_of_equivRowBare, rowFirstFrame_of_equivRow⟩
end GlobalTheory.LevelEquivCompare
