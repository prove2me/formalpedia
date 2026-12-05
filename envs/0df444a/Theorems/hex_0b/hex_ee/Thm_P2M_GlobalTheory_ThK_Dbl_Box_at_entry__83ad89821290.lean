-- Prove2me | Theorems.hex_0b.hex_ee.Thm_P2M_GlobalTheory_ThK_Dbl_Box_at_entry__83ad89821290
-- name    : P2M_GlobalTheory_ThK_Dbl_Box_at_entry__83ad89821290
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:46:56.989173+00:00
-- url     : https://prove2.me/theorems/0bee49ed-91ff-565b-8952-ff2427ac90ee
-- title:
--   P2 M Global Theory Th K Dbl Box at entry  83ad89821290: P2 M Global Theory Th K Dbl Box at entry  83ad89821290
-- statement:
--   The P2 M Global Theory Th K Dbl Box at entry  83ad89821290 construction uses the P2 M Global Theory Th K Dbl Box at entry  83ad89821290 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/BoxFinV.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/BoxFinV.lean#L15-L17

import Mathlib
import Definitions.hex_17.hex_fa.Def_Development_WeilBound_ThetaLifts_LatticeBasics_BoxFinB
import Definitions.hex_b7.hex_ef.Def_Development_WeilBound_ThetaLifts_LatticeBasics_BoxFinV
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Box
open scoped TensorProduct NNReal Matrix SchwartzMap Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl.Dense
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {κ β : Type} [Fintype κ] [Fintype β] {m n : ℕ}

theorem P2M_GlobalTheory_ThK_Dbl_Box_at_entry__83ad89821290 {α β : Type} {u : Matrix α β (AE F E)} (hu : At (evI F) u) (i : α) (j : β) :
    At (evI F) (u i j) := by sorry

alias «GlobalTheory».«ThK».«Dbl».«Box».«at_entry'» := P2M_GlobalTheory_ThK_Dbl_Box_at_entry__83ad89821290
