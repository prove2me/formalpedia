-- Prove2me | solution 1 for GlobalTheory.LevelEquivCompare.cuspA_wtOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T22:49:29.962336+00:00
-- url     : https://prove2.me/submissions/d8ca481b-7051-4433-99d9-a1b91851dc00

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_f1.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_FWTie
import Definitions.hex_34.hex_6c.Def_Formalism_LocalToGlobal_ProjectiveLattices_FnDefC
import Definitions.hex_1b.hex_f2.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ColumnDataLaws
import Definitions.hex_37.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ActLevAndActBC
import Definitions.hex_d6.hex_41.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsEmbExt
import Definitions.hex_37.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WeightExponentsEmbeddingsDegree
import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquivAtRecordOfEquivRow
import Theorems.hex_fa.hex_8c.Thm_GlobalTheory_LevelEquivCompare_cuspA_congr
import Theorems.hex_e7.hex_bb.Thm_GlobalTheory_WeightExponents_weight_exponents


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
variable {D : D7}
namespace GlobalTheory.LevelEquivCompare
theorem _root_.solution {T : Core D} (h : LawsM T) {j : ℕ} (hj : InR D j) {a : (D.host.E →+* ℂ) × ℕ → ℕ} {n : ℕ} (ha : Dom a n) :
    T.cuspA j (wtA (wtOf j ha)) n = T.cuspA j a n := by
  obtain ⟨-, -, h1, h2, h3⟩ := GlobalTheory.WeightExponents.weight_exponents D T.Q h.pins j hj (wtOf j ha)
  obtain ⟨hp, hq, -⟩ := h.pins.2.2.2 j hj
  refine cuspA_congr h hj n fun τ i hi => ?_
  by_cases hτ : InPsi T.Q.H τ
  · obtain ⟨t, rfl⟩ := (h1 τ).1 hτ
    rw [Datum.mult, if_pos (show _ = _ from hτ), hp] at hi
    rw [(h3 t i).1, ext0, dif_pos hi]
    rfl
  · obtain ⟨t, rfl⟩ := (h2 τ).1 hτ
    rw [Datum.mult, if_neg (show ¬ _ = _ from hτ), hq] at hi
    rw [(h3 t i).2, ext0, dif_pos hi]
    rfl
end GlobalTheory.LevelEquivCompare
