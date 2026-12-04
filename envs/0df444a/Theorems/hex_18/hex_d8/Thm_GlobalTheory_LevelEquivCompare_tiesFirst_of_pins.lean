-- Prove2me | Theorems.hex_18.hex_d8.Thm_GlobalTheory_LevelEquivCompare_tiesFirst_of_pins
-- name    : GlobalTheory.LevelEquivCompare.tiesFirst_of_pins
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T04:35:11.749857+00:00
-- url     : https://prove2.me/theorems/18d86b33-550f-5ca6-b93c-afe450b792c4
-- title:
--   Level Equiv Compare: ties First of pins
-- statement:
--   The Level Equiv Compare construction uses the ties First of pins property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EquivAtRecordOfEquivRow.lean#L331-L335
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EquivAtRecordOfEquivRow.lean#L331-L335

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_f1.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_FWTie
import Definitions.hex_34.hex_6c.Def_Formalism_LocalToGlobal_ProjectiveLattices_FnDefC
import Definitions.hex_1b.hex_f2.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ColumnDataLaws
import Definitions.hex_37.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ActLevAndActBC
import Definitions.hex_d6.hex_41.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsEmbExt
import Definitions.hex_37.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WeightExponentsEmbeddingsDegree
import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquivAtRecordOfEquivRow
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
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {T : CoreJ D} {i : Fin D.R.m}
variable [Algebra T.Q.c.F D.what₂.LL] {R : RealDat D A T.Q.c.F} {Tp : Type} {tup : Tp → T0}
variable {O : OMDat T.toCore R i Tp tup} {Y : RowDat T G i}

theorem GlobalTheory.LevelEquivCompare.tiesFirst_of_pins [Nonempty Tp] {F : Face D A} {κ : WeightFamilies.Wt D ((i : ℕ) + 1)} {v₀ : (R.MW i (sg0 D A)).Vec}
    {x₀ : (D.host.E →+* ℂ) → Matrix (Fin D.R.r) (Fin D.R.r) ℂ} (hP : O.Pins κ v₀ (iotaW T i) x₀) (h1 : LawsJ T)
    (h2 : R.Char F) (h3 : T.chiW ((i : ℕ) + 1) T.σ₀ = R.mu0 ((i : ℕ) + 1))
    (h4 : IsModelBaseFrameFamily (R.MW i (sg0 D A)) (rank_Wc i) (T.x₀ ((i : ℕ) + 1) T.σ₀)) : TiesFirst O F := by sorry
