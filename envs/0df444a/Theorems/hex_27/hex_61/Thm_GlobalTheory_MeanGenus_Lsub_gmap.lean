-- Prove2me | Theorems.hex_27.hex_61.Thm_GlobalTheory_MeanGenus_Lsub_gmap
-- name    : GlobalTheory.MeanGenus.Lsub_gmap
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T02:18:19.908737+00:00
-- url     : https://prove2.me/theorems/2761ceda-b62c-52b4-95e8-07f515f986c2
-- title:
--   Mean Genus: Lsub gmap
-- statement:
--   The Mean Genus construction uses the Lsub gmap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RowLatticesMeanEqGenusMean.lean#L272-L286
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RowLatticesMeanEqGenusMean.lean#L272-L286

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_0d.hex_a0.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IsomAct
import Definitions.hex_a3.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsRepsOfFinite
import Definitions.hex_8a.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowLatticesSameMiddleConjugateUnipotentStatement
import Definitions.hex_de.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowBaseLatticesMemSameHermitianGenusStatement
import Definitions.hex_38.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardMiddleLatticesOverGenusLatticeStatement
import Definitions.hex_f4.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowLatticesMeanEqGenusMean
import Theorems.hex_4b.hex_25.Thm_GlobalTheory_LoopC_GluingNum_Lsub_gmap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.MeanGenus
open GlobalTheory.IndefiniteRowSideFullHecke.DiscriminantKernelAutomorphisms GlobalTheory.RowMassCompare
variable (D : D7) {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T)
variable {D F0}

theorem GlobalTheory.MeanGenus.Lsub_gmap {γ : (VS D).V ≃ₗ[D.host.E] (VS D).V} (hγ : γ ∈ stabF D F0) (Λ : LatV D) {v : (VS D).V} :
    γ v ∈ Lsub (Formalism.HermitianLatticesTheory.gmap γ Λ) (lf D F0) ↔ v ∈ Lsub Λ (lf D F0) := by sorry
