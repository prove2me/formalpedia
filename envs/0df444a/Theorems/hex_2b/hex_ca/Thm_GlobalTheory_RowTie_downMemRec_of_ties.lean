-- Prove2me | Theorems.hex_2b.hex_ca.Thm_GlobalTheory_RowTie_downMemRec_of_ties
-- name    : GlobalTheory.RowTie.downMemRec_of_ties
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:32:41.304416+00:00
-- url     : https://prove2.me/theorems/2bca0be1-7d80-5dba-add3-62a3eb8b1974
-- title:
--   Row Tie: down Mem Rec of ties
-- statement:
--   The Row Tie construction uses the down Mem Rec of ties property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DownMemRecOfTies.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DownMemRecOfTies.lean#L13-L16

import Mathlib
import Definitions.hex_6a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsobaricDiscreteSelfDualStrongMultiplicityOne
import Definitions.hex_18.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RankOneUnitary
import Definitions.hex_e2.hex_78.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemBiSupOfOrthogonal
import Definitions.hex_7b.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitLiftOfPairLift
import Definitions.hex_f7.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalParameterLawsOfWeilDeligneIdentificationStatement
import Definitions.hex_41.hex_97.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitComponentsDeterminedByPointOfBaseChangeStatement
import Definitions.hex_d8.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DownMemRecOfTies
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.RowTie

theorem GlobalTheory.RowTie.downMemRec_of_ties : ∀ (D : D7), GlobalTheory.RowTie.WDTie D.nd D.naut → GlobalTheory.RowCopy.ThetaOne D → Rows.IsotInternal D.what₂ → (∀ i, GlobalTheory.ThetaExh.PartOrth D.nd i) → (∀ i, GlobalTheory.ThetaExh.TypeOrth D.nd D.naut i) → (∀ i, GlobalTheory.RowTie.PairLift D.nd D.naut i) → (∀ i, GlobalTheory.RowTie.BCEx D.nd D.naut i) → (∀ i, GlobalTheory.RowTie.SplitBC D.nd D.naut i) → ∀ i, GlobalTheory.RowCopy.DownMemRec D.nd D.naut i := by sorry
