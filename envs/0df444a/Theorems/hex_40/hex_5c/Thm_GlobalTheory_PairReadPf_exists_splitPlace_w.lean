-- Prove2me | Theorems.hex_40.hex_5c.Thm_GlobalTheory_PairReadPf_exists_splitPlace_w
-- name    : GlobalTheory.PairReadPf.exists_splitPlace_w
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T02:45:53.981021+00:00
-- url     : https://prove2.me/theorems/405c764c-ba6e-585c-aec1-4da37861d6cf
-- title:
--   Pair Read Pf: exists split Place w
-- statement:
--   The Pair Read Pf construction uses the exists split Place w property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PairReadingOfJoin.lean#L16-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PairReadingOfJoin.lean#L16-L31

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_5d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitExEveryDatum
import Definitions.hex_74.hex_48.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsotypicPartSpannedBySplitPlaceLocalComponentStatement
import Definitions.hex_00.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaPairingOfInvariantTrilinearFormStatement
import Definitions.hex_0d.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteTypeSpannedBySplitPlaceLocalComponentStatement
import Definitions.hex_20.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaTrilinearFormLocalGroupInvariantStatement
import Definitions.hex_6a.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PairReadingOfJoin
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.PairReadPf

theorem GlobalTheory.PairReadPf.exists_splitPlace_w (D : D7) (w : PlE D.host) (hw : IsSplitPl D.host w) :
    ∃ s : SplitPlace D.host.E, s.w = w := by sorry
