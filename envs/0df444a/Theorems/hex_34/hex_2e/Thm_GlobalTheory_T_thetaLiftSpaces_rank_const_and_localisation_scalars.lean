-- Prove2me | Theorems.hex_34.hex_2e.Thm_GlobalTheory_T_thetaLiftSpaces_rank_const_and_localisation_scalars
-- name    : GlobalTheory.T.thetaLiftSpaces_rank_const_and_localisation_scalars
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:53:53.479274+00:00
-- url     : https://prove2.me/theorems/342eca3c-5bfc-5671-a8c2-f6fe222373db
-- title:
--   T: theta Lift Spaces rank const and localisation scalars
-- statement:
--   The T construction uses the theta Lift Spaces rank const and localisation scalars property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ThetaLiftSpacesRankConstAndLocalisationScalarsStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ThetaLiftSpacesRankConstAndLocalisationScalarsStatement.lean#L8-L9

import Mathlib
import Definitions.hex_87.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaLiftSpacesRankConstAndLocalisationScalars
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_aa.hex_46.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GoodIdempotentFixesOfOnlySeriesOfLabelActs
import Definitions.hex_f6.hex_54.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaLiftSpacesRankConstAndLocalisationScalarsStatement
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.thetaLiftSpaces_rank_const_and_localisation_scalars : ∀ D : D7, Formalism.MainNotions.SumRepresentations.adm8 D → GlobalTheory.NRows.LamUsed D → (∀ i : D.nd.Loc, GlobalTheory.RowCopy.LamPos D (D.nd.mu i) (D.nd.j i)) ∧ ∀ L : SizeData₂ D, Formalism.MainNotions.TwistedPlaces.adm3 L := by sorry
