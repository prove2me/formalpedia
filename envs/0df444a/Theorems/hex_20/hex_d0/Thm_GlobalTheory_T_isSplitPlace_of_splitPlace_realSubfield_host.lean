-- Prove2me | Theorems.hex_20.hex_d0.Thm_GlobalTheory_T_isSplitPlace_of_splitPlace_realSubfield_host
-- name    : GlobalTheory.T.isSplitPlace_of_splitPlace_realSubfield_host
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:41:23.600643+00:00
-- url     : https://prove2.me/theorems/20d0a274-5918-5efc-ac8a-a3e58187d84d
-- title:
--   T: is Split Place of split Place real Subfield host
-- statement:
--   The T construction uses the is Split Place of split Place real Subfield host property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsSplitPlaceOfSplitPlaceRealSubfieldHostStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsSplitPlaceOfSplitPlaceRealSubfieldHostStatement.lean#L7-L8

import Mathlib
import Definitions.hex_14.hex_60.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsSplitPlaceOfSplitPlaceRealSubfieldHost
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_7a.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsSplitPlaceOfSplitPlaceRealSubfieldHostStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isSplitPlace_of_splitPlace_realSubfield_host : ∀ (D : D7) (s : SplitPlace D.host.E), IsSplitPl D.host s.w := by sorry
