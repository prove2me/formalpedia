-- Prove2me | Theorems.hex_1e.hex_7a.Thm_GlobalTheory_SpehRigid_spehLoc_eq
-- name    : GlobalTheory.SpehRigid.spehLoc_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T14:25:20.481137+00:00
-- url     : https://prove2.me/theorems/1e7a0b42-a462-4e90-b13d-d30857c23031
-- title:
--   Speh Rigid: speh Loc eq
-- statement:
--   The Speh Rigid construction uses the speh Loc eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsobaricDiscreteSelfDualMultOneOfIsobaricSumMult.lean#L89-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsobaricDiscreteSelfDualMultOneOfIsobaricSumMult.lean#L89-L94

import Mathlib
import Definitions.hex_6a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsobaricDiscreteSelfDualStrongMultiplicityOne
import Definitions.hex_18.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RankOneUnitary
import Definitions.hex_ec.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsobaricDiscreteSelfDualMultOneOfIsobaricSumMult
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.SpehRigid
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N)

theorem GlobalTheory.SpehRigid.spehLoc_eq (p : Formalism.BasicNotions.Part A.CG) (w : PlE H) :
    spehLoc N A p w = GlobalTheory.RowTie.twSum N A (flat N A p) w := by sorry
