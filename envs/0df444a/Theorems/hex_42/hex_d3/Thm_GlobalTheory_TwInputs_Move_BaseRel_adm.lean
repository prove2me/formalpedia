-- Prove2me | Theorems.hex_42.hex_d3.Thm_GlobalTheory_TwInputs_Move_BaseRel_adm
-- name    : GlobalTheory.TwInputs.Move.BaseRel.adm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T06:22:13.645108+00:00
-- url     : https://prove2.me/theorems/42d35475-7721-559b-956d-4a00e822a911
-- title:
--   Base Rel: adm
-- statement:
--   The Base Rel construction uses the adm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsClassSystem.lean#L128-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsClassSystem.lean#L128-L135

import Mathlib
import Definitions.hex_75.hex_19.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SameSetup
import Definitions.hex_78.hex_73.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsClassSystem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries GlobalTheory.SeriesTie GlobalTheory.TwInputs GlobalTheory.TwInputs.Move
open Formalism.MainNotions.IntegralHeckeForms (TwOK ClsQ HkIdx V0 Fm0 FullRk SgJ BasisOf)
open Formalism.L2.Host (embLL0 CharFrame)
open GlobalTheory.TwSys GlobalTheory.TwAll GlobalTheory.SupLaw GlobalTheory.LiftLeaf
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TwInputs GlobalTheory.TwInputs.Move
variable {D D' : D7}

theorem GlobalTheory.TwInputs.Move.BaseRel.adm (h : SameGeo D D') {S T : HSp D} {S' T' : HSp D'} (hS : HEq S S') (hT : HEq T T') {B : Base S T}
    {B' : Base S' T'} (r : BaseRel B B') {Q : Finset (Pl D.host.E)} {Q' : Finset (Pl D'.host.E)} (hQ : HEq Q Q')
    (g : B'.admitted Q') : B.admitted Q := by sorry
