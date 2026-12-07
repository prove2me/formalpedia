-- Prove2me | Theorems.hex_3a.hex_6c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_QuasiFamilyPeriods_isQuasiFam_of_isThetaFam
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.QuasiFamilyPeriods.isQuasiFam_of_isThetaFam
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T21:00:04.409305+00:00
-- url     : https://prove2.me/theorems/3a6cb80a-bf2a-51e6-b558-1c0d75ee186b
-- title:
--   Quasi Family Periods: is Quasi Fam of is Theta Fam
-- statement:
--   The Quasi Family Periods construction uses the is Quasi Fam of is Theta Fam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/SiegelEisenstein/QuasiFamilyPeriods.lean#L27-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/SiegelEisenstein/QuasiFamilyPeriods.lean#L27-L28

import Mathlib
import Definitions.hex_c0.hex_60.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsThetaFam
import Definitions.hex_cd.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelEisenstein_QuasiFamilyPeriods
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.QuasiFamilyPeriods
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {ρ : ℕ} {B : BesLev D ρ} {J : JacLev D ρ}
  {L' : HSp D} {ζ' : Fin L'.rank → D.host.E}

theorem GlobalTheory.IndefiniteRowSideFullHecke.QuasiFamilyPeriods.isQuasiFam_of_isThetaFam {S L : HSp D} {Y : GA D S → WO S L → ℂ} (hY : IsThetaFam ψ S L Y) : IsQuasiFam ψ S L Y := by sorry
