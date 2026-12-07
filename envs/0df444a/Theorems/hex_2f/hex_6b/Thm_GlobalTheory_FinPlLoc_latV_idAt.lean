-- Prove2me | Theorems.hex_2f.hex_6b.Thm_GlobalTheory_FinPlLoc_latV_idAt
-- name    : GlobalTheory.FinPlLoc.latV_idAt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T21:01:11.509186+00:00
-- url     : https://prove2.me/theorems/2f6be30f-7768-5131-99f9-4c73c6116a68
-- title:
--   Fin Pl Loc: lat V id At
-- statement:
--   The Fin Pl Loc construction uses the lat V id At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/AdelicPointComponentsAtPlacesLatticesVacua.lean#L327-L335
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/AdelicPointComponentsAtPlacesLatticesVacua.lean#L327-L335

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_d7.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicPointComponentsAtPlacesLatticesVacua
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl
noncomputable section
open IsDedekindDomain NumberField
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
open GlobalTheory GlobalTheory.FinPlLoc
variable {D : D7}

theorem GlobalTheory.FinPlLoc.latV_idAt {S : HSp D} {L : Lat S} {P : Pl D → Prop} {y : Fin S.rank → AE D} (hy : y ∈ latV S L P) :
    ∀ i, y i ∈ idAt D P := by sorry
