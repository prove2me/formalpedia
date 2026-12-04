-- Prove2me | Theorems.hex_29.hex_2c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CommutingRationalGroups_algW_eC
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.CommutingRationalGroups.algW_eC
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T03:11:19.226747+00:00
-- url     : https://prove2.me/theorems/292ca54d-5821-565e-8b99-32bb04e3d283
-- title:
--   Commuting Rational Groups: alg W e C
-- statement:
--   The Commuting Rational Groups construction uses the alg W e C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/CommutingRationalGroups.lean#L28-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/CommutingRationalGroups.lean#L28-L29

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_41.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CommutingRationalGroups
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult NumberField
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.CommutingRationalGroups
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks)

theorem GlobalTheory.IndefiniteRowSideFullHecke.CommutingRationalGroups.algW_eC (i : Fin D.R.m) :
    algW R i (RealDat.eC (A := A) (sg0 D A)) = postOn _ (R.eWf i (sg0 D A)) := by sorry
