-- Prove2me | Theorems.hex_10.hex_38.Thm_GlobalTheory_KStabBridge_e_idem
-- name    : GlobalTheory.KStabBridge.e_idem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T21:12:01.065332+00:00
-- url     : https://prove2.me/theorems/10386bc4-ee84-58a3-9f82-3e10f0015cfd
-- title:
--   KStab Bridge: e idem
-- statement:
--   The KStab Bridge construction uses the e idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/InLatticeStabilizerAtPlaceOfSupportedStabilizer.lean#L144-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/InLatticeStabilizerAtPlaceOfSupportedStabilizer.lean#L144-L147

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_c1.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmSplitHalves
import Definitions.hex_44.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InLatticeStabilizerAtPlaceOfSupportedStabilizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer
open Filter Topology IsDedekindDomain NumberField
open GlobalTheory.IndefiniteRowSideFullHecke.UnramifiedCharacter (compFin)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.KStabBridge
variable {D : D7}

theorem GlobalTheory.KStabBridge.e_idem (v : Pl D) :
    (singleV D.host.F v 1 ⊗ₜ[D.host.F] (1 : D.host.E)) * (singleV D.host.F v 1 ⊗ₜ[D.host.F] (1 : D.host.E)) =
      singleV D.host.F v 1 ⊗ₜ[D.host.F] (1 : D.host.E) := by sorry
