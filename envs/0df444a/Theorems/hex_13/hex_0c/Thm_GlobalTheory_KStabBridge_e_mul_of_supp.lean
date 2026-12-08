-- Prove2me | Theorems.hex_13.hex_0c.Thm_GlobalTheory_KStabBridge_e_mul_of_supp
-- name    : GlobalTheory.KStabBridge.e_mul_of_supp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T21:14:03.15561+00:00
-- url     : https://prove2.me/theorems/130c40b3-cfae-50e0-97ea-aca12597ee9f
-- title:
--   KStab Bridge: e mul of supp
-- statement:
--   The KStab Bridge construction uses the e mul of supp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/InLatticeStabilizerAtPlaceOfSupportedStabilizer.lean#L135-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/InLatticeStabilizerAtPlaceOfSupportedStabilizer.lean#L135-L142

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

theorem GlobalTheory.KStabBridge.e_mul_of_supp (v : Pl D) (X : Af D.host.F ⊗[D.host.F] D.host.E) (h : ∀ w, w ≠ v → compFin D w X = 0) :
    (singleV D.host.F v 1 ⊗ₜ[D.host.F] (1 : D.host.E)) * X = X := by sorry
