-- Prove2me | Theorems.hex_43.hex_10.Thm_GlobalTheory_KStabBridge_mem_latHat_iff_lift
-- name    : GlobalTheory.KStabBridge.mem_latHat_iff_lift
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T21:12:52.463811+00:00
-- url     : https://prove2.me/theorems/4310e8a9-0761-5484-b675-e9ee3f55aadc
-- title:
--   KStab Bridge: mem lat Hat iff lift
-- statement:
--   The KStab Bridge construction uses the mem lat Hat iff lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/InLatticeStabilizerAtPlaceOfSupportedStabilizer.lean#L217-L230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/InLatticeStabilizerAtPlaceOfSupportedStabilizer.lean#L217-L230

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_c1.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmSplitHalves
import Definitions.hex_44.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InLatticeStabilizerAtPlaceOfSupportedStabilizer
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank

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
open scoped Matrix
variable {D : D7}

theorem GlobalTheory.KStabBridge.mem_latHat_iff_lift (S : HSp D) (L : Lat S) (v : Pl D) (z : Fin S.rank → Af D.host.F ⊗[D.host.F] D.host.E)
    (hz : (singleV D.host.F v 1 ⊗ₜ[D.host.F] (1 : D.host.E)) • z = z) (y : Fin S.rank → AE D)
    (h1 : ∀ i, infPart D (y i) = 0) (h2 : ∀ i, finPart D (y i) = z i) :
    z ∈ latHat D.host.F D.host.E (L : Set (Fin S.rank → D.host.E)) ↔ y ∈ latV S L (· = v) := by sorry
