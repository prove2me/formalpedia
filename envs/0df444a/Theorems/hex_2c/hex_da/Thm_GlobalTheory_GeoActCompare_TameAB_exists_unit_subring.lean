-- Prove2me | Theorems.hex_2c.hex_da.Thm_GlobalTheory_GeoActCompare_TameAB_exists_unit_subring
-- name    : GlobalTheory.GeoActCompare.TameAB.exists_unit_subring
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:48:41.661217+00:00
-- url     : https://prove2.me/theorems/2cda54d3-80c1-5cac-a142-be6cb83e951d
-- title:
--   Tame AB: exists unit subring
-- statement:
--   The Tame AB construction uses the exists unit subring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TameProductCharacterInverse.lean#L94-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TameProductCharacterInverse.lean#L94-L96

import Mathlib
import Definitions.hex_28.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorResIEqResS
import Definitions.hex_f0.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TameProductCharacterInverse
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj Formalism.IndefR.Lev GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.GeoActCompare
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
noncomputable section
open GlobalTheory GlobalTheory.GeoActCompare GlobalTheory.GeoActCompare.TameAB
variable {D : D7}

theorem GlobalTheory.GeoActCompare.TameAB.exists_unit_subring {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (S : Subring B) (x : Aˣ)
    (h : f (x : A) ∈ S) (h' : f ((x⁻¹ : Aˣ) : A) ∈ S) : ∃ u : Sˣ, ((u : S) : B) = f (x : A) := by sorry
