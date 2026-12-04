-- Prove2me | Theorems.hex_38.hex_d0.Thm_GlobalTheory_ParahoricLift_stab_of_part
-- name    : GlobalTheory.ParahoricLift.stab_of_part
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T09:13:02.452841+00:00
-- url     : https://prove2.me/theorems/38d0d069-0ebd-5ee3-ab05-19b2c44e731b
-- title:
--   Parahoric Lift: stab of part
-- statement:
--   The Parahoric Lift construction uses the stab of part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ParahoricLevelLiftsExist.lean#L148-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ParahoricLevelLiftsExist.lean#L148-L166

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_a4.hex_7f.Def_Formalism_LocalToGlobal_IndefiniteReal_OrthogonalComplementCharacterisation
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_a5.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAdelicUnitarySplitPlaceComponent
import Definitions.hex_bd.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemHyperspecialOfSplitPlaceStabilizer
import Definitions.hex_cf.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricLevelLiftsExist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR
open scoped TensorProduct InnerProductSpace Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ParahoricLift
variable {A : Type} [CommRing A] {n : ℕ}

theorem GlobalTheory.ParahoricLift.stab_of_part {S : Subring A} (σ : A →+* A) (J : Matrix (Fin n) (Fin n) A) (H : Submodule S (Fin n → A))
    (hH : ∀ y, y ∈ H ↔ ∀ z ∈ H, Formalism.UG.hform σ J z y ∈ S) {p : A} (hp : p ∈ S) (hq : σ p ∈ S) (g : GL (Fin n) A)
    (hg : Formalism.UG.cT σ g.1 * J * g.1 = J) (hs : (p + σ p) • (g.1 - 1) = g.1 - 1) (m m' : Matrix (Fin n) (Fin n) A)
    (hm : ∀ y ∈ H, m *ᵥ y ∈ H) (hm' : ∀ y ∈ H, m' *ᵥ y ∈ H) (hmm : p • (m * m') = p • (1 : Matrix (Fin n) (Fin n) A))
    (hgm : p • g.1 = p • m) : (∀ y ∈ H, g.1 *ᵥ y ∈ H) ∧ ∀ y ∈ H, (g⁻¹).1 *ᵥ y ∈ H := by sorry
