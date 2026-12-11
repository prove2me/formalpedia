-- Prove2me | Theorems.hex_02.hex_00.Thm_GlobalTheory_JR_OrbLC_eventually_eq_fun
-- name    : GlobalTheory.JR.OrbLC.eventually_eq_fun
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T17:34:32.116967+00:00
-- url     : https://prove2.me/theorems/0200f1c9-c082-5a00-9260-2527fa7df4c9
-- title:
--   Orb LC: eventually eq fun
-- statement:
--   The Orb LC construction uses the eventually eq fun property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/JacquetRallisOrbitalIntegralsInvariantLocallyCon.lean#L13-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/JacquetRallisOrbitalIntegralsInvariantLocallyCon.lean#L13-L29

import Mathlib
import Definitions.hex_72.hex_38.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FourierMatch
import Definitions.hex_65.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JacquetRallisOrbitInvariantMapProperStatement
import Definitions.hex_18.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitaryActionHermitianInvariantsTransitiveStatement
import Definitions.hex_0d.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvariantImageOpenClosedLocalSectionsStatement
import Definitions.hex_51.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JacquetRallisTransferFactorKrylovDetStatement
import Definitions.hex_c6.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitaryGroupPositiveCharacterTrivialAndUnimodulaStatement
import Definitions.hex_af.hex_07.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GeneralLinearHaarIsMulRightInvariantUnramifiedStatement
import Definitions.hex_59.hex_be.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JacquetRallisOrbitalIntegralsInvariantLocallyCon
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.JR Matrix MeasureTheory Filter Topology
open GlobalTheory GlobalTheory.JR GlobalTheory.JR.OrbLC

theorem GlobalTheory.JR.OrbLC.eventually_eq_fun {A G β : Type} [TopologicalSpace A] [TopologicalSpace G] (Φ : A → G → β) (a₀ : A)
    (K : Set G) (hK : IsCompact K) (hloc : ∀ g ∈ K, ∀ᶠ z in 𝓝 (a₀, g), Φ z.1 z.2 = Φ a₀ g)
    (hout : ∀ᶠ a in 𝓝 a₀, ∀ g ∉ K, Φ a g = Φ a₀ g) : ∀ᶠ a in 𝓝 a₀, Φ a = Φ a₀ := by sorry
