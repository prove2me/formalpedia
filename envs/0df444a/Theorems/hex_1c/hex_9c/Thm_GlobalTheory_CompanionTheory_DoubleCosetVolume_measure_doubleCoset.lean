-- Prove2me | Theorems.hex_1c.hex_9c.Thm_GlobalTheory_CompanionTheory_DoubleCosetVolume_measure_doubleCoset
-- name    : GlobalTheory.CompanionTheory.DoubleCosetVolume.measure_doubleCoset
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:19:26.539129+00:00
-- url     : https://prove2.me/theorems/1c9c2c16-b54a-5f20-9914-593625ef1a9f
-- title:
--   Double Coset Volume: measure double Coset
-- statement:
--   The Double Coset Volume construction uses the measure double Coset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MeasureImageDoubleCoset.lean#L11-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MeasureImageDoubleCoset.lean#L11-L74

import Mathlib
import Definitions.hex_4e.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsTemperedCoeff
import Definitions.hex_85.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPrincipalCongruence
import Definitions.hex_02.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsOpenIsCompactPrincipal
import Definitions.hex_00.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValZpowIff
import Definitions.hex_b4.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasureImageDoubleCoset
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.LocGL
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DoubleCosetVolume

theorem GlobalTheory.CompanionTheory.DoubleCosetVolume.measure_doubleCoset {Q : Type*} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [MeasurableSpace Q] [BorelSpace Q] (μ : Measure Q) [μ.IsMulLeftInvariant] (B : Subgroup Q)
    (hB : IsOpen (B : Set Q)) (s : Q)
    (hfin : (B.map (MulAut.conj s).toMonoidHom).relIndex B ≠ 0) :
    μ {q : Q | ∃ x ∈ B, ∃ y ∈ B, q = x * s * y} =
      ((B.map (MulAut.conj s).toMonoidHom).relIndex B : ENNReal) * μ (B : Set Q) := by sorry
