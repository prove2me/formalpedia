-- Prove2me | Theorems.hex_38.hex_6c.Thm_GlobalTheory_CompanionTheory_SW_SdPi_selfDual_pi_of_form
-- name    : GlobalTheory.CompanionTheory.SW.SdPi.selfDual_pi_of_form
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T17:50:04.043761+00:00
-- url     : https://prove2.me/theorems/386c60bd-6dc8-554f-bae4-57af365e44d5
-- title:
--   Sd Pi: self Dual pi of form
-- statement:
--   The Sd Pi construction uses the self Dual pi of form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/ArchimedeanSelfdualMeasurePi.lean#L119-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/ArchimedeanSelfdualMeasurePi.lean#L119-L157

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_b9.hex_f5.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_InfiniteAdelesLocalRingTotallyReal
import Definitions.hex_9b.hex_c0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_InfiniteAdeleHaarMapEqScaledVolume
import Definitions.hex_d8.hex_9c.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SelfdualMeasureTransportEquiv
import Definitions.hex_07.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SelfDualMeasureRealDiagonal
import Definitions.hex_07.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueSelfDualHaarMeasureInfiniteAdeles
import Definitions.hex_02.hex_05.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ArchimedeanSelfdualMeasurePi
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.SdPi
variable {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [SecondCountableTopology A] [MeasurableSpace A] [BorelSpace A] {P : Type} [Fintype P]

theorem GlobalTheory.CompanionTheory.SW.SdPi.selfDual_pi_of_form [LocallyCompactSpace A] (e : A ≃+* (P → ℝ)) (he : Continuous e)
    (he' : Continuous e.symm) (a : P → ℝ) (ha : ∀ w, a w ≠ 0) (χ : A → ℂ)
    (hχ : ∀ x, χ x = Complex.exp (2 * Real.pi * Complex.I * ((∑ w, a w * e x w : ℝ) : ℂ)))
    (k : Measure A) (hk : SelfDual k fun s t => χ (s * t)) (ι : Type) [Fintype ι] :
    SelfDual (Measure.pi fun _ : ι => k) (fun x y => χ (x ⬝ᵥ y)) := by sorry
