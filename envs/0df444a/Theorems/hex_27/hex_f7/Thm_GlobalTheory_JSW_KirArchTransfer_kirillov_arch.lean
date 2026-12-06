-- Prove2me | Theorems.hex_27.hex_f7.Thm_GlobalTheory_JSW_KirArchTransfer_kirillov_arch
-- name    : GlobalTheory.JSW.KirArchTransfer.kirillov_arch
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:46:22.072488+00:00
-- url     : https://prove2.me/theorems/27f7777c-1114-538b-8d11-904305e91ca8
-- title:
--   Kir Arch Transfer: kirillov arch
-- statement:
--   The Kir Arch Transfer construction uses the kirillov arch property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemiLocalKirillovArchimedeanKernelComplexPlaces.lean#L121-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemiLocalKirillovArchimedeanKernelComplexPlaces.lean#L121-L150

import Mathlib
import Definitions.hex_30.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerInfMemLocSpan
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_65.hex_e6.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Injective
import Definitions.hex_4b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MeasurePreservingToMixedPiSymm
import Definitions.hex_ba.hex_33.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MeasurableCompInfGL
import Definitions.hex_f1.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KirillovArchimedeanTotallyComplexMirabolicStatement
import Definitions.hex_40.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiLocalKirillovArchimedeanKernelComplexPlaces
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep Formalism.UG GlobalTheory.LFun Matrix MeasureTheory
open scoped FourierTransform ContDiff
noncomputable section
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.KirArchTransfer

theorem GlobalTheory.JSW.KirArchTransfer.kirillov_arch : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (m : ℕ) (S : Finset (HeightOneSpectrum (𝓞 E))) (b W : GA E (m + 1) → ℂ) (q : GA E (m + 1)), (∀ u ∈ GlobalTheory.JSW.NA E (m + 1), ∀ g, b (u * g) = GlobalTheory.JSW.psiN u * b g) → (∃ C : Set (GA E (m + 1)), IsCompact C ∧ ∀ p ∈ GlobalTheory.JSW.mirS E S m, b p ≠ 0 → ∃ u ∈ GlobalTheory.JSW.NA E (m + 1), u⁻¹ * p ∈ C) → ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (chart b q) (invSet E (m + 1)) → (∀ u ∈ GlobalTheory.JSW.NA E (m + 1), ∀ g, W (u * g) = GlobalTheory.JSW.psiN u * W g) → Continuous (fun y : GL (Fin (m + 1)) (Cinf E) => W (q * infGL E (m + 1) y)) → (∃ (C : ℝ) (N : ℕ), ∀ y, ‖W (q * infGL E (m + 1) y)‖ ≤ C * height y ^ N) → GeneralLinearGroup.map (pInf E) q = 1 → W q ≠ 0 → ∃ (X : Type) (_ : MeasurableSpace X) (ν : Measure X) (_ : SFinite ν) (k : X → ℂ) (γ : X → GL (Fin (m + 1)) (Cinf E)), GlobalTheory.JSW.IsRapidInf ν k γ ∧ ∀ y : GL (Fin (m + 1)) (Cinf E), q * infGL E (m + 1) y ∈ GlobalTheory.JSW.mirS E S m → GlobalTheory.JSW.kerInf ν k γ W (q * infGL E (m + 1) y) = b (q * infGL E (m + 1) y) := by sorry
