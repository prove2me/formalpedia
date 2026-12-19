-- Prove2me | Theorems.hex_40.hex_a4.Thm_CVQKD_Amplitude_actualCanonical_reconstruction
-- name    : CVQKD.Amplitude.actualCanonical_reconstruction
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:14:12.038638+00:00
-- url     : https://prove2.me/theorems/40a4a108-296d-56e7-99f3-98e897b2afe4
-- title:
--   actual Canonical reconstruction (Amplitude.GaussianFrame)
-- statement:
--   In the `CVQKD.Amplitude.GaussianFrame` component of *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*, this theorem (`CVQKD.Amplitude.actualCanonical_reconstruction`) establishes the following result: Every physically cutoff-supported subnormalised input supplies actual complex coefficients. The ambient inverse identity uses cutoff commutation; the Gaussian kets are never photon projected.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid` (topological level 3, importing 24 definition bundles and 10 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Amplitude.actualCanonical_reconstruction` from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (signature: `theorem CVQKD.Amplitude.actualCanonical_reconstruction (n : ℕ) (hn : 4 ≤ n) (K : ℕ) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (herr : errorBound n K η < 1) (ρ : TC (EveSpace (Occupation (ABModes n)) E)) (hρ : ρ.val.IsPositive) (hs : sandwich (evePhotonCutoff K) ρ.val = ρ.val) (ht : (trace ρ).re ≤ 1) : ∃ h : PhysicalSpace n, h ∈ pairCutoff n K ∧ normalizedOperator n η h = canonicalVector n K (inputMarginal n K ρ) ∧ MemLp...`). Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Amplitude/GaussianFrame.lean#L29-L64

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_0b.hex_19.Def_CVQKD_Fock_Coherent
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_4a.hex_bf.Def_CVQKD_Operator_Definitions_GaussExt
import Definitions.hex_f5.hex_b7.Def_CVQKD_Operator_PositiveMixture
import Definitions.hex_86.hex_33.Def_CVQKD_Operator_RadialPushforward
import Definitions.hex_62.hex_1a.Def_CVQKD_Operator_SectorDefect
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_e6.hex_b8.Def_CVQKD_Purification_CanonicalVector
import Definitions.hex_fb.hex_93.Def_CVQKD_Purification_EveCutoff
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_eb.hex_5c.Def_CVQKD_Purification_PhysicalRecoveryDefinitions
import Definitions.hex_4e.hex_2b.Def_CVQKD_Resolution_CircularMean
import Definitions.hex_86.hex_e7.Def_CVQKD_Resolution_KernelFourier
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_0c.hex_da.Def_CVQKD_TraceClass_Sandwich
import Definitions.hex_b7.hex_e1.Def_CVQKD_VirtualSymmetry_CanonicalComparisonBase
import Definitions.hex_a8.hex_bb.Def_CVQKD_VirtualSymmetry_CanonicalComparisonBase_GaussExt
import Definitions.hex_40.hex_a8.Def_CVQKD_VirtualSymmetry_Definitions_GaussExt

noncomputable section
/-! Finite-frame reconstruction for the actual flagged-twirl canonical
purification and the original full normalized Gaussian family. -/
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter TopologicalSpace ContinuousLinearMap
open scoped ComplexOrder
open CVQKD
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant CVQKD.Fock CVQKD.Resolution
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem CVQKD.Amplitude.actualCanonical_reconstruction (n : ℕ) (hn : 4 ≤ n) (K : ℕ) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) (herr : errorBound n K η < 1)
    (ρ : TC (EveSpace (Occupation (ABModes n)) E)) (hρ : ρ.val.IsPositive)
    (hs : sandwich (evePhotonCutoff K) ρ.val = ρ.val) (ht : (trace ρ).re ≤ 1) :
    ∃ h : PhysicalSpace n, h ∈ pairCutoff n K ∧
      normalizedOperator n η h = canonicalVector n K (inputMarginal n K ρ) ∧
      MemLp (fun Λ => inner ℂ (normalizedCoherent n Λ) h) 2 (normalizedMeasure n η) ∧
      Integrable (fun Λ => inner ℂ (normalizedCoherent n Λ) h • normalizedCoherent n Λ)
        (normalizedMeasure n η) ∧
      (∫ Λ, inner ℂ (normalizedCoherent n Λ) h • normalizedCoherent n Λ
        ∂normalizedMeasure n η) = canonicalVector n K (inputMarginal n K ρ) ∧
      (∫ Λ, ‖inner ℂ (normalizedCoherent n Λ) h‖ ^ 2 ∂normalizedMeasure n η) =
        (inner ℂ h (normalizedOperator n η h)).re ∧
      (∫ Λ, ‖inner ℂ (normalizedCoherent n Λ) h‖ ^ 2 ∂normalizedMeasure n η) ≤
        deFinettiCoefficient n K η := by sorry
