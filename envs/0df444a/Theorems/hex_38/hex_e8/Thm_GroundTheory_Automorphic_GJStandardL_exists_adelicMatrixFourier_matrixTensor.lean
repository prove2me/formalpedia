-- Prove2me | Theorems.hex_38.hex_e8.Thm_GroundTheory_Automorphic_GJStandardL_exists_adelicMatrixFourier_matrixTensor
-- name    : GroundTheory.Automorphic.GJStandardL.exists_adelicMatrixFourier_matrixTensor
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:55:46.547485+00:00
-- url     : https://prove2.me/theorems/38e85be8-5c60-5a5b-991c-e04f50c6ec03
-- title:
--   GJStandard L: exists adelic Matrix Fourier matrix Tensor
-- statement:
--   The GJStandard L construction uses the exists adelic Matrix Fourier matrix Tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJStandardLFourier.lean#L416-L437
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJStandardLFourier.lean#L416-L437

import Mathlib
import Definitions.hex_b6.hex_82.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLTensor
import Definitions.hex_8c.hex_fb.Def_GroundTheory_AutomorphicForms_RestrictedAddHaarProduct
import Definitions.hex_17.hex_fd.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixLocal
import Definitions.hex_4e.hex_d7.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalPlace
import Definitions.hex_1a.hex_5f.Def_GroundTheory_GlobalFields_TateThesis_HeckeLFunction
import Definitions.hex_b5.hex_6e.Def_GroundTheory_LocalFields_LocalZetaEpsilon
import Definitions.hex_dc.hex_bc.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLFourier
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Set Topology IsDedekindDomain NumberField NumberField.mixedEmbedding Matrix
open scoped NumberField.AdeleRing RestrictedProduct SchwartzMap Classical ENNReal NNReal ValuativeRel nonZeroDivisors
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJStandardL
open GodementJacquet GLnLocal GJMatrix GroundTheory.Global GroundTheory.LocalField
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.GJStandardL.exists_adelicMatrixFourier_matrixTensor : ∃ C : ℂ, C ≠ 0 ∧
    ∀ (φ : 𝓢(Fin n × Fin n → mixedSpace K, ℂ)) (S : Finset (HeightOneSpectrum (𝓞 K)))
      (Φ : ∀ v : HeightOneSpectrum (𝓞 K), Matrix (Fin n) (Fin n) (v.adicCompletion K) → ℂ),
      (∀ v ∈ S, IsSchwartzBruhat (Φ v)) → (∀ v ∉ S, Φ v = integralIndicator (v.adicCompletion K) n) →
        adelicMatrixFourier K (matrixTensor φ Φ) =
          C • matrixTensor (archMatrixFourier φ) (fun v ↦ localMatrixFourier (localAdelicChar K v) (Φ v)) := by sorry
