-- Prove2me | Theorems.hex_48.hex_88.Thm_GlobalTheory_SlopeGal_inf_eq_span
-- name    : GlobalTheory.SlopeGal.inf_eq_span
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:21:33.87896+00:00
-- url     : https://prove2.me/theorems/488891e9-0d77-5802-93ca-58d75eb28e37
-- title:
--   Slope Gal: inf eq span
-- statement:
--   The Slope Gal construction uses the inf eq span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MaxSlopeExtendedLatticeGaloisLe.lean#L188-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MaxSlopeExtendedLatticeGaloisLe.lean#L188-L220

import Mathlib
import Definitions.hex_7d.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsProbabilityMeasureMuPart
import Definitions.hex_cd.hex_b0.Def_Formalism_MeanHeightDescent_DivisionInequalityWithCovolume
import Definitions.hex_e8.hex_c3.Def_Formalism_MeanHeightDescent_CovolumeFullAssemblyWeighted
import Definitions.hex_0a.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SlopeSqSubLeSlopeSqSpan
import Definitions.hex_a0.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaxSlopeExtendedLatticeGaloisLe
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.AllWt Module Matrix
noncomputable section
open GlobalTheory GlobalTheory.SlopeGal
open GlobalTheory.SlopeExt
variable {K K' V V' : Type} [Field K] [Field K'] [Algebra K K'] [AddCommGroup V] [Module K V]
  [AddCommGroup V'] [Module K' V'] {n : ℕ} (b : Basis (Fin n) K V) (ι : V →ₛₗ[algebraMap K K'] V')
variable (c : V' →ₗ[K'] Fin n → K')
variable {b ι c}
variable [NumberField K] [NumberField K'] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] [Module (𝓞 K') V']
  [IsScalarTower (𝓞 K') K' V']

theorem GlobalTheory.SlopeGal.inf_eq_span [IsGalois K K'] (hc : ∀ a : Fin n → K', c (∑ k, a k • ι (b k)) = a) {W : Submodule K' V'}
    (hW : ∀ (g : K' ≃ₐ[K] K'), ∀ x ∈ W, tw b ι c g.toLinearMap x ∈ W) (L : Submodule (𝓞 K) V) :
    Submodule.span (𝓞 K') (ι '' (L : Set V)) ⊓ W.restrictScalars (𝓞 K') =
      Submodule.span (𝓞 K') (ι '' ((L ⊓ (W.comap ι).restrictScalars (𝓞 K) : Submodule (𝓞 K) V) : Set V)) := by sorry
