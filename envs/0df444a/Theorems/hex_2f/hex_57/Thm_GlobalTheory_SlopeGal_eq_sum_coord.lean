-- Prove2me | Theorems.hex_2f.hex_57.Thm_GlobalTheory_SlopeGal_eq_sum_coord
-- name    : GlobalTheory.SlopeGal.eq_sum_coord
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:00:40.165791+00:00
-- url     : https://prove2.me/theorems/2f57c424-5709-5df4-a351-8b3274b7f21b
-- title:
--   Slope Gal: eq sum coord
-- statement:
--   The Slope Gal construction uses the eq sum coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MaxSlopeExtendedLatticeGaloisLe.lean#L243-L254
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MaxSlopeExtendedLatticeGaloisLe.lean#L243-L254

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

theorem GlobalTheory.SlopeGal.eq_sum_coord (hc : ∀ a : Fin n → K', c (∑ k, a k • ι (b k)) = a) (s : Set V) {x : V'}
    (hx : x ∈ Submodule.span (𝓞 K') (ι '' s)) : x = ∑ k, c x k • ι (b k) := by sorry
