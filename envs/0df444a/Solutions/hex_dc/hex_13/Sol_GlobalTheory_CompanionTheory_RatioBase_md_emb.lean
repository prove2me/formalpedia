-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RatioBase.md_emb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:01:04.208541+00:00
-- url     : https://prove2.me/submissions/94fa55e4-bee8-428b-9e3c-68cfcd6a20e4

import Mathlib
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_41.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalDensityRatioFormula
import Theorems.hex_cd.hex_c6.Thm_GlobalTheory_CompanionTheory_RatioBase_md_mul
import Theorems.hex_f4.hex_72.Thm_GlobalTheory_CompanionTheory_RatioBase_md_one
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_ba.hex_25.Thm_GroundTheory_Global_ideleModule_finiteEmbedding_of_uniformizer
import Theorems.hex_72.hex_d8.Thm_GroundTheory_Global_one_lt_absNorm_asIdeal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter
open GroundTheory.Global PositivityTheory.Rg.Base1
open scoped ENNReal NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RatioBase
variable {F : Type} [Field F] [NumberField F]
attribute [-instance] HeckeCharacterZeroLocus.SiegelWeilU.measAF
namespace GlobalTheory.CompanionTheory.RatioBase
theorem _root_.solution {v : HeightOneSpectrum (𝓞 F)} {u : (Fv F v)ˣ}
    (hu : Valued.v ((u⁻¹ : (Fv F v)ˣ) : Fv F v) = WithZero.exp (-1 : ℤ)) : md (emb v u) = (Ideal.absNorm v.asIdeal : ℝ) := by
  have h1 : md (emb v u⁻¹) = (Ideal.absNorm v.asIdeal : ℝ)⁻¹ := ideleModule_finiteEmbedding_of_uniformizer hu
  have h2 : md (emb v u) * md (emb v u⁻¹) = 1 := by
    rw [← md_mul, emb, emb, ← map_mul, mul_inv_cancel, map_one, md_one]
  have h3 : (0 : ℝ) < Ideal.absNorm v.asIdeal := by
    exact_mod_cast (one_lt_absNorm_asIdeal v).trans' Nat.zero_lt_one
  rw [h1] at h2
  field_simp at h2
  exact h2
end GlobalTheory.CompanionTheory.RatioBase
