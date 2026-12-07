-- Prove2me | Theorems.hex_31.hex_28.Thm_GlobalTheory_ConeSmallMid_exists_split
-- name    : GlobalTheory.ConeSmallMid.exists_split
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:26:53.204829+00:00
-- url     : https://prove2.me/theorems/31284d26-9545-521f-b72c-9e5728d9ce89
-- title:
--   Cone Small Mid: exists split
-- statement:
--   The Cone Small Mid construction uses the exists split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NeOfReNe.lean#L29-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NeOfReNe.lean#L29-L52

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_1c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocUnifSum
import Definitions.hex_48.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NeOfReNe
import Theorems.hex_76.hex_59.Thm_Formalism_EigenvalueLevelCeiling_ThreeFormsAlt_exists_split
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.ConeSmallMid
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ConeSmallMid.exists_split {d d₁ : ℕ} {W : Spc F E d} {W₁ : Spc F E d₁} {H' : Plane E d d₁} {χ₃ χ₄ : Chr F E} {z₃ z₄ : ℂ}
    {T : UA σ W.J → ℂ} (h34 : JRel W₁ H' χ₃ z₃ χ₄ z₄ T) (h43 : JRel W₁ H' χ₄ z₄ χ₃ z₃ T) {t₀ : (AE F E)ˣ} {m₀ : UA σ W.J}
    (hm₀ : IsLevi (W₁ := W₁) H' t₀ 1 m₀)
    (hne : (χ₃ t₀ : ℂ) * ((absE F E t₀ : ℝ) : ℂ) ^ z₃ ≠ (χ₄ t₀ : ℂ) * ((absE F E t₀ : ℝ) : ℂ) ^ z₄) :
    ∃ T₃ T₄ : UA σ W.J → ℂ, T = T₃ + T₄ ∧ GlobalTheory.ConeSmallCT.HasLawC W₁ H' χ₃ z₃ T₃ ∧
      GlobalTheory.ConeSmallCT.HasLawC W₁ H' χ₄ z₄ T₄ := by sorry
