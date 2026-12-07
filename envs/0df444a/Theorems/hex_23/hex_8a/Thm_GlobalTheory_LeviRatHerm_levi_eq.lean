-- Prove2me | Theorems.hex_23.hex_8a.Thm_GlobalTheory_LeviRatHerm_levi_eq
-- name    : GlobalTheory.LeviRatHerm.levi_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:35:29.561915+00:00
-- url     : https://prove2.me/theorems/238a19ae-579e-55e5-93b8-f5f2bcc1f447
-- title:
--   Levi Rat Herm: levi eq
-- statement:
--   The Levi Rat Herm construction uses the levi eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviMapPreservesRationalPoints.lean#L87-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviMapPreservesRationalPoints.lean#L87-L114

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_a0.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingExistsDoublingConfiguration
import Definitions.hex_13.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingInjective
import Definitions.hex_0d.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalUnitaryLeviLift
import Definitions.hex_d8.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviMapPreservesRationalPoints
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.LeviRatHerm
open Matrix GlobalTheory.LeviElem GlobalTheory.LeviRat
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.LeviRatHerm.levi_eq {d d₁ : ℕ} {J : Matrix (Fin d) (Fin d) E} {J₁ : Matrix (Fin d₁) (Fin d₁) E} {H : Plane E d d₁}
    (hdec : ∀ v : Fin d → E, ∃ (a b : E) (u : Fin d₁ → E), v = a • H.x + H.ι *ᵥ u + b • H.y)
    {t : (AE F E)ˣ} {h₁ : UA σ J₁} {h h' : UA σ J} (hl : mat h *ᵥ incV F H.x = t.1 • incV F H.x ∧
      mat h *ᵥ incV F H.y = cA σ (t⁻¹).1 • incV F H.y ∧ mat h * incM F H.ι = incM F H.ι * mat h₁)
    (hl' : mat h' *ᵥ incV F H.x = t.1 • incV F H.x ∧
      mat h' *ᵥ incV F H.y = cA σ (t⁻¹).1 • incV F H.y ∧ mat h' * incM F H.ι = incM F H.ι * mat h₁) : h = h' := by sorry
