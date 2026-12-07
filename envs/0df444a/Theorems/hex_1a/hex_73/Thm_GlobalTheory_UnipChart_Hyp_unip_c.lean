-- Prove2me | Theorems.hex_1a.hex_73.Thm_GlobalTheory_UnipChart_Hyp_unip_c
-- name    : GlobalTheory.UnipChart.Hyp.unip_c
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:19:48.261345+00:00
-- url     : https://prove2.me/theorems/1a734212-32cb-58f0-b6f7-863597eefae7
-- title:
--   Hyp: unip c
-- statement:
--   The Hyp construction uses the unip c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentRadicalCoordinateHomeomorph.lean#L386-L395
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentRadicalCoordinateHomeomorph.lean#L386-L395

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_92.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemImLine
import Definitions.hex_a0.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingExistsDoublingConfiguration
import Definitions.hex_58.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCoordinatesInverse
import Definitions.hex_3a.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewHyperbolicPlaneRestrictedForm
import Definitions.hex_af.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentRadicalCoordinateHomeomorph
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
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
open GlobalTheory GlobalTheory.UnipChart
open GlobalTheory.ThK.UnipDom GlobalTheory.ThK.UnipDom.MatEq GlobalTheory.ThK.UnipDom.Inverse
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {d b : ℕ} {W : Spc F E d} {J₁ : Matrix (Fin b) (Fin b) E} {H : Plane E d b}

theorem GlobalTheory.UnipChart.Hyp.unip_c (h : Hyp σ W.J J₁ H)
    (hspan : ∀ w : Fin d → E, ∃ (s t : E) (u : Fin b → E), w = s • H.x + H.ι *ᵥ u + t • H.y)
    (hdet : IsUnit W.J.det) (hJ₁ : ∀ i j, σ (J₁ j i) = J₁ i j) (hdet₁ : IsUnit J₁.det)
    {n : UA σ W.J} (hn : n ∈ unip σ W H) :
    coC σ W.J H n + cA σ (coC σ W.J H n) =
      -fA σ J₁ (GlobalTheory.UnipConj.betaOf σ J₁ (coA σ W.J H n)) (GlobalTheory.UnipConj.betaOf σ J₁ (coA σ W.J H n)) := by sorry
