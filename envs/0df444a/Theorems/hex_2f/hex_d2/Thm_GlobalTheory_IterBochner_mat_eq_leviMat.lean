-- Prove2me | Theorems.hex_2f.hex_d2.Thm_GlobalTheory_IterBochner_mat_eq_leviMat
-- name    : GlobalTheory.IterBochner.mat_eq_leviMat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:09:28.854188+00:00
-- url     : https://prove2.me/theorems/2fd2d37c-2973-50e6-8d6a-bc302d518ed6
-- title:
--   Iter Bochner: mat eq levi Mat
-- statement:
--   The Iter Bochner construction uses the mat eq levi Mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAHaarUnfoldingMeasure.lean#L240-L247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAHaarUnfoldingMeasure.lean#L240-L247

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_77.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegral
import Definitions.hex_f5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAHaarUnfoldingMeasure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.IterBochner
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.IterBochner.mat_eq_leviMat {n₁ : ℕ} {W : Spc F E (n₁ + 2)} {W₁ : Spc F E n₁} (H : Plane E (n₁ + 2) n₁) (s t : Fin (n₁ + 2) → E)
    (u : Fin (n₁ + 2) → Fin n₁ → E) (hdec : ∀ j, Pi.single j (1 : E) = s j • H.x + H.ι *ᵥ u j + t j • H.y)
    (l : (AE F E)ˣ) (g : UA σ W₁.J) (h : UA σ W.J) (hl : IsLevi H l g h) : mat h = leviMat σ H s t u l g := by sorry
