-- Prove2me | Theorems.hex_13.hex_b2.Thm_GlobalTheory_IterBochner_continuous_of_isLevi
-- name    : GlobalTheory.IterBochner.continuous_of_isLevi
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T00:44:46.234824+00:00
-- url     : https://prove2.me/theorems/13b2817e-4c20-55f9-9478-eb7adddab196
-- title:
--   Iter Bochner: continuous of is Levi
-- statement:
--   The Iter Bochner construction uses the continuous of is Levi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAHaarUnfoldingMeasure.lean#L273-L295
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAHaarUnfoldingMeasure.lean#L273-L295

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_77.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegral
import Definitions.hex_f5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAHaarUnfoldingMeasure
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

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

theorem GlobalTheory.IterBochner.continuous_of_isLevi {n₁ : ℕ} {W : Spc F E (n₁ + 2)} {W₁ : Spc F E n₁} (H : Plane E (n₁ + 2) n₁)
    (s t : Fin (n₁ + 2) → E) (u : Fin (n₁ + 2) → Fin n₁ → E)
    (hdec : ∀ j, Pi.single j (1 : E) = s j • H.x + H.ι *ᵥ u j + t j • H.y)
    (m : (AE F E)ˣ → UA σ W₁.J → UA σ W.J) (hm : ∀ l g, IsLevi H l g (m l g)) :
    Continuous fun p : (AE F E)ˣ × UA σ W₁.J => m p.1 p.2 := by sorry
