-- Prove2me | Theorems.hex_3b.hex_fe.Thm_GlobalTheory_IterBochner_continuous_leviMat
-- name    : GlobalTheory.IterBochner.continuous_leviMat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:44:15.546091+00:00
-- url     : https://prove2.me/theorems/3bfe92e0-2219-5411-810d-5d08f01c8e95
-- title:
--   Iter Bochner: continuous levi Mat
-- statement:
--   The Iter Bochner construction uses the continuous levi Mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAHaarUnfoldingMeasure.lean#L249-L271
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAHaarUnfoldingMeasure.lean#L249-L271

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

theorem GlobalTheory.IterBochner.continuous_leviMat {n₁ : ℕ} {J₁ : Matrix (Fin n₁) (Fin n₁) E} (H : Plane E (n₁ + 2) n₁) (s t : Fin (n₁ + 2) → E)
    (u : Fin (n₁ + 2) → Fin n₁ → E) {X : Type} [TopologicalSpace X] (a : X → (AE F E)ˣ) (b : X → UA σ J₁)
    (ha : Continuous a) (hb : Continuous b) :
    Continuous fun p : X => leviMat σ H s t u (a p) (b p) := by sorry
