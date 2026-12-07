-- Prove2me | Theorems.hex_0d.hex_82.Thm_GlobalTheory_ConeBump_integral_indicator_disp_ne_zero
-- name    : GlobalTheory.ConeBump.integral_indicator_disp_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:08:22.399351+00:00
-- url     : https://prove2.me/theorems/0d82c1a4-4083-5787-82fe-ef22ed5411b2
-- title:
--   Cone Bump: integral indicator disp ne zero
-- statement:
--   The Cone Bump construction uses the integral indicator disp ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalCompactIdeleVolume.lean#L15-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalCompactIdeleVolume.lean#L15-L95

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_4f.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeFinIntEq
import Definitions.hex_5e.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalCompactIdeleVolume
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
open GlobalTheory GlobalTheory.ConeBump

theorem GlobalTheory.ConeBump.integral_indicator_disp_ne_zero : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ)
    (X : Spc F E n) (x₀ : Fin n → E) (K : Subgroup (UA σ X.J)) (v : Pl F) (μK : Measure (KAt K (evFin F v)))
    (μ : Measure (idelesAt E (evFin F v))), IsNormK K (evFin F v) μK → IsNormE E v μ →
    ∀ V : Set (Fin n → Fv F v ⊗[F] E), IsOpen V → IsClosed V → (0 : Fin n → Fv F v ⊗[F] E) ∈ V →
    ∀ C : Set (idelesAt E (evFin F v)), IsCompact C →
      (∀ p : KAt K (evFin F v) × idelesAt E (evFin F v), GlobalTheory.ConeBump.disp v x₀ p.1.1 p.2.1 ∈ V → p.2 ∈ C) →
      (∫ k, ∫ l, V.indicator (fun _ => (1 : ℂ)) (GlobalTheory.ConeBump.disp v x₀ k.1 l.1) ∂μ ∂μK) ≠ 0 := by sorry
