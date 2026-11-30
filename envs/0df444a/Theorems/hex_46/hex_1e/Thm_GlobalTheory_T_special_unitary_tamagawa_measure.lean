-- Prove2me | Theorems.hex_46.hex_1e.Thm_GlobalTheory_T_special_unitary_tamagawa_measure
-- name    : GlobalTheory.T.special_unitary_tamagawa_measure
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T12:16:50.391708+00:00
-- url     : https://prove2.me/theorems/461edbed-7643-5cc9-9258-4a4438c52d85
-- title:
--   T: special unitary tamagawa measure
-- statement:
--   The T construction uses the special unitary tamagawa measure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpecialUnitaryTamagawaMeasureStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpecialUnitaryTamagawaMeasureStatement.lean#L9-L10

import Mathlib
import Definitions.hex_cd.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialUnitaryTamagawaMeasure
import Definitions.hex_54.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTamagawa
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_6d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialUnitaryTamagawaMeasureStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Filter Topology
open scoped TensorProduct ENNReal
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdLat GlobalTheory.Published
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.special_unitary_tamagawa_measure : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (G : Matrix (Fin r) (Fin r) E) (Λ : Submodule (𝓞 E) (Fin r → E)) (Ψ : Finset (E →+* ℂ)) [MeasurableSpace (realSU Ψ G)] [BorelSpace (realSU Ψ G)] (θ : Ψ → (Ainf (maximalRealSubfield E) ⊗[maximalRealSubfield E] E →+* ℂ)) (ν : Measure (Ψ → Fin r → Fin r → ℂ)) (μ₀ : Measure (realSU Ψ G)) (J : Type) (s : J → Matrix (Fin r) (Fin r) (RA (maximalRealSubfield E) E)) (c : ℝ≥0∞), SelfDualLat G Λ → (∀ τ : E →+* ℂ, τ ∈ Ψ ↔ ComplexEmbedding.conjugate τ ∉ Ψ) → (∀ ρ : Ψ, IsInfEmb ρ.1 (θ ρ)) → μ₀.IsHaarMeasure → HasDensityOne (realSU Ψ G) μ₀ ν → IsSReps G (Λ : Set (Fin r → E)) 1 s → c ≠ 0 → c ≠ ⊤ → ∃ (μ : Measure (SUAdelic (IsCMField.complexConj E).toAlgHom Gᵀ)) (𝓕 : Set (SUAdelic (IsCMField.complexConj E).toAlgHom Gᵀ)), μ.IsHaarMeasure ∧ Tendsto (fun ε : ℝ => μ {h | h ∈ stabSet (IsCMField.complexConj E).toAlgHom Gᵀ Λ ∧ ∀ ρ a b, ‖infMat (IsCMField.complexConj E).toAlgHom Gᵀ (θ ρ) h.1 a b - (1 : Matrix (Fin r) (Fin r) ℂ) a b‖ < ε} / ν (tanBall Ψ r ε)) (𝓝[>] 0) (𝓝 c) ∧ IsFundamentalDomain ((SURat (IsCMField.complexConj E).toAlgHom Gᵀ).subgroupOf (SUAdelic (IsCMField.complexConj E).toAlgHom Gᵀ)) 𝓕 μ ∧ μ 𝓕 = (∑' j, covolume (inReal Ψ G (ratStab G (Λ : Set (Fin r → E)) (s j))) (realSU Ψ G) μ₀) * c := by sorry
