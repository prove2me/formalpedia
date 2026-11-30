-- Prove2me | Theorems.hex_02.hex_96.Thm_GlobalTheory_TamUnf_tam_unfold
-- name    : GlobalTheory.TamUnf.tam_unfold
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T12:10:24.680439+00:00
-- url     : https://prove2.me/theorems/029640a5-5f7b-5b7a-93bc-a4cf3503689a
-- title:
--   Tam Unf: tam unfold
-- statement:
--   The Tam Unf construction uses the tam unfold property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpecialUnitaryTamagawaMeasure.lean#L59-L318
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpecialUnitaryTamagawaMeasure.lean#L59-L318

import Mathlib
import Definitions.hex_54.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTamagawa
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_e8.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarProd
import Definitions.hex_f3.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SignatureUnitaryLatticeFamily
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_00.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletedLatticeStabilizerCompactOpen
import Definitions.hex_89.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialUnitaryAdelicRealizationStatement
import Definitions.hex_5b.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfAdjointLevelMatrixStatement
import Definitions.hex_21.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalSpecialUnitaryMemStatement
import Definitions.hex_01.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalSpecialUnitaryStatement
import Definitions.hex_f3.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerLatticeIffHatStatement
import Definitions.hex_cd.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialUnitaryTamagawaMeasure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Filter Topology
open scoped TensorProduct ENNReal Pointwise
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdLat GlobalTheory.Published
open GlobalTheory GlobalTheory.TamUnf
open scoped GlobalTheory.GaugeEx
set_option maxHeartbeats 1000000

theorem GlobalTheory.TamUnf.tam_unfold : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (G : Matrix (Fin r) (Fin r) E) (Λ : Submodule (𝓞 E) (Fin r → E)) (Ψ : Finset (E →+* ℂ)) [MeasurableSpace (realSU Ψ G)] [BorelSpace (realSU Ψ G)] (θ : Ψ → (Ainf (maximalRealSubfield E) ⊗[maximalRealSubfield E] E →+* ℂ)) (ν : Measure (Ψ → Fin r → Fin r → ℂ)) (μ₀ : Measure (realSU Ψ G)) (J : Type) (s : J → Matrix (Fin r) (Fin r) (RA (maximalRealSubfield E) E)) (c : ℝ≥0∞), SelfDualLat G Λ → (∀ τ : E →+* ℂ, τ ∈ Ψ ↔ ComplexEmbedding.conjugate τ ∉ Ψ) → (∀ ρ : Ψ, IsInfEmb ρ.1 (θ ρ)) → μ₀.IsHaarMeasure → HasDensityOne (realSU Ψ G) μ₀ ν → IsSReps G (Λ : Set (Fin r → E)) 1 s → c ≠ 0 → c ≠ ⊤ → ∃ (μ : Measure (SUAdelic (IsCMField.complexConj E).toAlgHom Gᵀ)) (𝓕 : Set (SUAdelic (IsCMField.complexConj E).toAlgHom Gᵀ)), μ.IsHaarMeasure ∧ Tendsto (fun ε : ℝ => μ {h | h ∈ stabSet (IsCMField.complexConj E).toAlgHom Gᵀ Λ ∧ ∀ ρ a b, ‖infMat (IsCMField.complexConj E).toAlgHom Gᵀ (θ ρ) h.1 a b - (1 : Matrix (Fin r) (Fin r) ℂ) a b‖ < ε} / ν (tanBall Ψ r ε)) (𝓝[>] 0) (𝓝 c) ∧ IsFundamentalDomain ((SURat (IsCMField.complexConj E).toAlgHom Gᵀ).subgroupOf (SUAdelic (IsCMField.complexConj E).toAlgHom Gᵀ)) 𝓕 μ ∧ μ 𝓕 = (∑' j, covolume (inReal Ψ G (ratStab G (Λ : Set (Fin r → E)) (s j))) (realSU Ψ G) μ₀) * c := by sorry
