-- Prove2me | solution 1 for GlobalTheory.T.special_unitary_adelic_realization
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:08:59.200062+00:00
-- url     : https://prove2.me/submissions/fa2d89a4-b1da-436a-8575-5c422cfb8ad9

import Mathlib
import Definitions.hex_cf.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialUnitaryAdelicRealization
import Mathlib
import Definitions.hex_e8.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarProd
import Definitions.hex_89.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialUnitaryAdelicRealizationStatement
import Theorems.hex_54.hex_ca.Thm_GlobalTheory_TamUnf_exists_SUAdelic_split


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
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdLat GlobalTheory.Published GlobalTheory.TamUnf
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (G : Matrix (Fin r) (Fin r) E)
    (Ψ : Finset (E →+* ℂ)) (θ : Ψ → (Ainf (maximalRealSubfield E) ⊗[maximalRealSubfield E] E →+* ℂ)),
    (∀ a b, IsCMField.complexConj E (G a b) = G b a) → G.det ≠ 0 →
    (∀ τ : E →+* ℂ, τ ∈ Ψ ↔ ComplexEmbedding.conjugate τ ∉ Ψ) → (∀ ρ : Ψ, IsInfEmb ρ.1 (θ ρ)) →
    ∃ e : SUAdelic (IsCMField.complexConj E).toAlgHom Gᵀ ≃ₜ* realSU Ψ G × finSU (IsCMField.complexConj E).toAlgHom Gᵀ,
      ∀ h, (∀ ρ, (((e h).1 : Ψ → GL (Fin r) ℂ) ρ : Matrix (Fin r) (Fin r) ℂ) =
          infMat (IsCMField.complexConj E).toAlgHom Gᵀ (θ ρ) h.1) ∧
        ((HA.mat (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af (maximalRealSubfield E)) (IsCMField.complexConj E).toAlgHom Gᵀ (e h).2.1 :
          GL (Fin r) (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af (maximalRealSubfield E) ⊗[maximalRealSubfield E] E)) :
          Matrix (Fin r) (Fin r) (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af (maximalRealSubfield E) ⊗[maximalRealSubfield E] E)) =
          finMat (IsCMField.complexConj E).toAlgHom Gᵀ h.1 := by
  first | exact @GlobalTheory.TamUnf.exists_SUAdelic_split | exact GlobalTheory.TamUnf.exists_SUAdelic_split | (intros; apply GlobalTheory.TamUnf.exists_SUAdelic_split <;> assumption)
end _root_.GlobalTheory.T
