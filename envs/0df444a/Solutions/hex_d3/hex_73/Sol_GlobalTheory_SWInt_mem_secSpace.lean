-- Prove2me | solution 1 for GlobalTheory.SWInt.mem_secSpace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:41:36.542823+00:00
-- url     : https://prove2.me/submissions/814c72c8-c159-4a23-b829-24c3c35b75c1

import Mathlib
import Definitions.hex_61.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRangeOfSteps
import Definitions.hex_89.hex_7f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GramOfIsWittBasis_5c6d7892aa1717e7
import Definitions.hex_4d.hex_39.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsotropicComplGram

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Topology
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling
open GlobalTheory GlobalTheory.SWInt
open GlobalTheory.SWLit GlobalTheory.SWWeil
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) {n m : ℕ}
  {J₂ : Matrix (Fin (n + n)) (Fin (n + n)) E}
variable {σ}
variable {JV : Matrix (Fin m) (Fin m) E} {κ : Type} (om : UA σ JV × UA σ J₂ →* Module.End ℂ ((κ → AF F) → ℂ))
  (K : Subgroup (UA σ J₂))
variable [Fintype κ]
variable {om K}
omit [NumberField E]
namespace GlobalTheory.SWInt
theorem _root_.solution {f : UA σ J₂ → ℂ} : f ∈ secSpace om K ↔
    ∃ Φ ∈ schA F κ, FiniteDimensional ℂ (Submodule.span ℂ {Ψ | ∃ k ∈ K, Ψ = om (1, k) Φ}) ∧
      f = fun g => om (1, g) Φ 0 :=
  ⟨fun ⟨Φ, h, e⟩ => ⟨Φ, h.1, h.2, e.symm⟩, fun ⟨Φ, h, h', e⟩ => ⟨Φ, ⟨h, h'⟩, e.symm⟩⟩
end GlobalTheory.SWInt
