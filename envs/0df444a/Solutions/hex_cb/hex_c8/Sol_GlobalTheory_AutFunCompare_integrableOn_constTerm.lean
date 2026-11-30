-- Prove2me | solution 1 for GlobalTheory.AutFunCompare.integrableOn_constTerm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:33:53.715205+00:00
-- url     : https://prove2.me/submissions/5c4ef552-3e84-4a58-aa8e-19e938809791

import Mathlib
import Definitions.hex_ae.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EqOrConjOfPlaceOf
import Definitions.hex_82.hex_23.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactAdeleRingModNumberFieldStatement
import Definitions.hex_09.hex_54.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IntegrableOnFundamentalDomainOfCocompactStatement
import Definitions.hex_38.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MemAdelicLatticeIffLocalSelfDualCompletionStatement
import Definitions.hex_ae.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_TwoStepUnipotentCompactModSubringStatement
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm
import Theorems.hex_aa.hex_b1.Thm_GlobalTheory_AutFunCompare_unipRad_cocompact
import Theorems.hex_37.hex_4b.Thm_GlobalTheory_AutFunCompare_countable_unipRat
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_39.hex_85.Thm_GlobalTheory_T_integrableOn_fundamentalDomain_of_invariant_of_cocompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AutFunCompare
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions Formalism.UG GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
  (hc : CMData F E) (V : HSpace E)
variable (R : Type) [CommRing R] [Algebra F R]
namespace GlobalTheory.AutFunCompare
theorem _root_.solution (W : Submodule E V.V) (hW : IsIsotropic V W) (f : GA hc V → ℂ)
    (hf : Continuous f) (hl : ∀ γ ∈ ratPts hc V, ∀ g, f (γ * g) = f g)
    (μ : Measure (unipRad hc V (AF F) W)) (hμ : μ.IsHaarMeasure) (𝓕 : Set (unipRad hc V (AF F) W))
    (h𝓕 : IsFundamentalDomain (unipRat hc V W) 𝓕 μ) (g : GA hc V) :
    IntegrableOn (fun n : unipRad hc V (AF F) W => f ((n : GA hc V) * g)) 𝓕 μ := by
  have : IsModuleTopology (AF F) (AF F ⊗[F] E) := ⟨rfl⟩
  have : IsTopologicalRing (AF F ⊗[F] E) := IsModuleTopology.isTopologicalRing (AF F) _
  have : IsTopologicalGroup (GA hc V) := inferInstanceAs (IsTopologicalGroup (HR (AF F) hc.sig V.gram))
  have : BorelSpace (GA hc V) := ⟨rfl⟩
  have := countable_unipRat hc V W
  obtain ⟨K, hK, h⟩ := unipRad_cocompact hc V W hW
  refine GlobalTheory.T.integrableOn_fundamentalDomain_of_invariant_of_cocompact _ (unipRat hc V W) K hK h μ hμ 𝓕 h𝓕 _
    (hf.comp (continuous_subtype_val.mul continuous_const)) fun γ hγ n => ?_
  rw [Subgroup.coe_mul, mul_assoc]
  exact hl _ hγ _
end GlobalTheory.AutFunCompare
