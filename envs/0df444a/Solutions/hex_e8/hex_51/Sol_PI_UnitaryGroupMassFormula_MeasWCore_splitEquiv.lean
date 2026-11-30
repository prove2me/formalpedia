-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.MeasWCore.splitEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:22:44.085677+00:00
-- url     : https://prove2.me/submissions/5890321a-3b71-48ff-9a8e-939968227b79

import Mathlib
import Definitions.hex_9e.hex_7a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedMeasureSplitting_ContinuousTensMap
import Definitions.hex_93.hex_77.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedMeasureSplitting_ContSplit
import Definitions.hex_70.hex_5d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedMeasureSplitting_ContinuousHAIff
import Theorems.hex_6d.hex_92.Thm_PI_UnitaryGroupMassFormula_MeasWCore_haMap_fst_haPair
import Theorems.hex_6c.hex_5d.Thm_PI_UnitaryGroupMassFormula_MeasWCore_haMap_snd_haPair
import Theorems.hex_52.hex_96.Thm_PI_UnitaryGroupMassFormula_MeasWCore_splitA_haPair
import Theorems.hex_ec.hex_61.Thm_PI_UnitaryGroupMassFormula_MeasWCore_continuous_haPair

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.MeasWCore
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures NumberField MeasureTheory Topology
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] [FiniteDimensional F E]
  {n : ℕ}
variable (σ : E →ₐ[F] E) (J : Matrix (Fin n) (Fin n) E)
variable {σ J}
namespace PI.UnitaryGroupMassFormula.MeasWCore
theorem _root_.solution (K₁ : Subgroup (HA (Ainf F) σ J)) (K₂ : Subgroup (HA (Af F) σ J))
    (K : Subgroup (HA (AF F) σ J)) (hinj : Function.Injective (splitA σ J))
    (hc1 : Continuous (haMap σ J (fstA F))) (hc2 : Continuous (haMap σ J (sndA F)))
    (hmem : ∀ g, g ∈ K ↔ haMap σ J (fstA F) g ∈ K₁ ∧ haMap σ J (sndA F) g ∈ K₂) :
    ∃ e : (K₁ × K₂) ≃ₜ* K,
      ∀ p, splitA σ J (e p : HA (AF F) σ J) = ((p.1 : HA (Ainf F) σ J), (p.2 : HA (Af F) σ J)) := by
  have hK : ∀ p : K₁ × K₂, haPair σ J p.1 p.2 ∈ K := fun p =>
    (hmem _).2 ⟨by rw [haMap_fst_haPair]; exact p.1.2, by rw [haMap_snd_haPair]; exact p.2.2⟩
  let e : (K₁ × K₂) ≃ₜ* K :=
    { toFun := fun p => ⟨haPair σ J p.1 p.2, hK p⟩
      invFun := fun k => (⟨haMap σ J (fstA F) k, ((hmem k).1 k.2).1⟩,
        ⟨haMap σ J (sndA F) k, ((hmem k).1 k.2).2⟩)
      left_inv := fun p => Prod.ext (Subtype.ext (haMap_fst_haPair σ J _ _))
        (Subtype.ext (haMap_snd_haPair σ J _ _))
      right_inv := fun k => Subtype.ext (hinj (by rw [splitA_haPair]; rfl))
      map_mul' := fun p q => Subtype.ext (hinj (by
        rw [Subgroup.coe_mul, map_mul, splitA_haPair, splitA_haPair, splitA_haPair]
        rfl))
      continuous_toFun := ((continuous_haPair σ J).comp
        (continuous_subtype_val.prodMap continuous_subtype_val)).subtype_mk _
      continuous_invFun := ((hc1.comp continuous_subtype_val).subtype_mk _).prodMk
        ((hc2.comp continuous_subtype_val).subtype_mk _) }
  exact ⟨e, fun p => splitA_haPair σ J _ _⟩
end PI.UnitaryGroupMassFormula.MeasWCore
