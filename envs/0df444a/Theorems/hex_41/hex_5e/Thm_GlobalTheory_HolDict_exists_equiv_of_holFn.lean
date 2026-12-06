-- Prove2me | Theorems.hex_41.hex_5e.Thm_GlobalTheory_HolDict_exists_equiv_of_holFn
-- name    : GlobalTheory.HolDict.exists_equiv_of_holFn
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T20:14:52.216335+00:00
-- url     : https://prove2.me/theorems/415e2404-81a4-5770-890f-0c7028f7f058
-- title:
--   Hol Dict: exists equiv of hol Fn
-- statement:
--   The Hol Dict construction uses the exists equiv of hol Fn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicDiscreteSeriesModelsUnitarilyEquivale.lean#L245-L305
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicDiscreteSeriesModelsUnitarilyEquivale.lean#L245-L305

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_de.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsometricIntertwinerOfMatrixCoeffEq
import Definitions.hex_df.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtremalVectorMatrixCoeffHolomorphicTypeStatement
import Definitions.hex_6c.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiscreteSeriesModelUnitaryIrreducibleOrthonormalStatement
import Definitions.hex_ac.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicTypeEqZeroOfTorusLawAtOneStatement
import Definitions.hex_28.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicDiscreteSeriesModelsUnitarilyEquivale
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.HolDict

theorem GlobalTheory.HolDict.exists_equiv_of_holFn {n : ℕ} {ι : Type} [Fintype ι] {Hm : ι → Mt n} {q : ι → ℕ} {x x' : ι → Mt n}
    {w : ι → Fin n → ℤ} {H H' : ι → Type} [∀ τ, NormedAddCommGroup (H τ)] [∀ τ, InnerProductSpace ℂ (H τ)]
    [∀ τ, CompleteSpace (H τ)] [∀ τ, NormedAddCommGroup (H' τ)] [∀ τ, InnerProductSpace ℂ (H' τ)] [∀ τ, CompleteSpace (H' τ)]
    {σ : ∀ τ, Mt n → (H τ →L[ℂ] H τ)} {σ' : ∀ τ, Mt n → (H' τ →L[ℂ] H' τ)}
    (h : ∀ τ, IsURepOn (Formalism.QuantumDeterminants.UH (Hm τ)) (σ τ)) (h' : ∀ τ, IsURepOn (Formalism.QuantumDeterminants.UH (Hm τ)) (σ' τ))
    (hi : ∀ τ, IsIrredOn (Formalism.QuantumDeterminants.UH (Hm τ)) (σ τ)) (hi' : ∀ τ, IsIrredOn (Formalism.QuantumDeterminants.UH (Hm τ)) (σ' τ))
    (ho : ∀ τ, OrthFr (Hm τ) (q τ) (x τ)) (ho' : ∀ τ, OrthFr (Hm τ) (q τ) (x' τ))
    {v : ∀ τ, H τ} {v' : ∀ τ, H' τ} (hv : ∀ τ, ‖v τ‖ = 1) (hv' : ∀ τ, ‖v' τ‖ = 1)
    (hf : HolFn Hm q x w fun u => ∏ τ, ⟪v τ, σ τ (u τ) (v τ)⟫_ℂ)
    (hf' : HolFn Hm q x' w fun u => ∏ τ, ⟪v' τ, σ' τ (u τ) (v' τ)⟫_ℂ)
    (ht : ∀ s τ, σ τ (torEl x s τ) (v τ) = (∏ a, Complex.exp ((s τ a : ℂ) * Complex.I) ^ w τ a) • v τ)
    (ht' : ∀ s τ, σ' τ (torEl x' s τ) (v' τ) = (∏ a, Complex.exp ((s τ a : ℂ) * Complex.I) ^ w τ a) • v' τ) (τ : ι) :
    ∃ U : H' τ ≃ₗᵢ[ℂ] H τ, ∀ g ∈ Formalism.QuantumDeterminants.UH (Hm τ), ∀ y, U (σ' τ g y) = σ τ g (U y) := by sorry
