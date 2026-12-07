-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.PSubFlag.mem_Wm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:57:26.818165+00:00
-- url     : https://prove2.me/submissions/7edade35-bf4f-4a4a-845d-16cad821727a

import Definitions.hex_6a.hex_15.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_LineFormulas_LineFacts
import Definitions.hex_d5.hex_95.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ParabolicSubgroupEquality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PSubFlag
open CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.N.S GlobalTheory.FlagMeas Formalism.MainNotions.S
variable {n : ℕ} {ε : Fin n → Bool} {A : Matrix (Fin n) (Fin n) ℂ}
theorem solution {y : Fin n → ℂ} : y ∈ Wm A ↔ Pp A *ᵥ y = 0 := by 
  exact Iff.rfl
