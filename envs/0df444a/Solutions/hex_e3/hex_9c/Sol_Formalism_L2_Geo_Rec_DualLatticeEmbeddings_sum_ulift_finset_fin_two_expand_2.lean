-- Prove2me | solution 2 for Formalism.L2.Geo.Rec.DualLatticeEmbeddings.sum_ulift_finset_fin_two_expand
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:14:35.243503+00:00
-- url     : https://prove2.me/submissions/7a0fee87-caf0-4d6a-8320-bb133db7114d

import Definitions.hex_44.hex_c2.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_DiscreteSpanOfLinIndep
import Definitions.hex_91.hex_1c.Def_Formalism_GelfandTransference_EnergyIdentity
import Definitions.hex_98.hex_04.Def_Formalism_LocalToGlobal_LatticeGeometry_RealizationNorms_ExistsStarMulSelf
import Definitions.hex_7b.hex_0e.Def_Formalism_LocalToGlobal_LatticeGeometry_RealizationNorms_SumUliftFinsetFinTwoExpand
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.InfinitePlace Module Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Geo Formalism.L2.Geo.Rec Formalism.L2.Geo.Rec.DualLatticeEmbeddings
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem solution (g : Fin 2 → ℝ) : ∑ k, g k = g 0 + g 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
