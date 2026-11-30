-- Prove2me | Theorems.hex_41.hex_d2.Thm_GlobalTheory_MatChain_dofN_ev_of_tan
-- name    : GlobalTheory.MatChain.dofN_ev_of_tan
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:09:47.719857+00:00
-- url     : https://prove2.me/theorems/41d2be6d-a7b4-5287-945e-70731e6dec64
-- title:
--   Mat Chain: dof N ev of tan
-- statement:
--   The Mat Chain construction uses the dof N ev of tan property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ConstantCoeffInvariantOperatorAlongMatrix.lean#L105-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ConstantCoeffInvariantOperatorAlongMatrix.lean#L105-L113

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_4c.hex_86.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_GermPointsNoConstantTermFirstZero
import Definitions.hex_d2.hex_21.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MvPowerSeriesSubstConstTermsLocalAlgHomSpec
import Definitions.hex_2d.hex_d7.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FoldPermutation
import Definitions.hex_27.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_FormalGroupLawPointMaps
import Definitions.hex_56.hex_12.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ConstantCoeffInvariantOperatorAlongMatrix
import Theorems.hex_bd.hex_8c.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_jac_F

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MatChain
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB Formalism.L2.Pj GlobalTheory.DerivEndo
open ReciprocityTheory.ChartRestriction.G.TB.LogPf (Jac Ar jac_F)
variable {k : Type} [CommRing k] {d n : ℕ}
variable (G : FGLaw k d) (j : Fin n) (v : Fin d → k)
variable {G j v}

theorem GlobalTheory.MatChain.dofN_ev_of_tan {m : ℕ} {M : Fin m → Pt k n d} {w : Fin m → Fin d → k} (h : ∀ b, Tan G j v (M b) (w b))
    (g : PS k m d) : DofN G.F j v (ev M g) = ev M (∑ b, DofN G.F b (w b) g) := by sorry
