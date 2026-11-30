-- Prove2me | Theorems.hex_1a.hex_8c.Thm_GlobalTheory_MatChain_Tan_comp
-- name    : GlobalTheory.MatChain.Tan.comp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:11:23.819136+00:00
-- url     : https://prove2.me/theorems/1a8c68fb-47be-57d3-962d-9c04329988c4
-- title:
--   Tan: comp
-- statement:
--   The Tan construction uses the comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ConstantCoeffInvariantOperatorAlongMatrix.lean#L115-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ConstantCoeffInvariantOperatorAlongMatrix.lean#L115-L133

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_4c.hex_86.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_GermPointsNoConstantTermFirstZero
import Definitions.hex_d2.hex_21.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MvPowerSeriesSubstConstTermsLocalAlgHomSpec
import Definitions.hex_2d.hex_d7.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FoldPermutation
import Definitions.hex_27.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_FormalGroupLawPointMaps
import Definitions.hex_56.hex_12.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ConstantCoeffInvariantOperatorAlongMatrix
import Theorems.hex_0c.hex_c1.Thm_Formalism_FG_InjVAux_HasOrd_add
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt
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

theorem GlobalTheory.MatChain.Tan.comp {a : Pt k n d} {w : Fin d → k} (h : Tan G j v a w) (φ : Pt k 1 d)
    (hφ : ∀ i, constantCoeff (φ i) = 0)
    (hom : comp1 φ (G.add (pt k (n := 2) d 0) (pt k (n := 2) d 1)) =
      G.add (comp1 φ (pt k (n := 2) d 0)) (comp1 φ (pt k (n := 2) d 1))) :
    Tan G j v (comp1 φ a) ((dLin φ).mulVec w) := by sorry
