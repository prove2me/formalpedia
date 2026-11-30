-- Prove2me | Theorems.hex_04.hex_ee.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionPointHeight_vertR_le_27d0758c6285
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionPointHeight_vertR_le_27d0758c6285
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:29:00.536527+00:00
-- url     : https://prove2.me/theorems/04ee9be5-9c66-5c62-a504-476040238e60
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Small Section Point Height vert R le 27d0758c6285: P2 M Ground Theory Heights  Heights Hilbert Samuel Small Section Point Height vert R le 27d0758c62
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Small Section Point Height vert R le 27d0758c6285 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Small Section Point Height vert R le 27d0758c6285 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSmallSectionPointHeight.lean#L55-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSmallSectionPointHeight.lean#L55-L77

import Mathlib
import Definitions.hex_6a.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSmallSectionPointHeight
import Definitions.hex_87.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionOrderAtPoint
import Definitions.hex_53.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_IsSmoothHermConstLine
import Definitions.hex_bb.hex_3f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_NotIsHorizontalOfDimOne
import Definitions.hex_37.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ArithVarZero
import Definitions.hex_4d.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterFib
import Definitions.hex_ed.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedF
import Definitions.hex_4f.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSmallSectionPointHeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.SmallSectionPointHeight
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionPointHeight_vertR_le_27d0758c6285 {W : Ideal (MRing ι)} {G H : MRing ι}
    (h : ∀ V ∈ divSupp W H, V ∈ divSupp W G ∧
      multAt (W ⊔ Ideal.span {H}) V ≤ multAt (W ⊔ Ideal.span {G}) V) :
    vertR W (Fin.elim0 : Fin 0 → ReciprocityTheory.ChartRestriction.G.Geo.HermLine ι) H ≤ vertR W (Fin.elim0 : Fin 0 → ReciprocityTheory.ChartRestriction.G.Geo.HermLine ι) G := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SmallSectionPointHeight».«vertR_le» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionPointHeight_vertR_le_27d0758c6285
