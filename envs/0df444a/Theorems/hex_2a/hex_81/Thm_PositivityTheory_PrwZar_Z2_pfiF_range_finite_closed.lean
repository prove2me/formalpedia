-- Prove2me | Theorems.hex_2a.hex_81.Thm_PositivityTheory_PrwZar_Z2_pfiF_range_finite_closed
-- name    : PositivityTheory.PrwZar.Z2.pfiF_range_finite_closed
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:51:21.101694+00:00
-- url     : https://prove2.me/theorems/2a81e06e-1719-56e1-b288-48a74495c1ef
-- title:
--   Z2: pfi F range finite closed
-- statement:
--   The Z2 construction uses the pfi F range finite closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/ZarhinTrick/PfiFRangeFiniteClosed.lean#L34-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/ZarhinTrick/PfiFRangeFiniteClosed.lean#L34-L47

import Definitions.hex_c9.hex_df.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ZarhinTrick_QiDefs
import Definitions.hex_41.hex_61.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FlatAndSurjectiveOfIsFiniteAbelianEnd
import Definitions.hex_c1.hex_58.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ZarhinTrick_PfiFRangeFiniteClosed
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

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
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj CategoryTheory.MonObj
open GlobalTheory.CechPic GlobalTheory.AbDual
open GlobalTheory.IndefiniteRowSideFullHecke.ZeroSectionBase (IsPrincipalPol sqToBase toBase)
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Chart (sp spMap)
open PositivityTheory PositivityTheory.PrwZar PositivityTheory.PrwZar.Z2
variable {Ω : Type} [Field Ω] [IsAlgClosed Ω]

theorem PositivityTheory.PrwZar.Z2.pfiF_range_finite_closed {G : Over (Sp Ω)} [GrpObj G] (hG : IsAbelianScheme G) (H : Over (Sp Ω))
    (j : H ⟶ G) (hH : IsFinite H.hom) :
    (Set.range j.left).Finite ∧ ∀ z ∈ Set.range j.left, IsClosed ({z} : Set G.left) := by sorry
